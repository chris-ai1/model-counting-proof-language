import Parts.Proof.Ok
/-
What `reach` and `learn` find by unit propagation, and `occurrences`.
-/
namespace Cert.Parts
open Cert Cert.Count

set_option linter.unusedSimpArgs false

variable {C : Calls}

/-- As `ev`, at a hypothesis. -/
macro "ev_at" h:ident "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [Expr.eval, op_not, op_len, op_bit, op_add, op_mul, op_lt, op_eq, op_and, op_or, op_meet, op_join, op_get, op_push,
    op_cat, op_fill, get0, get1, get2, get3, get4, len_ints, len_cls, len_rows, len_row, get_size, get_clauses, $ts,*] at $h:ident)

def factsValue (n : Int) (cs ds : List (List Int)) : Value := .list #[cnfValue n cs, cls ds]

theorem get_cls_some {ds : List (List Int)} {i v} (h : Op2.eval .get (cls ds) i = some v) : ∃ d ∈ ds, v = ints d := by
  obtain ⟨xs, m, e, rfl, h⟩ := get_some h
  cases e
  obtain ⟨d, hd, e⟩ := List.mem_map.mp (List.mem_of_getElem? (by simpa using h))
  exact ⟨d, hd, e.symm⟩

/-- All literals `l` with `x` at place `n + l` have the property. -/
def Known (n : Int) (x : Value) (P : Int → Prop) (a : Array Value) : Prop := ∀ l, l ≠ 0 → Value.get a (n + l) = some x → P l

theorem Known.put {n m x P a v b} (h : Known n x P a) (hb : Put a (n + m) v b) (hm : m ≠ 0 → P m) : Known n x P b := by
  intro l h0 hl
  rw [hb.2] at hl
  by_cases e : l = m
  · subst e; exact hm h0
  · rw [ite_eq_right (by omega)] at hl; exact h l h0 hl

theorem get_fill {n : Nat} {x v : Value} {j} (h : Value.get (Array.replicate n x) j = some v) : v = x ∧ 0 ≤ j ∧ j < n := by
  unfold Value.get at h
  split at h
  · cases h
  · rw [Array.getElem?_replicate] at h
    split at h
    · cases h; exact ⟨rfl, by omega, by omega⟩
    · cases h

/-- The loop that looks for the one literal of `d` that is not known to be false. `t` tests one. -/
theorem unit_loop {u i : Nat} {bound t item env'} {E : Value → Value → Env} (p : Places E u i) {d : List Int} {P : Int → Prop} {w}
    (h : (Stmt.loop i bound (.ite (.op1 .not t) (.seq (.require (.op2 .eq (.var u) (.const (.int 0)))) (.set u noPath item))
      .skip)).exec C (E (.int 0) w) = some env')
    (hb : bound.eval C (E (.int 0) w) = some (.int d.length))
    (hi : ∀ a k (h : k < d.length), item.eval C (E a (.int k)) = some (.int d[k]))
    (ht : ∀ a k (h : k < d.length), t.eval C (E a (.int k)) = some (.bool true) → P d[k])
    (h0 : ∀ l ∈ d, l ≠ 0) :
    ∃ (l : Int) (w' : Value), env' = E (.int l) w' ∧ ∀ m ∈ d, (m = l ∧ l ≠ 0) ∨ P m := by
  have := loop_inv (n := d.length) (fun k env => ∃ (l : Int) (w' : Value), env = E (.int l) w' ∧
      ∀ j (h : j < d.length), j < k → (d[j] = l ∧ l ≠ 0) ∨ P d[j]) h hb ⟨0, w, rfl, fun j _ hj => absurd hj (Nat.not_lt_zero j)⟩
    (by
      rintro k env env' hk ⟨l, w', rfl, ih⟩ h
      rw [p.setLoop] at h
      rcases ite_some h with ⟨h1, h⟩ | ⟨h1, h⟩
      · obtain ⟨e, h2, h⟩ := seq_some h
        obtain ⟨h3, rfl⟩ := require_some h2
        obtain ⟨x, hx, hy⟩ := eq_true h3
        cases hy
        rw [eval_var, p.result] at hx
        cases hx
        obtain ⟨v, hv, rfl⟩ := set_some h
        rw [hi _ k hk] at hv
        cases hv
        rw [p.setResult]
        refine ⟨_, _, rfl, fun j hj hjk => ?_⟩
        by_cases e : j = k
        · subst e; exact .inl ⟨rfl, h0 _ (List.getElem_mem hj)⟩
        · exact .inr ((ih j hj (by omega)).resolve_left fun h => h.2 rfl)
      · cases h
        refine ⟨_, _, rfl, fun j hj hjk => ?_⟩
        by_cases e : j = k
        · subst e
          refine .inr (ht (.int l) j hj ?_)
          obtain ⟨x, hx, h⟩ := op1_some h1
          match x with
          | .bool true => exact hx
          | .bool false => cases h
          | .int _ => cases h
          | .list _ => cases h
        · exact ih j hj (by omega))
  obtain ⟨l, w', e, h⟩ := this
  refine ⟨l, w', e, fun m hm => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
  exact h j hj hj

/-- `G`: the assignments in question. -/
def Fails (G : Assignment → Prop) (l : Int) : Prop := ∀ σ, G σ → lit σ l = false

theorem unit_next {G : Assignment → Prop} {d : List Int} {l : Int} (hd : ∀ σ, G σ → clause σ d = true)
    (h : ∀ m ∈ d, (m = l ∧ l ≠ 0) ∨ Fails G m) : (-l ≠ 0 → Fails G (-l)) ∧ (l = 0 → ∀ σ, ¬ G σ) := by
  have key (σ) (hσ : G σ) : l ≠ 0 ∧ lit σ l = true := by
    obtain ⟨m, hm, e⟩ := List.any_eq_true.mp (hd σ hσ)
    rcases h m hm with ⟨rfl, h0⟩ | h
    · exact ⟨h0, e⟩
    · rw [h σ hσ] at e; cases e
  refine ⟨fun h0 σ hσ => ?_, fun h0 σ hσ => (key σ hσ).1 h0⟩
  rw [lit_neg (by omega), (key σ hσ).2]; rfl

/-! `reach` -/

def Good (ds : List (List Int)) (outer start : List Int) (σ : Assignment) : Prop :=
  cnf σ ds = true ∧ clause σ outer = false ∧ ∀ l ∈ start, lit σ l = true

theorem reach_some {n : Nat} {cs ds : List (List Int)} {outer start hints : List Int} {v} (hd : InScope n ds)
    (h : parts.reach.call [factsValue n cs ds, ints outer, ints start, ints hints] = some v) :
    ∃ a, v = .list a ∧ Known n (.bool true) (Fails (Good ds outer start)) a := by
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨e3, h3, h⟩ := seq_some h
  obtain ⟨e4, h4, h5⟩ := seq_some h
  cases h1
  obtain ⟨x, hx, rfl⟩ := set_some h2
  have hx : x = .list (Array.replicate (2 * n + 1) (.bool false)) := by
    rw [eval_op2 (x := .int (2 * n + 1 : Nat)) (y := .bool false) (by ev [parts.reach]) rfl, op_fill] at hx
    exact (Option.some.inj hx).symm
  subst hx
  let I := Known n (.bool true) (Fails (Good ds outer start))
  obtain ⟨a, w, rfl, ha⟩ := put_loop (E := fun a w => [factsValue n cs ds, ints outer, ints start, ints hints, .int n, a, w, .int 0, .int 0, .int 0])
    (s := 5) (i := 6) places I (n := outer.length) h3 (by ev [])
    (fun l _ h => by cases (get_fill h).1)
    (fun k a b v j hk ha _ hj hp => by
      ev_at hj [get_ints hk]
      subst hj
      exact ha.put hp fun _ σ hσ => not_clause hσ.2.1 (List.getElem_mem hk))
  obtain ⟨a, w, rfl, ha⟩ := put_loop (E := fun a w => [factsValue n cs ds, ints outer, ints start, ints hints, .int n, a, w, .int 0, .int 0, .int 0])
    (s := 5) (i := 6) places I (n := start.length) h4 (by ev []) ha
    (fun k a b v j hk ha _ hj hp => by
      ev_at hj [get_ints hk]
      subst hj
      refine ha.put hp fun h0 σ hσ => ?_
      rw [lit_neg (by omega), hσ.2.2 _ (List.getElem_mem hk)]; rfl)
  obtain ⟨a, w1, w2, w3, w4, rfl, ha⟩ := loop_inv (n := hints.length)
    (fun _ e => ∃ a w1 w2 w3 w4, e = [factsValue n cs ds, ints outer, ints start, ints hints, .int n, .list a, w1, w2, w3, w4] ∧ I a)
    h5 (by ev []) ⟨a, w, _, _, _, rfl, ha⟩ (by
      rintro k e e' hk ⟨a, w1, w2, w3, w4, rfl, ha⟩ h
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨e2, h2, h⟩ := seq_some h
      obtain ⟨e3, h3, h4⟩ := seq_some h
      obtain ⟨x, hx, rfl⟩ := set_some h1
      cases h2
      rw [eval_op2 (x := cls ds) (y := .int hints[k]) rfl (by ev [get_ints hk])] at hx
      obtain ⟨d, hm, rfl⟩ := get_cls_some hx
      obtain ⟨l, w, rfl, hl⟩ := unit_loop (P := Fails (Good ds outer start)) (d := d) (u := 9) (i := 6)
        (E := fun u w => [factsValue n cs ds, ints outer, ints start, ints hints, .int n, .list a, w, .int k, ints d, u])
        places h3 (by ev []) (fun a k h => by ev [get_ints h])
        (fun u k h ht => by
          ev_at ht [get_ints h]
          exact ha _ (hd d hm _ (List.getElem_mem h)).1 ht)
        (fun l hl => (hd d hm l hl).1)
      obtain ⟨v, j, b, -, hj, hp, rfl⟩ := put_some h4 rfl
      ev_at hj []
      subst hj
      exact ⟨b, _, _, _, _, rfl, ha.put hp (unit_next (fun σ hσ => List.all_eq_true.mp hσ.1 d hm) hl).1⟩)
  cases hr
  exact ⟨a, rfl, ha⟩

/-! `arrives` -/

theorem arrives_some {a : Array Value} {n m : Int} {cs lits free hints V outer K k}
    (h : parts.arrives.call [.list a, .int n, branchValue lits free hints, partValue m cs V outer K k] = some (.bool true)) :
    (∀ l ∈ lits, Value.get a (n - l) = some (.bool true)) ∧ ∀ l ∈ outer, Value.get a (n + l) = some (.bool true) := by
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h3⟩ := seq_some h
  cases h1
  obtain ⟨v, w, rfl, hl⟩ := all_some (n := lits.length) (s := 4) (i := 5)
    (E := fun v w => [.list a, .int n, branchValue lits free hints, partValue m cs V outer K k, v, w]) places h2 (by ev [branchValue])
  obtain ⟨v', w', rfl, ho⟩ := all_some (n := outer.length) (s := 4) (i := 5)
    (E := fun v w => [.list a, .int n, branchValue lits free hints, partValue m cs V outer K k, v, w]) places h3 (by ev [partValue])
  cases hr
  obtain ⟨rfl, ho'⟩ := ho rfl
  obtain ⟨-, hl'⟩ := hl rfl
  constructor
  · intro l hm
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
    have := hl' k hk
    ev_at this [branchValue, get_ints hk]
    exact this
  · intro l hm
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
    have := ho' k hk
    ev_at this [partValue, get_ints hk]
    exact this

/-! `occurrences` -/

/-- At place `n + l` is a set of clauses with the literal `l`. -/
def Occ (n : Nat) (cs : List (List Int)) (a : Array Value) : Prop :=
  ∀ l v, Value.get a (n + l) = some v → l.natAbs ≤ n ∧
    ∃ s : Nat, v = .int s ∧ ∀ i c, cs[i]? = some c → s.testBit i = true → l ∈ c

theorem occurrences_some {n : Nat} {cs : List (List Int)} {v} (hc : InScope n cs)
    (h : parts.occurrences.call [cnfValue n cs] = some v) : ∃ a, v = .list a ∧ Occ n cs a := by
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h2⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  have hx : x = .list (Array.replicate (2 * n + 1) (.int 0)) := by
    rw [eval_op2 (x := .int (2 * n + 1 : Nat)) (y := .int 0) (by ev [parts.occurrences]) rfl, op_fill] at hx
    exact (Option.some.inj hx).symm
  subst hx
  obtain ⟨a, w1, w2, w3, rfl, ha⟩ := loop_inv (n := cs.length)
    (fun _ e => ∃ a w1 w2 w3, e = [cnfValue n cs, .list a, w1, w2, w3] ∧ Occ n cs a)
    h2 (by ev []) ⟨_, _, _, _, rfl, fun l v h => by
      obtain ⟨rfl, h1, h2⟩ := get_fill h
      exact ⟨by omega, 0, rfl, fun i c _ h => by simp at h⟩⟩ (by
      rintro i e e' hi ⟨a, w1, w2, w3, rfl, ha⟩ h
      obtain ⟨e1, h1, h2⟩ := seq_some h
      obtain ⟨x, hx, rfl⟩ := set_some h1
      ev_at hx [get_cls hi]
      subst hx
      obtain ⟨a, w, rfl, ha⟩ := put_loop (E := fun a w => [cnfValue n cs, a, .int i, ints cs[i], w]) (s := 1) (i := 4) places
        (Occ n cs) (n := cs[i].length) h2 (by ev []) ha
        (fun k a b v j hk ha hv hj hp => by
          have hsc := hc _ (List.getElem_mem hi) _ (List.getElem_mem hk)
          ev_at hj [get_ints hk]
          subst hj
          obtain ⟨x, y, hx, hy, hv⟩ := op2_some hv
          ev_at hx [get_ints hk]
          obtain ⟨-, s, rfl, hs⟩ := ha _ _ hx
          have hy : y = .int (2 ^ i : Nat) := (Option.some.inj ((eval_op1 rfl).trans (op_bit i) |>.symm.trans hy)).symm
          subst hy
          rw [op_join] at hv
          cases hv
          intro l v hl
          rw [hp.2] at hl
          by_cases e : l = cs[i][k]
          · subst e
            rw [ite_eq_left rfl] at hl
            cases hl
            refine ⟨hsc.2, _, rfl, fun i' c hi' ht => ?_⟩
            rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at ht
            rcases ht with ht | rfl
            · exact hs i' c hi' ht
            · rw [List.getElem?_eq_getElem hi] at hi'
              cases hi'
              exact List.getElem_mem hk
          · rw [ite_eq_right (by omega)] at hl
            exact ha l v hl)
      exact ⟨a, _, _, _, rfl, ha⟩)
  cases hr
  exact ⟨a, rfl, ha⟩

end Cert.Parts
