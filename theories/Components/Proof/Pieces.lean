import Components.Proof.Search
/-
`pieces` and `places` of `components.lib`: the index in pieces of 30 elements.
-/
namespace Cert.Components
open Cert Cert.Count Cert.Cnf

set_option linter.unusedSimpArgs false

variable {C : Calls}

/-- At place `n + l`, a list of pairs `[w, m]` with `m < 2^30`: each clause `30 w + r` with bit `r` in `m` has the literal `l`. -/
def Parts (n : Nat) (cs : List (List Int)) (a : Array Value) : Prop :=
  ∀ l v, Value.get a (n + l) = some v → ∃ ps : Array Value, v = .list ps ∧
    ∀ q ∈ ps, ∃ w m : Nat, q = .list #[.int w, .int m] ∧ m < 2 ^ 30 ∧ ∀ r c, m.testBit r = true → cs[30 * w + r]? = some c → l ∈ c

/-- Where the numbers `0, 1, .., k` are in pieces: at place `v` the piece `v / 30` and the bit `2^(v % 30)` in it. -/
def At (k : Nat) (a : Array Value) : Prop :=
  a.size = k + 1 ∧ ∀ v, v ≤ k → a[v]? = some (.list #[.int (v / 30 : Nat), .int (2 ^ (v % 30) : Nat)])

/-- Setting a place of a list that is there. -/
theorem put_set {a : Array Value} {m : Nat} {old v : Value} (ho : a[m]? = some old) : Put a m v (a.setIfInBounds m v) := by
  have hl := (Array.getElem?_eq_some_iff.mp ho).1
  refine ⟨by omega, fun j => ?_⟩
  by_cases hj : j < 0
  · simp [Value.get, hj]; omega
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j)
    rw [get_nat, get_nat, Array.getElem?_setIfInBounds]
    by_cases e : m = j
    · subst e; simp [hl]
    · rw [ite_eq_right e, ite_eq_right (by omega)]

/-- One step of `Value.put`. -/
theorem put_cons_some {new x : Value} {path : List Value} {w r : Value} (h : Value.put new (x :: path) w = some r) :
    ∃ (m : Nat) (a : Array Value) (old v : Value), x = .int m ∧ w = .list a ∧ a[m]? = some old ∧ Value.put new path old = some v ∧
      r = .list (a.setIfInBounds m v) := by
  match x, w with
  | .int i, .list a =>
    unfold Value.put at h
    split at h
    · cases h
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
      rw [Int.toNat_natCast] at h
      split at h
      · rename_i old ho
        split at h
        · rename_i v hv
          cases h
          exact ⟨m, a, old, v, rfl, rfl, ho, hv, rfl⟩
        · cases h
      · cases h
  | .int _, .int _ => simp [Value.put] at h
  | .int _, .bool _ => simp [Value.put] at h
  | .bool _, _ => simp [Value.put] at h
  | .list _, _ => simp [Value.put] at h

/-- `x[i][j][1] := e` -/
theorem put3_some {p q : Expr} {s e env env'} {a : Array Value}
    (h : (Stmt.set s (.op2 .push (.op2 .push (.op2 .push (.const (.list #[])) p) q) (.const (.int 1))) e).exec C env = some env')
    (hs : env[s]? = some (.list a)) :
    ∃ (v : Value) (i j : Nat) (ps pr : Array Value), e.eval C env = some v ∧ p.eval C env = some (.int i) ∧ q.eval C env = some (.int j) ∧
      a[i]? = some (.list ps) ∧ ps[j]? = some (.list pr) ∧
      env' = env.set s (.list (a.setIfInBounds i (.list (ps.setIfInBounds j (.list (pr.setIfInBounds 1 v)))))) := by
  unfold Stmt.exec at h
  split at h <;> try contradiction
  rename_i v is hv hp
  obtain ⟨x1, y1, hx1, hy1, h1⟩ := op2_some hp
  obtain ⟨x2, y2, hx2, hy2, h2⟩ := op2_some hx1
  obtain ⟨x3, y3, hx3, hy3, h3⟩ := op2_some hx2
  cases hx3; cases hy1
  rw [op_push] at h3; cases h3
  rw [op_push] at h2; cases h2
  rw [op_push] at h1; cases h1
  simp only [update, hs] at h
  split at h <;> try contradiction
  rename_i new hn
  cases h
  have hn : v.put [y3, y2, .int 1] (.list a) = some new := by simpa using hn
  obtain ⟨i, a1, o1, v1, rfl, e1, ho1, hn1, rfl⟩ := put_cons_some hn
  cases e1
  obtain ⟨j, a2, o2, v2, rfl, rfl, ho2, hn2, rfl⟩ := put_cons_some hn1
  obtain ⟨_, a3, o3, v3, e1, rfl, ho3, hn3, rfl⟩ := put_cons_some hn2
  cases hn3
  cases (show 1 = _ from Int.ofNat.inj (Value.int.inj e1))
  exact ⟨v, i, j, a2, a3, hv, hy3, hy2, ho1, ho2, rfl⟩

/-- `m := m + m; if m == bit(30): w := w + 1; m := 1`: the piece and the bit go from number `j` to `j + 1`. -/
theorem next_some {sw sm : Nat} {env env' : Env} {j : Nat} (hwm : sw ≠ sm)
    (hw : env[sw]? = some (.int (j / 30 : Nat))) (hm : env[sm]? = some (.int (2 ^ (j % 30) : Nat)))
    (h : (Stmt.seq (.set sm noPath (.op2 .add (.var sm) (.var sm)))
      (.ite (.op2 .eq (.var sm) (.op1 .bit (.const (.int 30))))
        (.seq (.set sw noPath (.op2 .add (.var sw) (.const (.int 1)))) (.set sm noPath (.const (.int 1)))) .skip)).exec C env =
      some env') :
    env' = (env.set sw (.int ((j + 1) / 30 : Nat))).set sm (.int (2 ^ ((j + 1) % 30) : Nat)) := by
  have lw : sw < env.length := (List.getElem?_eq_some_iff.mp hw).1
  have lm : sm < env.length := (List.getElem?_eq_some_iff.mp hm).1
  obtain ⟨e1, h1, h2⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  rw [eval_op2 (by rw [eval_var, hm]) (by rw [eval_var, hm]), op_add] at hx
  cases hx
  have hc : (Expr.op2 .eq (.var sm) (.op1 .bit (.const (.int 30)))).eval C
      (env.set sm (.int ((2 ^ (j % 30) : Nat) + (2 ^ (j % 30) : Nat)))) =
      some (.bool (decide (j % 30 = 29))) := by
    have hb : Op1.eval .bit (.int 30) = some (.int (2 ^ 30 : Nat)) := op_bit 30
    rw [eval_op2 (by rw [eval_var, List.getElem?_set_self lm]) ((eval_op1 (eval_const _ _)).trans hb), op_eq]
    have hp : 2 ^ (j % 30) + 2 ^ (j % 30) = 2 ^ (j % 30 + 1) := by rw [Nat.pow_succ]; omega
    have : 2 ^ (j % 30 + 1) = 2 ^ 30 ↔ j % 30 = 29 := by
      constructor
      · intro e
        have := Nat.mod_lt j (show 30 > 0 by omega)
        by_cases h : j % 30 + 1 < 30
        · have := Nat.pow_lt_pow_right (a := 2) (by omega) h; omega
        · omega
      · intro e; rw [e]
    simp only [Value.int.injEq]
    congr 2
    apply decide_eq_decide.mpr
    rw [← this, ← hp]
    omega
  by_cases e : j % 30 = 29
  · rw [decide_eq_true e] at hc
    rcases ite_some h2 with ⟨-, h3⟩ | ⟨hc', -⟩
    · obtain ⟨e3, h3, h4⟩ := seq_some h3
      obtain ⟨y, hy, rfl⟩ := set_some h3
      obtain ⟨z, hz, rfl⟩ := set_some h4
      rw [eval_op2 (by rw [eval_var, List.getElem?_set_ne hwm.symm, hw]) (eval_const _ _), op_add] at hy
      cases hy
      cases hz
      rw [show (j + 1) / 30 = j / 30 + 1 by omega, show (j + 1) % 30 = 0 by omega, List.set_comm _ _ hwm.symm, List.set_set]
      simp
    · cases hc.symm.trans hc'
  · rw [decide_eq_false e] at hc
    rcases ite_some h2 with ⟨hc', -⟩ | ⟨-, h3⟩
    · cases hc.symm.trans hc'
    · cases h3
      rw [show (j + 1) / 30 = j / 30 by omega, show (j + 1) % 30 = j % 30 + 1 by omega]
      have : env.set sw (.int (j / 30 : Nat)) = env := by
        apply List.ext_getElem?; intro i; rw [List.getElem?_set]; split <;> simp_all
      rw [this, Nat.pow_succ, show 2 ^ (j % 30) * 2 = 2 ^ (j % 30) + 2 ^ (j % 30) by omega, Int.natCast_add]

/-- The pair of the piece and the bit of number `v`. -/
def place (v : Nat) : Value := .list #[.int (v / 30 : Nat), .int (2 ^ (v % 30) : Nat)]

theorem pieces_some {n : Nat} {cs : List (List Int)} {v} (hc : InScope n cs)
    (h : components.pieces.call [cnfValue n cs] = some v) : ∃ a, v = .list a ∧ Parts n cs a := by
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨e3, h3, h⟩ := seq_some h
  obtain ⟨e4, h4, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  ev_at hx [cnfValue]
  subst hx
  obtain ⟨x, hx, rfl⟩ := set_some h2
  have hx : x = .list (Array.replicate (2 * n + 1) (.list #[])) := by
    rw [eval_op2 (x := .int (2 * n + 1 : Nat)) (y := .list #[]) (by ev [components.pieces]) rfl, op_fill] at hx
    exact (Option.some.inj hx).symm
  subst hx
  cases h3; cases h4
  -- after round `i`: the parts of the clauses before `i`, and the piece and bit of clause `i`
  obtain ⟨a, w5, w6, w7, w8, w9, w10, rfl, ha⟩ := loop_inv (n := cs.length)
    (fun i e => ∃ a w5 w6 w7 w8 w9 w10, e = [cnfValue n cs, .int n, .list a, .int (i / 30 : Nat), .int (2 ^ (i % 30) : Nat),
      w5, w6, w7, w8, w9, w10] ∧ Parts n cs a)
    h (by ev [cnfValue]) ⟨_, _, _, _, _, _, _, rfl, fun l v h => by
      obtain ⟨rfl, -⟩ := get_fill h
      exact ⟨_, rfl, fun q hq => by simp at hq⟩⟩ (by
      rintro i e e' hi ⟨a, w5, w6, w7, w8, w9, w10, rfl, ha⟩ h
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨e2, h2, h3⟩ := seq_some h
      obtain ⟨x, hx, rfl⟩ := set_some h1
      ev_at hx [cnfValue, get_cls hi]
      subst hx
      -- each literal of clause `i` gets the bit of `i`
      obtain ⟨a, w7, w8, w9, w10, rfl, ha⟩ := loop_inv (n := cs[i].length)
        (fun _ e => ∃ a w7 w8 w9 w10, e = [cnfValue n cs, .int n, .list a, .int (i / 30 : Nat), .int (2 ^ (i % 30) : Nat),
          .int i, ints cs[i], w7, w8, w9, w10] ∧ Parts n cs a)
        h2 (by ev []) ⟨_, _, _, _, _, rfl, ha⟩ (by
          rintro k e e' hk ⟨a, w7, w8, w9, w10, rfl, ha⟩ h
          have hl := hc _ (List.getElem_mem hi) _ (List.getElem_mem hk)
          obtain ⟨e1, h1, h⟩ := seq_some h
          obtain ⟨e2, h2, h⟩ := seq_some h
          obtain ⟨e3, h3, h⟩ := seq_some h
          obtain ⟨e4, h4, h5⟩ := seq_some h
          obtain ⟨x, hx, rfl⟩ := set_some h1
          ev_at hx [get_ints hk]
          subst hx
          obtain ⟨x, hx, rfl⟩ := set_some h2
          obtain ⟨y, z, hy, hz, hx⟩ := op2_some hx
          obtain ⟨u, hg, hu⟩ := op1_some hy
          ev_at hg []
          obtain ⟨ps, rfl, hps⟩ := ha _ _ hg
          ev_at hz []
          subst hz
          rw [op_len] at hu
          cases hu
          ev_at hx []
          subst hx
          obtain ⟨x, hx, rfl⟩ := set_some h3
          ev_at hx []
          subst hx
          simp only [List.set_cons_succ, List.set_cons_zero] at h4
          -- `fresh` is false when the last pair of the literal is of piece `w`
          have key : e4 = [cnfValue n cs, .int n, .list a, .int (i / 30 : Nat), .int (2 ^ (i % 30) : Nat), .int i, ints cs[i], .int k,
              .int (n + cs[i][k]), .int (ps.size + -1), .bool true] ∨
            (e4 = [cnfValue n cs, .int n, .list a, .int (i / 30 : Nat), .int (2 ^ (i % 30) : Nat), .int i, ints cs[i], .int k,
              .int (n + cs[i][k]), .int (ps.size + -1), .bool false] ∧
              ∃ pr, Value.get ps (ps.size + -1) = some (.list pr) ∧ pr[0]? = some (.int (i / 30 : Nat))) := by
            rcases ite_some h4 with ⟨-, h4⟩ | ⟨-, h4⟩
            · rcases ite_some h4 with ⟨hc, h4⟩ | ⟨-, h4⟩
              · obtain ⟨y, hy, rfl⟩ := set_some h4
                rw [eval_const] at hy
                cases hy
                obtain ⟨x, h1, h2⟩ := eq_true hc
                ev_at h2 []
                subst h2
                ev_at h1 [hg]
                split at h1
                · rename_i q hq
                  obtain ⟨pr, m, rfl, hm, h0⟩ := get_some h1
                  cases (show (0 : Int) = m from Value.int.inj hm)
                  exact .inr ⟨rfl, pr, hq, h0⟩
                · cases h1
              · cases h4; exact .inl rfl
            · cases h4; exact .inl rfl
          rcases key with rfl | ⟨rfl, pr, hq, h0⟩
          · -- a new pair `[w, m]`
            rcases ite_some h5 with ⟨-, h5⟩ | ⟨hc, -⟩
            · obtain ⟨v, j, b, hv, hj, hp, rfl⟩ := put_some h5 rfl
              ev_at hj []
              subst hj
              ev_at hv [hg]
              subst hv
              refine ⟨b, _, _, _, _, rfl, fun l v hlv => ?_⟩
              rw [hp.2] at hlv
              split at hlv
              next e =>
                obtain rfl : l = cs[i][k] := by omega
                cases hlv
                refine ⟨_, rfl, fun q hq => ?_⟩
                rcases Array.mem_push.mp hq with hq | rfl
                · exact hps q hq
                · refine ⟨i / 30, 2 ^ (i % 30), by simp, Nat.pow_lt_pow_right (by omega) (Nat.mod_lt _ (by omega)),
                    fun r c hr hc' => ?_⟩
                  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hr
                  rw [show 30 * (i / 30) + r = i by omega, List.getElem?_eq_getElem hi] at hc'
                  cases hc'
                  exact List.getElem_mem hk
              · exact ha l v hlv
            · ev_at hc []
          · -- the bit of `i` in the last pair
            rcases ite_some h5 with ⟨hc, -⟩ | ⟨-, h5⟩
            · ev_at hc []
            · obtain ⟨v, i', j', ps', pr', hv, hi', hj', ho1, ho2, rfl⟩ := put3_some h5 rfl
              ev_at hi' []
              ev_at hj' []
              have hg' := hg
              have hq' := hq
              rw [hi', get_nat] at hg'
              rw [hj', get_nat] at hq'
              obtain rfl : ps' = ps := by simpa using ho1.symm.trans hg'
              obtain rfl : pr' = pr := by simpa using ho2.symm.trans hq'
              obtain ⟨w, m, he, hm, hs⟩ := hps _ (Array.mem_of_getElem? hq')
              cases he
              obtain rfl : w = i / 30 := by simp at h0; omega
              obtain ⟨x, y, hx, hy, hv⟩ := op2_some hv
              ev_at hx [hg, hq]
              subst hx
              simp only [Expr.eval, List.getElem?_cons_succ, List.getElem?_cons_zero] at hy
              cases hy
              rw [op_join] at hv
              cases hv
              refine ⟨_, _, _, _, _, rfl, fun l v hlv => ?_⟩
              rw [(put_set ho1).2] at hlv
              split at hlv
              next e =>
                obtain rfl : l = cs[i][k] := by omega
                cases hlv
                refine ⟨_, rfl, fun q hq => ?_⟩
                rcases Array.mem_or_eq_of_mem_setIfInBounds hq with hq | rfl
                · exact hps q hq
                · refine ⟨i / 30, m ||| 2 ^ (i % 30), by simp,
                    Nat.or_lt_two_pow hm (Nat.pow_lt_pow_right (by omega) (Nat.mod_lt _ (by omega))), fun r c hr hc' => ?_⟩
                  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hr
                  rcases hr with hr | hr
                  · exact hs r c hr hc'
                  · rw [show 30 * (i / 30) + r = i by omega, List.getElem?_eq_getElem hi] at hc'
                    cases hc'
                    exact List.getElem_mem hk
              · exact ha l v hlv)
      rw [next_some (sw := 3) (sm := 4) (j := i) (by omega) rfl rfl h3]
      exact ⟨a, _, _, _, _, _, _, rfl, ha⟩)
  cases hr
  exact ⟨a, rfl, ha⟩

theorem places_some {k : Nat} {v} (h : components.places.call [.int k] = some v) : ∃ a, v = .list a ∧ At k a := by
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨e3, h3, h⟩ := seq_some h
  cases h1; cases h2; cases h3
  -- after round `j`: the places of `0, .., j - 1`, and the piece and bit of `j`
  obtain ⟨w, rfl⟩ := loop_inv (n := k + 1)
    (fun j e => ∃ w, e = [.int k, .list ((List.range j).map place).toArray, .int (j / 30 : Nat), .int (2 ^ (j % 30) : Nat), w])
    h (by ev []) ⟨_, rfl⟩ (by
      rintro j e e' hj ⟨w, rfl⟩ h
      obtain ⟨e1, h1, h2⟩ := seq_some h
      obtain ⟨x, hx, rfl⟩ := set_some h1
      ev_at hx []
      subst hx
      refine ⟨.int j, (next_some (sw := 2) (sm := 3) (j := j) (by omega) rfl rfl h2).trans ?_⟩
      simp [List.range_succ, place])
  cases hr
  refine ⟨_, rfl, by simp, fun v hv => ?_⟩
  simp [List.getElem?_range (by omega : v < k + 1), place]

end Cert.Components
