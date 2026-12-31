import Components.Proof.Search
/-
The proof of `components.lib`: every function keeps the invariants.
-/
namespace Cert.Components
open Cert Cert.Count Cert.Cnf

set_option linter.unusedSimpArgs false

variable {C : Calls}

/-! `extendBy` -/

theorem Lower.sub {cs n V K A B k} (h : Lower cs n V K A k) (hs : ∀ l ∈ B, l ∈ A) : Lower cs n V K B k := by
  obtain ⟨L, e, hp, h⟩ := h
  exact ⟨L, e, hp, fun τ hτ => ⟨(h τ hτ).1, fun l hl => (h τ hτ).2 l (hs l hl)⟩⟩

theorem disjoint_some {C : Calls} {a b : Expr} {env : Env} {V v : Nat}
    (h : (Expr.op2 .eq (.op2 .and a (.op1 .bit b)) (.const (.int 0))).eval C env = some (.bool true))
    (ha : a.eval C env = some (.int V)) (hb : b.eval C env = some (.int v)) : V &&& 2 ^ v = 0 := by
  obtain ⟨x, h1, h2⟩ := eq_true h
  cases h2
  rw [eval_op2 ha ((eval_op1 hb).trans (op_bit v)), op_meet] at h1
  exact Int.ofNat.inj (Value.int.inj (Option.some.inj h1))

theorem join_run {C : Calls} {s : Nat} {b : Expr} {env : Env} {V v : Nat} {old : Value} (hs : env[s]? = some old)
    (ha : env[s]? = some (.int V)) (hb : b.eval C env = some (.int v)) :
    (Stmt.set s noPath (.op2 .or (.var s) (.op1 .bit b))).exec C env = some (env.set s (.int (V ||| 2 ^ v : Nat))) := by
  rw [exec_set, eval_op2 ((eval_var env s).trans ha) ((eval_op1 hb).trans (op_bit v)), op_join, hs]

def extendedValue (V K k : Int) : Value := .list #[.int V, .int K, .int k]

theorem extendBy_some {n : Nat} {cs : List (List Int)} {V K k : Nat} {outer lits free hints : List Int} {occ : Array Value} {v}
    (ho : Occ n cs occ)
    (h : components.extendBy.call [.list #[cnfValue n cs, .list occ], componentValue n cs V outer K k, branchValue lits free hints] = some v) :
    ∃ V' K' k' : Nat, v = extendedValue V' K' k' ∧
      (∀ Q, (∀ σ, Q σ → ∀ l ∈ lits, l ≠ 0 → lit σ l = true) → Upper n V Q k → Upper n V' Q k') ∧
      (Lower cs n V K [] k → Lower cs n V' K' lits k') ∧ ∀ l ∈ lits, l ≠ 0 := by
  let X : Value := .list #[cnfValue n cs, .list occ]
  let P : Value := componentValue n cs V outer K k
  let B : Value := branchValue lits free hints
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨e3, h3, h⟩ := seq_some h
  obtain ⟨e4, h4, h5⟩ := seq_some h
  cases h1
  cases h2
  cases h3
  obtain ⟨V1, K1, w1, w2, rfl, hu1, hl1, hz⟩ := loop_inv (n := lits.length)
    (fun i e => ∃ (V' K' : Nat) (w1 w2 : Value), e = [X, P, B, .int n, .int V', .int K', w1, w2] ∧
      (∀ Q, (∀ σ, Q σ → ∀ l ∈ lits, l ≠ 0 → lit σ l = true) → Upper n V Q k → Upper n V' Q k) ∧
      (Lower cs n V K [] k → ∃ A, (∀ j (h : j < lits.length), j < i → lits[j] ∈ A) ∧ Lower cs n V' K' A k) ∧
      ∀ j (h : j < lits.length), j < i → lits[j] ≠ 0)
    h4 (by ev [branchValue]) ⟨V, K, _, _, rfl, fun _ _ h => h, fun h => ⟨[], fun j _ h => absurd h (Nat.not_lt_zero j), h⟩,
      fun j _ h => absurd h (Nat.not_lt_zero j)⟩ (by
      rintro i e e' hi ⟨V', K', w1, w2, rfl, hu, hl, hz⟩ h
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨e2, h2, h⟩ := seq_some h
      obtain ⟨e3, h3, h⟩ := seq_some h
      obtain ⟨e4, h4, h5⟩ := seq_some h
      obtain ⟨x, hx, rfl⟩ := set_some h1
      ev_at hx [B, branchValue, get_ints hi]
      subst hx
      obtain ⟨x, hx, rfl⟩ := set_some h2
      obtain ⟨a, b, ha, hb, hx⟩ := op2_some hx
      cases ha
      ev_at hb [X]
      obtain ⟨hn, s, rfl, hs⟩ := ho _ _ hb
      rw [op_join] at hx
      cases hx
      have h3 : some e3 = some [X, P, B, .int n, .int V', .int (K' ||| s : Nat), .int i, .int lits[i].natAbs] := by
        rw [← h3]
        by_cases hneg : lits[i] < 0
        · have e : (lits[i].natAbs : Int) = -lits[i] := by omega
          rw [e]
          simp [Stmt.exec, Expr.eval, op_lt, hneg, op_mul, op_add, update, Value.put]
        · have e : (lits[i].natAbs : Int) = lits[i] := by omega
          rw [e]
          simp [Stmt.exec, Expr.eval, op_lt, hneg]
      cases h3
      obtain ⟨hq, rfl⟩ := require_some h4
      obtain ⟨h0, hd⟩ := and_true hq
      ev_at h0 []
      have hd := disjoint_some (V := V') (v := lits[i].natAbs) hd rfl rfl
      have h5 : some e' = some [X, P, B, .int n, .int (V' ||| 2 ^ lits[i].natAbs : Nat), .int (K' ||| s : Nat), .int i,
          .int lits[i].natAbs] := h5.symm.trans (join_run rfl rfl rfl)
      cases h5
      have hm := List.getElem_mem hi
      refine ⟨_, _, _, _, rfl, fun Q hQ hU => (hu Q hQ hU).lit h0 hn fun σ hσ => hQ σ hσ _ hm h0, fun hL => ?_,
        fun j hj hji => ?_⟩
      rotate_left
      · by_cases e : j = i
        · subst e; exact h0
        · exact hz j hj (by omega)
      obtain ⟨A, hA, hL⟩ := hl hL
      refine ⟨lits[i] :: A, fun j hj hji => ?_, hL.lit h0 hn hd hs⟩
      by_cases e : j = i
      · subst e; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hA j hj (by omega)))
  obtain ⟨V2, w1, w2, rfl, hu2, hl2⟩ := loop_inv (n := free.length)
    (fun i e => ∃ (V' : Nat) (w1 w2 : Value), e = [X, P, B, .int n, .int V', .int K1, w1, w2] ∧
      (∀ Q, Upper n V1 Q k → Upper n V' Q (k * 2 ^ i)) ∧ (∀ A, Lower cs n V1 K1 A k → Lower cs n V' K1 A (k * 2 ^ i)))
    h5 (by ev [B, branchValue]) ⟨V1, _, _, rfl, fun Q h => by simpa using h, fun A h => by simpa using h⟩ (by
      rintro i e e' hi ⟨V', w1, w2, rfl, hu, hl⟩ h
      obtain ⟨e1, h1, h2⟩ := seq_some h
      obtain ⟨hq, rfl⟩ := require_some h1
      obtain ⟨hq, hd⟩ := and_true hq
      obtain ⟨h0, hn⟩ := and_true hq
      ev_at h0 [B, branchValue, get_ints hi]
      ev_at hn [B, branchValue, get_ints hi]
      obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ free[i] by omega)
      have item : ∀ a b c d : Value, Expr.eval components.extendBy.calls [X, P, B, a, b, c, .int i, d]
          (.op2 .get (.op2 .get (.var 2) (.const (.int 1))) (.var 6)) = some (.int v) := by
        intro a b c d; ev [B, branchValue, get_ints hi, hv]
      have hd := disjoint_some (V := V') (v := v) hd rfl (item _ _ _ _)
      have h2 := h2.symm.trans (join_run (V := V') (v := v) rfl rfl (item _ _ _ _))
      cases h2
      have e : k * 2 ^ (i + 1) = 2 * (k * 2 ^ i) := by rw [Nat.pow_succ]; ac_rfl
      refine ⟨_, _, _, rfl, fun Q hU => ?_, fun A hL => ?_⟩
      · rw [e]; exact (hu Q hU).free (by omega) (by omega)
      · rw [e]; exact (hl A hL).free (by omega) (by omega) hd)
  refine ⟨V2, K1, k * 2 ^ free.length, ?_, fun Q hQ hU => hu2 Q (hu1 Q hQ hU), fun hL => ?_, fun l hl => ?_⟩
  · refine Option.some.inj (hr.symm.trans ?_)
    have hb : Op1.eval .bit (.int free.length) = some (.int (2 ^ free.length : Nat)) := op_bit _
    simp [components.extendBy, Expr.eval, X, P, B, branchValue, componentValue, extendedValue, op_get, get0, get1, get2, get3, get4, op_push, len_ints, hb, op_mul]
  · obtain ⟨A, hA, hL⟩ := hl1 hL
    refine (hl2 A hL).sub fun l hl => ?_
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    exact hA j hj hj
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    exact hz j hj hj

/-! `tautology` -/

theorem tautology_some {n : Nat} {c : List Int} (hc : Scope n c) (h : components.tautology.call [ints c] = some (.bool true)) :
    ∀ σ, clause σ c = true := by
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h2⟩ := seq_some h
  cases h1
  obtain ⟨v, w1, w2, rfl, hv⟩ := loop_inv (n := c.length)
    (fun _ e => ∃ v w1 w2, e = [ints c, v, w1, w2] ∧ (v = .bool true → ∃ i j, ∃ (hi : i < c.length) (hj : j < c.length), c[i] = -c[j]))
    h2 (by ev []) ⟨_, _, _, rfl, fun h => by cases h⟩ (by
      rintro i e e' hi ⟨v, w1, w2, rfl, ih⟩ h
      obtain ⟨v', w, rfl, hv⟩ := any_some (n := i) (E := fun v w => [ints c, v, .int i, w]) (s := 1) (i := 3) places h rfl
      refine ⟨_, _, _, rfl, fun e => ?_⟩
      rcases hv e with e | ⟨j, u, hj, e⟩
      · exact ih e
      · have hj : j < c.length := by omega
        ev_at e [get_ints hi, get_ints hj]
        exact ⟨i, j, hi, hj, e⟩)
  cases hr
  obtain ⟨i, j, hi, hj, e⟩ := hv rfl
  intro σ
  have h0 := (hc _ (List.getElem_mem hj)).1
  apply List.any_eq_true.mpr
  cases hl : lit σ c[j]
  · exact ⟨_, List.getElem_mem hi, by rw [e, lit_neg h0, hl]; rfl⟩
  · exact ⟨_, List.getElem_mem hj, hl⟩

/-! `learn` -/

theorem learn_some {n : Nat} {cs ds : List (List Int)} {steps : List (List Int × List Int)} {v} (hd : InScope n ds)
    (h : components.learn.call [impliedValue n cs ds, .list (steps.map rupValue).toArray] = some v) :
    ∃ ds', v = impliedValue n cs ds' ∧ InScope n ds' ∧ ∀ σ, cnf σ ds = true → cnf σ ds' = true := by
  let D : Value := impliedValue n cs ds
  let S : Value := .list (steps.map rupValue).toArray
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨e3, h3, h4⟩ := seq_some h
  cases h1
  cases h2
  obtain ⟨x, hx, rfl⟩ := set_some h3
  have hx : x = .list (Array.replicate (2 * n + 1) (.int (-1))) := by
    rw [eval_op2 (x := .int (2 * n + 1 : Nat)) (y := .int (-1)) (by ev [components.learn]) rfl, op_fill] at hx
    exact (Option.some.inj hx).symm
  subst hx
  obtain ⟨es, a, w1, w2, w3, w4, w5, w6, w7, w8, rfl, -, hs, hf⟩ := loop_inv (n := steps.length)
    (fun i e => ∃ es a w1 w2 w3 w4 w5 w6 w7 w8, e = [D, S, .int n, cls es, .list a, w1, w2, w3, w4, w5, w6, w7, w8] ∧
      Before i a ∧ InScope n es ∧ ∀ σ, cnf σ ds = true → cnf σ es = true)
    h4 (by ev [S]) ⟨ds, _, _, _, _, _, _, _, _, _, rfl, fun j v h => ⟨_, (get_fill h).1, by omega⟩, hd, fun _ h => h⟩ (by
      rintro i e e' hi ⟨es, a, w1, w2, w3, w4, w5, w6, w7, w8, rfl, hb, hs, hf⟩ h
      let c := steps[i].1
      let hints := steps[i].2
      have hstep : Op2.eval .get S (.int i) = some (rupValue steps[i]) := get_map rupValue steps hi
      have hc : Expr.eval components.learn.calls [D, S, .int n, cls es, .list a, .int i, w2, w3, w4, w5, w6, w7, w8]
        (.op2 .get (.op2 .get (.var 1) (.var 5)) (.const (.int 0))) = some (ints c) := by ev [hstep, rupValue]; rfl
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨e2, h2, h⟩ := seq_some h
      obtain ⟨e3, h3, h⟩ := seq_some h
      obtain ⟨e4, h4, h⟩ := seq_some h
      obtain ⟨e5, h5, h⟩ := seq_some h
      obtain ⟨e6, h6, h⟩ := seq_some h
      obtain ⟨e7, h7, h8⟩ := seq_some h
      obtain ⟨x, hx, rfl⟩ := set_some h1
      cases hc.symm.trans hx
      obtain ⟨hq, rfl⟩ := require_some h2
      rw [eval_call (run := cnf.inScope.call) rfl (vs := [.int n, ints c]) rfl, inScope_run] at hq
      have hsc := scopeB_iff.mp (Value.bool.inj (Option.some.inj hq))
      let G : Assignment → Prop := fun σ => cnf σ es = true ∧ clause σ c = false
      let I : Array Value → Prop := fun a => Before (i + 1) a ∧ Known n (.int i) (Fails G) a
      obtain ⟨a, w, rfl, ha⟩ := put_loop (E := fun a w => [D, S, .int n, cls es, a, .int i, ints c, w, w4, w5, w6, w7, w8])
        (s := 4) (i := 7) places I (n := c.length) h3 (by ev [])
        ⟨fun j v h => (hb j v h).imp fun z h => ⟨h.1, by omega⟩, fun l _ h => by
          obtain ⟨z, e, hz⟩ := hb _ _ h
          cases e; omega⟩
        (fun k a b v j hk ha hv hj hp => by
          cases hv
          ev_at hj [get_ints hk]
          subst hj
          exact ⟨ha.1.put (by omega) hp, ha.2.put hp fun _ σ hσ => not_clause hσ.2 (List.getElem_mem hk)⟩)
      cases h4
      have hh : Expr.eval components.learn.calls [D, S, .int n, cls es, .list a, .int i, ints c, w, .bool false, w5, w6, w7, w8]
        (.op2 .get (.op2 .get (.var 1) (.var 5)) (.const (.int 1))) = some (ints hints) := by ev [hstep, rupValue]; rfl
      obtain ⟨x, hx, rfl⟩ := set_some h5
      cases hh.symm.trans hx
      obtain ⟨a, done, w1, w2, w3, w4, rfl, ha, hdone⟩ := loop_inv (n := hints.length)
        (fun _ e => ∃ a done w1 w2 w3 w4, e = [D, S, .int n, cls es, .list a, .int i, ints c, w1, done, ints hints, w2, w3, w4] ∧
          I a ∧ (done = .bool true → ∀ σ, ¬ G σ))
        h6 (by ev []) ⟨a, _, _, _, _, _, rfl, ha, fun h => by cases h⟩ (by
          rintro k e e' hk ⟨a, done, w1, w2, w3, w4, rfl, ha, hdone⟩ h
          obtain ⟨e1, h1, h⟩ := seq_some h
          obtain ⟨e2, h2, h⟩ := seq_some h
          obtain ⟨e3, h3, h⟩ := seq_some h
          obtain ⟨e4, h4, h5⟩ := seq_some h
          obtain ⟨x, hx, rfl⟩ := set_some h1
          cases h2
          rw [eval_op2 (x := cls es) (y := .int hints[k]) rfl (by ev [get_ints hk])] at hx
          obtain ⟨d, hm, rfl⟩ := get_cls_some hx
          obtain ⟨l, w, rfl, hl⟩ := unit_loop (P := Fails G) (d := d) (u := 12) (i := 7)
            (E := fun u w => [D, S, .int n, cls es, .list a, .int i, ints c, w, done, ints hints, .int k, ints d, u])
            places h3 (by ev []) (fun a k h => by ev [get_ints h])
            (fun u k h ht => by
              obtain ⟨x, h1, h2⟩ := eq_true ht
              cases h2
              ev_at h1 [get_ints h]
              exact ha.2 _ (hs d hm _ (List.getElem_mem h)).1 h1)
            (fun l hl => (hs d hm l hl).1)
          obtain ⟨hneg, hzero⟩ := unit_next (G := G) (fun σ hσ => List.all_eq_true.mp hσ.1 d hm) hl
          obtain ⟨done', rfl, hdone'⟩ : ∃ done', e4 = [D, S, .int n, cls es, .list a, .int i, ints c, w, done', ints hints, .int k, ints d,
              .int l] ∧ (done' = .bool true → ∀ σ, ¬ G σ) := by
            rcases ite_some h4 with ⟨h6, h7⟩ | ⟨-, h7⟩
            · cases h7
              ev_at h6 []
              exact ⟨_, rfl, fun _ => hzero h6⟩
            · cases h7
              exact ⟨_, rfl, hdone⟩
          obtain ⟨v, j, b, hv, hj, hp, rfl⟩ := put_some h5 rfl
          cases hv
          ev_at hj []
          subst hj
          exact ⟨b, _, _, _, _, _, rfl, ⟨ha.1.put (by omega) hp, ha.2.put hp hneg⟩, hdone'⟩)
      obtain ⟨hq, rfl⟩ := require_some h7
      have hno := hdone (Option.some.inj hq)
      obtain ⟨v, hv, rfl⟩ := push_some h8 rfl
      cases hv
      refine ⟨es ++ [c], a, .int i, ints c, w1, done, ints hints, w2, w3, w4, ?_, ha.1, ?_, fun σ hσ => ?_⟩
      · simp [cls]
      · intro d hd
        rcases List.mem_append.mp hd with hd | hd
        · exact hs d hd
        · cases List.mem_singleton.mp hd; exact hsc
      · have h1 := hf σ hσ
        rw [cnf, List.all_append, Bool.and_eq_true]
        refine ⟨h1, ?_⟩
        cases e : clause σ c
        · exact (hno σ ⟨h1, e⟩).elim
        · simp [e])
  refine ⟨es, ?_, hs, hf⟩
  refine (Option.some.inj (hr.symm.trans ?_))
  ev [components.learn, D, impliedValue]

/-! The functions. `hF`, `hI`, `hP`, `hC`: the numbers of the invariants in `C`. -/

variable (hF : C[8]? = some components.Implied.invariant.call) (hP : C[17]? = some components.Component.invariant.call)
  (hN : C[18]? = some components.Counted.invariant.call) (hI : C[22]? = some components.Index.invariant.call)

include hF in
theorem start_ok : Keeps C components.start components.start.call := by
  intro args v ha h
  refine (implied_iff hF).mpr ?_
  match args, ha with
  | [x], ha =>
    obtain ⟨n, cs, rfl⟩ := cnf_ok.mp ha.1
    obtain ⟨env, h, hr⟩ := call_some h
    obtain ⟨hq, rfl⟩ := require_some h
    rw [eval_call (run := cnf.wellFormed.call) rfl (vs := [cnfValue n cs]) rfl, wellFormed_run] at hq
    obtain ⟨n, rfl, hc⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj hq))
    exact ⟨n, cs, cs, hc, hc, fun _ h => h, (Option.some.inj hr).symm⟩

include hF in
theorem learn_ok : Keeps C components.learn components.learn.call := by
  intro args v ha h
  refine (implied_iff hF).mpr ?_
  match args, ha with
  | [x, y], ha =>
    obtain ⟨n, cs, ds, hc, hd, hf, rfl⟩ := (implied_iff hF).mp ha.1
    obtain ⟨steps, rfl⟩ := (list_ok rup_ok _).mp ha.2.1
    obtain ⟨es, rfl, he, hf'⟩ := learn_some hd h
    exact ⟨n, cs, es, hc, he, fun σ hσ => hf' σ (hf σ hσ), rfl⟩

include hF hI in
theorem index_ok : Keeps C components.index components.index.call := by
  intro args v ha h
  match args, ha with
  | [x], ha =>
    obtain ⟨n, cs, ds, hc, hd, hf, rfl⟩ := (implied_iff hF).mp ha.1
    obtain ⟨env, h, hr⟩ := call_some h
    cases h
    obtain ⟨a, b, h1, h2, h3⟩ := op2_some hr
    cases h1
    have h2 := (eval_call (run := components.occurrences.call) rfl (vs := [cnfValue n cs]) rfl).symm.trans h2
    obtain ⟨occ, rfl, ho⟩ := occurrences_some hc h2
    cases h3
    refine ⟨⟨_, _, rfl, cnf_ok.mpr ⟨_, _, rfl⟩, _, _, rfl, ⟨_, rfl, fun x hx => ?_⟩, rfl⟩, _, _, hI, rfl, call_run rfl ?_⟩
    · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hx
      obtain ⟨-, s, e, -⟩ := ho (j - n) _ (by
        rw [show (n : Int) + (j - n) = (j : Nat) by omega, get_nat]; exact Array.getElem?_eq_getElem hj)
      exact ⟨s, e⟩
    · refine (eval_op2 rfl ((eval_call (run := components.occurrences.call) rfl (vs := [cnfValue n cs]) rfl).trans h2)).trans ?_
      rw [op_eq, decide_eq_true rfl]

include hF hP in
theorem empty_ok : Keeps C components.empty components.empty.call := by
  intro args v ha h
  refine (component_iff hP).mpr ?_
  match args, ha with
  | [x], ha =>
    obtain ⟨n, cs, ds, hc, hd, hf, rfl⟩ := (implied_iff hF).mp ha.1
    cases h
    exact ⟨n, cs, 0, [], 0, 1, hc, by simp [Scope], ⟨upper_none _ _, lower_none _ _⟩, rfl⟩

theorem scope_append {n : Nat} {a b : List Int} (ha : Scope n a) (hb : Scope n b) : Scope n (a ++ b) :=
  fun l hl => (List.mem_append.mp hl).elim (ha l) (hb l)

include hP in
theorem product_ok : Keeps C components.product components.product.call := by
  intro args v ha h
  refine (component_iff hP).mpr ?_
  match args, ha with
  | [x, y], ha =>
    obtain ⟨n, cs, V, o, K, k, hc, ho, hp, rfl⟩ := (component_iff hP).mp ha.1
    obtain ⟨n', cs', V', o', K', k', -, ho', hp', rfl⟩ := (component_iff hP).mp ha.2.1
    obtain ⟨env, h, hr⟩ := call_some h
    obtain ⟨hq, rfl⟩ := require_some h
    obtain ⟨h1, h2⟩ := and_true hq
    obtain ⟨z, h3, h4⟩ := eq_true h1
    cases h3
    have h4 : cnfValue n' cs' = cnfValue n cs := Option.some.inj h4
    obtain ⟨e, rfl⟩ := cnf_inj h4.symm
    cases Int.ofNat.inj e
    obtain ⟨z, h5, h6⟩ := eq_true h2
    cases h6
    rw [eval_op2 (x := .int V) (y := .int V') rfl rfl, op_meet] at h5
    have hd : V &&& V' = 0 := Int.ofNat.inj (Value.int.inj (Option.some.inj h5))
    refine ⟨n, cs, V ||| V', o ++ o', K ||| K', k * k', hc, scope_append ho ho',
      ⟨(hp.upper.both hp'.upper hd).weaken ?_, hp.lower.both hp'.lower hd⟩, ?_⟩
    · intro σ ⟨h1, h2⟩
      have h2 : (o ++ o').any (lit σ) = false := h2
      rw [List.any_append, Bool.or_eq_false_iff] at h2
      exact ⟨⟨h1, h2.1⟩, h1, h2.2⟩
    · refine Option.some.inj (hr.symm.trans ?_)
      simp only [components.product, Expr.eval, componentValue, List.replicate, List.append_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
        op_get, get0, get1, get2, get3, get4, op_push, op_join, op_mul, ints, op_cat, List.map_append]
      simp [op_push, op_join, op_cat, op_mul]

/-- The check before `extendBy`. -/
theorem check_some {C : Calls} {D O S H N B P : Expr} {env : Env} {d o s h n b p : Value}
    (h26 : C[26]? = some components.propagate.call) (h27 : C[27]? = some components.branchHolds.call)
    (hc : (Expr.call 27 (.op2 .push (.op2 .push (.op2 .push (.op2 .push (.const (.list #[])) (.call 26
      (.op2 .push (.op2 .push (.op2 .push (.op2 .push (.const (.list #[])) D) O) S) H))) N) B) P)).eval C env = some (.bool true))
    (hD : D.eval C env = some d) (hO : O.eval C env = some o) (hS : S.eval C env = some s) (hH : H.eval C env = some h)
    (hN : N.eval C env = some n) (hB : B.eval C env = some b) (hP : P.eval C env = some p) :
    ∃ a, components.propagate.call [d, o, s, h] = some a ∧ components.branchHolds.call [a, n, b, p] = some (.bool true) := by
  cases e : components.propagate.call [d, o, s, h] with
  | none => simp [Expr.eval, h26, h27, hD, hO, hS, hH, hN, hB, hP, op_push, e] at hc
  | some a =>
    refine ⟨a, rfl, ?_⟩
    simpa [Expr.eval, h26, h27, hD, hO, hS, hH, hN, hB, hP, op_push, e] using hc

/-- One branch: all that starts as `start` says is in the component that `extendBy` gives, and all of that has the literals of the branch. -/
theorem arm {n : Nat} {cs ds : List (List Int)} {outer start o lits free hints : List Int} {a w : Value} {V K k : Nat} {occ : Array Value}
    (hd : InScope n ds) (hf : ∀ σ, cnf σ cs = true → cnf σ ds = true) (hocc : Occ n cs occ) (ho : Scope n o) (hp : ComponentOk cs n V o K k)
    (h1 : components.propagate.call [impliedValue n cs ds, ints outer, ints start, ints hints] = some a)
    (h2 : components.branchHolds.call [a, .int n, branchValue lits free hints, componentValue n cs V o K k] = some (.bool true))
    (h3 : components.extendBy.call [.list #[cnfValue n cs, .list occ], componentValue n cs V o K k, branchValue lits free hints] = some w) :
    ∃ V' K' k' : Nat, w = extendedValue V' K' k' ∧
      Upper n V' (fun σ => (cnf σ cs = true ∧ clause σ outer = false) ∧ ∀ l ∈ start, lit σ l = true) k' ∧
      Lower cs n V' K' lits k' ∧ ∀ l ∈ lits, l ≠ 0 := by
  obtain ⟨a, rfl, hk⟩ := propagate_some hd h1
  obtain ⟨ha, hb⟩ := branchHolds_some h2
  obtain ⟨V', K', k', rfl, hu, hl, hz⟩ := extendBy_some hocc h3
  refine ⟨V', K', k', rfl, hu _ ?_ (hp.upper.weaken ?_), hl hp.lower, hz⟩
  · intro σ hσ l hm h0
    have := hk (-l) (by omega) (ha l hm) σ ⟨hf σ hσ.1.1, hσ.1.2, hσ.2⟩
    rw [lit_neg h0] at this
    simpa using this
  · intro σ hσ
    refine ⟨hσ.1.1, Bool.eq_false_iff.mpr fun e => ?_⟩
    obtain ⟨l, hm, e⟩ := List.any_eq_true.mp e
    rw [hk l (ho l hm).1 (hb l hm) σ ⟨hf σ hσ.1.1, hσ.1.2, hσ.2⟩] at e
    cases e

theorem promised5 {C : Calls} {t1 t2 t3 t4 t5 : Ty} {args : List Value} (h : Promised C [t1, t2, t3, t4, t5] args) :
    ∃ a b c d e, args = [a, b, c, d, e] ∧ t1.Ok C a ∧ t2.Ok C b ∧ t3.Ok C c ∧ t4.Ok C d ∧ t5.Ok C e := by
  match args, h with
  | [a, b, c, d, e], h => exact ⟨a, b, c, d, e, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

include hF hI hP in
theorem imply_ok : Keeps C components.imply components.imply.call := by
  intro args v ha h
  refine (component_iff hP).mpr ?_
  match args, ha with
  | [x, y, z, o, b], ha =>
    obtain ⟨hx, hy, hz, ho, hb, -⟩ := ha
    obtain ⟨n, cs, ds, hc, hd, hf, rfl⟩ := (implied_iff hF).mp hx
    obtain ⟨n1, cs1, occ, hocc, rfl⟩ := index_iff hI hy
    obtain ⟨n2, cs2, V, o', K, k, -, ho', hp, rfl⟩ := (component_iff hP).mp hz
    obtain ⟨outer, rfl⟩ := (ints_ok _).mp ho
    obtain ⟨lits, free, hints, rfl⟩ := branch_some hb
    obtain ⟨env, h, hr⟩ := call_some h
    obtain ⟨e1, h1, h2⟩ := seq_some h
    obtain ⟨hq, rfl⟩ := require_some h1
    obtain ⟨e2, h2, h3⟩ := seq_some h2
    obtain ⟨hr1, rfl⟩ := require_some h2
    obtain ⟨w, hw, rfl⟩ := set_some h3
    obtain ⟨hq, hs⟩ := and_true hq
    obtain ⟨hq1, hq2⟩ := and_true hq
    obtain ⟨rfl, rfl⟩ := same_cnf hq1 rfl rfl
    obtain ⟨e, rfl⟩ := same_cnf (n := n2) (cs := cs2) hq2 rfl rfl
    cases Int.ofNat.inj e
    rw [eval_call (run := cnf.inScope.call) rfl (vs := [.int n, ints outer]) rfl, inScope_run] at hs
    have hs := scopeB_iff.mp (Value.bool.inj (Option.some.inj hs))
    obtain ⟨occ, rfl, hoc⟩ := occurrences_some hc hocc
    obtain ⟨a, h4, h5⟩ := check_some rfl rfl hr1 rfl rfl rfl rfl rfl rfl rfl
    have h6 := (eval_call (run := components.extendBy.call) rfl rfl).symm.trans hw
    obtain ⟨V', K', k', rfl, hu, hl, -⟩ := arm (start := []) hd hf hoc ho' hp h4 h5 h6
    refine ⟨n, _, V', outer, K', k', hc, hs, ⟨hu.weaken fun σ hσ => ⟨hσ, by simp⟩, hl.forget⟩, ?_⟩
    refine Option.some.inj (hr.symm.trans ?_)
    simp [components.imply, Expr.eval, componentValue, extendedValue, op_get, get0, get1, get2, op_push]

include hF hI hP in
theorem split_ok : Keeps C components.split components.split.call := by
  intro args v ha h
  refine (component_iff hP).mpr ?_
  obtain ⟨x, y, z, w, b, rfl, hx, hy, hz, hw, hb⟩ := promised5 ha
  · skip
    obtain ⟨n, cs, ds, hc, hd, hf, rfl⟩ := (implied_iff hF).mp hx
    obtain ⟨n1, cs1, occ, hocc, rfl⟩ := index_iff hI hy
    obtain ⟨n2, cs2, V, o, K, k, -, ho, hp, rfl⟩ := (component_iff hP).mp hz
    obtain ⟨n3, cs3, V', o', K', k', -, ho', hp', rfl⟩ := (component_iff hP).mp hw
    obtain ⟨outer, on, l, f, hi, l', f', hi', rfl⟩ := split_some hb
    obtain ⟨env, h, hr⟩ := call_some h
    obtain ⟨e1, h1, h⟩ := seq_some h
    obtain ⟨e2, h2, h⟩ := seq_some h
    obtain ⟨e3, h3, h⟩ := seq_some h
    obtain ⟨e4, h4, h⟩ := seq_some h
    obtain ⟨e5, h5, h⟩ := seq_some h
    obtain ⟨e6, h6, h⟩ := seq_some h
    obtain ⟨e7, h7, h⟩ := seq_some h
    obtain ⟨e8, h8, h⟩ := seq_some h
    obtain ⟨e9, h9, h⟩ := seq_some h
    obtain ⟨e10, h10, h⟩ := seq_some h
    obtain ⟨e11, h11, h12⟩ := seq_some h
    cases h1
    obtain ⟨hq, rfl⟩ := require_some h2
    obtain ⟨hq, hs⟩ := and_true hq
    obtain ⟨hq, hq3⟩ := and_true hq
    obtain ⟨hq1, hq2⟩ := and_true hq
    obtain ⟨rfl, rfl⟩ := same_cnf hq1 rfl rfl
    obtain ⟨e, rfl⟩ := same_cnf (n := n2) (cs := cs2) hq2 rfl rfl
    cases Int.ofNat.inj e
    obtain ⟨e, rfl⟩ := same_cnf (n := n3) (cs := cs3) hq3 rfl rfl
    cases Int.ofNat.inj e
    rw [eval_call (run := cnf.inScope.call) rfl (vs := [.int n, ints outer]) rfl, inScope_run] at hs
    have hs := scopeB_iff.mp (Value.bool.inj (Option.some.inj hs))
    obtain ⟨occ, rfl, hoc⟩ := occurrences_some hc hocc
    obtain ⟨hr1, rfl⟩ := require_some h3
    obtain ⟨hr2, rfl⟩ := require_some h4
    obtain ⟨a, a1, a2⟩ := check_some rfl rfl hr1 rfl rfl rfl rfl rfl rfl rfl
    obtain ⟨b, b1, b2⟩ := check_some (s := ints [-on]) rfl rfl hr2 rfl rfl
      (by simp [Expr.eval, op_get, get1, op_mul, op_add, op_push, ints]) rfl rfl rfl rfl
    cases h5
    let D : Value := impliedValue n cs1 ds
    let X : Value := .list #[cnfValue n cs1, .list occ]
    let P : Value := componentValue n cs1 V o K k
    let Q : Value := componentValue n cs1 V' o' K' k'
    let S : Value := .list #[ints outer, .int on, branchValue l f hi, branchValue l' f' hi']
    obtain ⟨va, u, rfl, hon⟩ := any_some (n := l.length) (s := 6) (i := 7)
      (E := fun v w => [D, X, P, Q, S, .int n, v, w, .int 0, .int 0, .int 0]) places h6 (by ev [S, branchValue])
    cases h7
    obtain ⟨vb, u, rfl, hoff⟩ := any_some (n := l'.length) (s := 8) (i := 7)
      (E := fun v w => [D, X, P, Q, S, .int n, va, w, v, .int 0, .int 0]) places h8 (by ev [S, branchValue])
    obtain ⟨hab, rfl⟩ := require_some h9
    obtain ⟨hva, hvb⟩ := and_true hab
    have hon : on ∈ l := by
      rcases hon (Option.some.inj hva) with e | ⟨j, u, hj, e⟩
      · cases e
      · ev_at e [S, branchValue, get_ints hj]
        rw [← e]; exact List.getElem_mem hj
    have hoff : -on ∈ l' := by
      rcases hoff (Option.some.inj hvb) with e | ⟨j, u, hj, e⟩
      · cases e
      · ev_at e [S, branchValue, get_ints hj]
        rw [← e]; exact List.getElem_mem hj
    obtain ⟨x, hx, rfl⟩ := set_some h10
    obtain ⟨y, hy, rfl⟩ := set_some h11
    have hx := (eval_call (run := components.extendBy.call) rfl rfl).symm.trans hx
    have hy := (eval_call (run := components.extendBy.call) rfl rfl).symm.trans hy
    obtain ⟨V1, K1, k1, rfl, hu1, hl1, hz⟩ := arm (start := [on]) hd hf hoc ho hp a1 a2 hx
    obtain ⟨V2, K2, k2, rfl, hu2, hl2, -⟩ := arm (start := [-on]) hd hf hoc ho' hp' b1 b2 hy
    obtain ⟨hv, rfl⟩ := require_some h12
    obtain ⟨z, h1, h2⟩ := eq_true hv
    cases h1
    cases Int.ofNat.inj (Value.int.inj (Option.some.inj h2))
    have h0 := hz on hon
    refine ⟨n, _, V1, outer, K1 &&& K2, k1 + k2, hc, hs, ⟨hu1.split hu2 fun σ hσ => ?_, hl1.split hl2 h0 hon hoff⟩, ?_⟩
    · cases e : lit σ on
      · exact .inr ⟨hσ, by simp [lit_neg h0, e]⟩
      · exact .inl ⟨hσ, by simp [e]⟩
    · refine Option.some.inj (hr.symm.trans ?_)
      simp [components.split, Expr.eval, componentValue, extendedValue, op_get, get0, get1, get2, get3, get4, op_push, op_meet, op_add, S, X]

include hF hN in
theorem unsat_ok : Keeps C components.unsat components.unsat.call := by
  intro args v ha h
  refine (counted_iff hN).mpr ?_
  match args, ha with
  | [x, i], ha =>
    obtain ⟨n, cs, ds, hc, hd, hf, rfl⟩ := (implied_iff hF).mp ha.1
    obtain ⟨env, h, hr⟩ := call_some h
    obtain ⟨hq, rfl⟩ := require_some h
    obtain ⟨z, h1, h2⟩ := eq_true hq
    cases h2
    obtain ⟨y, hy, hl⟩ := op1_some h1
    obtain ⟨d, hm, rfl⟩ := get_cls_some (i := i) hy
    rw [len_ints] at hl
    have hl : d.length = 0 := Int.ofNat.inj (Value.int.inj (Option.some.inj hl))
    cases List.eq_nil_of_length_eq_zero hl
    have no (σ) : cnf σ cs = false := by
      apply Bool.eq_false_iff.mpr
      intro e
      have := List.all_eq_true.mp (hf σ e) [] hm
      cases this
    refine ⟨n, cs, hc, ?_⟩
    have : (table n).countP (fun r => cnf (ofRow r) cs) = 0 := by simp [no]
    rw [this]
    exact (Option.some.inj hr).symm

include hP hN in
theorem whole_ok : Keeps C components.whole components.whole.call := by
  intro args v ha h
  refine (counted_iff hN).mpr ?_
  match args, ha with
  | [x], ha =>
    obtain ⟨n, cs, V, o, K, k, hc, ho, hp, rfl⟩ := (component_iff hP).mp ha.1
    obtain ⟨env, h, hr⟩ := call_some h
    obtain ⟨e1, h1, h⟩ := seq_some h
    obtain ⟨e2, h2, h3⟩ := seq_some h
    cases h1
    obtain ⟨hq, rfl⟩ := require_some h2
    obtain ⟨h4, h5⟩ := and_true hq
    obtain ⟨z, h6, h7⟩ := eq_true h4
    cases h7
    have h6 := (eval_op1 (x := ints o) rfl).symm.trans h6
    rw [len_ints] at h6
    have h6 : o.length = 0 := Int.ofNat.inj (Value.int.inj (Option.some.inj h6))
    cases List.eq_nil_of_length_eq_zero h6
    have hV : (V : Int) = (2 ^ (n + 1) : Nat) + -2 := by
      obtain ⟨z, h1, h2⟩ := eq_true h5
      cases h1
      have hb : Op1.eval .bit (.int ((n + 1 : Nat) : Int)) = some (.int (2 ^ (n + 1) : Nat)) := op_bit _
      rw [eval_op2 (x := .int (2 ^ (n + 1) : Nat)) (y := .int (-2)) ((eval_op1 rfl).trans hb) rfl] at h2
      exact (Value.int.inj (Option.some.inj h2)).symm
    have hV (v) (h1 : 1 ≤ v) (h2 : v ≤ n) : V.testBit v = true := by
      have : V = 2 * (2 ^ n - 1) := by
        have := Nat.pow_succ (n := 2) (m := n)
        have := Nat.two_pow_pos n
        omega
      obtain ⟨v, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
      rw [this, Nat.testBit_succ, Nat.mul_div_cancel_left _ (by omega), Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (by omega)
    have hK : (∃ w, env = [componentValue n cs V [] K k, cnfValue n cs, w]) ∧
        ∀ i c, cs[i]? = some c → K.testBit i = true ∨ ∀ σ, clause σ c = true := by
      rcases ite_some h3 with ⟨-, h3⟩ | ⟨h1, h3⟩
      · have := loop_inv (n := cs.length) (fun i e => (∃ w, e = [componentValue n cs V [] K k, cnfValue n cs, w]) ∧
            ∀ j, j < i → ∀ c, cs[j]? = some c → K.testBit j = true ∨ ∀ σ, clause σ c = true)
          h3 (by ev [components.whole, List.replicate]) ⟨⟨_, rfl⟩, fun j h => absurd h (Nat.not_lt_zero j)⟩ (by
            rintro i e e' hi ⟨⟨w, rfl⟩, ih⟩ h
            have hand : Expr.eval components.whole.calls [componentValue n cs V [] K k, cnfValue n cs, .int i]
                (.op2 .and (.op2 .get (.var 0) (.const (.int 3))) (.op1 .bit (.var 2))) = some (.int (K &&& 2 ^ i : Nat)) :=
              (eval_op2 rfl ((eval_op1 rfl).trans (op_bit i))).trans (op_meet _ _)
            rcases ite_some h with ⟨-, h⟩ | ⟨h1, h⟩
            · obtain ⟨hq, rfl⟩ := require_some h
              rw [eval_call (run := components.tautology.call) rfl (vs := [ints cs[i]]) (by ev [get_cls hi])] at hq
              refine ⟨⟨_, rfl⟩, fun j hj c hcj => ?_⟩
              by_cases e : j = i
              · subst e
                rw [List.getElem?_eq_getElem hi] at hcj
                cases hcj
                exact .inr (tautology_some (hc _ (List.getElem_mem hi)) hq)
              · exact ih j (by omega) c hcj
            · cases h
              have h1 := (eval_op2 hand rfl).symm.trans h1
              rw [op_eq] at h1
              refine ⟨⟨_, rfl⟩, fun j hj c hcj => ?_⟩
              by_cases e : j = i
              · subst e
                left
                cases ht : K.testBit j
                · rw [(and_bit K j).mpr ht] at h1; cases h1
                · rfl
              · exact ih j (by omega) c hcj)
        refine ⟨this.1, fun i c hi => this.2 i ?_ c hi⟩
        exact (List.getElem?_eq_some_iff.mp hi).1
      · cases h3
        refine ⟨⟨_, rfl⟩, fun i c hi => .inl ?_⟩
        have hb : Op1.eval .bit (.int cs.length) = some (.int (2 ^ cs.length : Nat)) := op_bit _
        obtain ⟨y, h1, h2⟩ := op1_some h1
        have h1 := (eval_op2 (x := .int K) (y := .int ((2 ^ cs.length : Nat) + -1)) rfl
          ((eval_op2 (x := .int (2 ^ cs.length : Nat)) (y := .int (-1))
            ((eval_op1 (x := .int cs.length) (by ev [components.whole, List.replicate])).trans hb) rfl).trans rfl)).symm.trans h1
        rw [op_eq] at h1
        cases h1
        have h2 : (!decide (Value.int K = .int ((2 ^ cs.length : Nat) + -1))) = false := Value.bool.inj (Option.some.inj h2)
        have h2 : (K : Int) = (2 ^ cs.length : Nat) + -1 := by simpa using h2
        have : K = 2 ^ cs.length - 1 := by
          have := Nat.two_pow_pos cs.length
          omega
        rw [this, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨⟨w, rfl⟩, hK⟩ := hK
    refine ⟨n, cs, hc, ?_⟩
    rw [root_count hV hK hp]
    exact (Option.some.inj hr).symm

theorem admitted : components.lib.Admitted := by
  intro i f run hf hr hc
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 21 | 22 | 26 | 27 | 28 | 32 => cases hf; cases hc
  | 19 => cases hf; cases hr; exact start_ok rfl
  | 20 => cases hf; cases hr; exact learn_ok rfl
  | 23 => cases hf; cases hr; exact index_ok rfl rfl
  | 24 => cases hf; cases hr; exact empty_ok rfl rfl
  | 25 => cases hf; cases hr; exact product_ok rfl
  | 29 => cases hf; cases hr; exact imply_ok rfl rfl rfl
  | 30 => cases hf; cases hr; exact split_ok rfl rfl rfl
  | 31 => cases hf; cases hr; exact unsat_ok rfl rfl
  | 33 => cases hf; cases hr; exact whole_ok rfl rfl
  | _ + 34 => cases hf

end Cert.Components
