import Cover.Proof.Ok
/-
Every function of `cover.lib` that returns a type with an invariant keeps the invariants.
-/
namespace Cert.Cover
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Arjun

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {C : Calls}

theorem variable_eval (hc : C[44]? = some arjun.variable.call) {a : Expr} {env : Env} {l : Int} (ha : a.eval C env = some (.int l)) :
    (Expr.call 44 (.op2 .push (.const (.list #[])) a)).eval C env = some (.int l.natAbs) := by
  rw [eval_call hc (vs := [.int l]) (by ev [ha]), variable_run]

theorem has_eval (hc : C[9]? = some components.has.call) {a b : Expr} {env : Env} {V i : Nat} (ha : a.eval C env = some (.int V))
    (hb : b.eval C env = some (.int i)) :
    (Expr.call 9 (.op2 .push (.op2 .push (.const (.list #[])) a) b)).eval C env = some (.bool (V.testBit i)) := by
  rw [eval_call hc (vs := [.int V, .int i]) (by ev [ha, hb]), has_run]

theorem ne_of_eq_false {a b : Expr} {env : Env} {x y : Value} (h : (Expr.op2 .eq a b).eval C env = some (.bool false))
    (ha : a.eval C env = some x) (hb : b.eval C env = some y) : x ≠ y := by
  rw [eval_op2 ha hb, op_eq] at h
  simpa using h

theorem push_cls (xs : List (List Int)) (c : List Int) : Op2.eval .push (cls xs) (ints c) = some (cls (xs ++ [c])) := by
  rw [cls_snoc]; rfl

/-- The clauses of the set, in their order: the first `k`. -/
def keep (cs : List (List Int)) (A k : Nat) : List (List Int) := (List.range k).filterMap fun i => if A.testBit i then cs[i]? else none

theorem keep_succ (cs : List (List Int)) (A : Nat) {k : Nat} (hk : k < cs.length) :
    keep cs A (k + 1) = keep cs A k ++ if A.testBit k then [cs[k]] else [] := by
  unfold keep
  rw [List.range_succ, List.filterMap_append]
  by_cases h : A.testBit k = true <;> simp [h, List.getElem?_eq_getElem hk]

theorem mem_keep {cs : List (List Int)} {A k : Nat} {d : List Int} : d ∈ keep cs A k ↔ ∃ i, i < k ∧ A.testBit i = true ∧ cs[i]? = some d := by
  unfold keep
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, h⟩
    by_cases hA : A.testBit i = true
    · rw [if_pos hA] at h; exact ⟨i, List.mem_range.mp hi, hA, h⟩
    · rw [if_neg hA] at h; cases h
  · rintro ⟨i, hi, hA, h⟩
    exact ⟨i, List.mem_range.mpr hi, by rw [if_pos hA]; exact h⟩

variable (hI : C[28]? = some components.Index.invariant.call) (hR : C[43]? = some arjun.Reduced.invariant.call)

include hI hR in
theorem hideBlocked_keeps : Keeps C cover.hideBlocked cover.hideBlocked.call := by
  intro args v ha h
  refine (reduced_iff hR).mpr ?_
  obtain ⟨X, P, D, rfl, hX, hP, hD⟩ := promised3 ha
  obtain ⟨n', cs', occ, hocc, rfl⟩ := index_iff hI hX
  obtain ⟨n, cs, vs, rfl⟩ := problem_ok.mp hP
  obtain ⟨ds, rfl⟩ := (drops_ok _).mp hD
  have c2 : cover.hideBlocked.calls[2]? = some cnf.wellFormed.call := rfl
  have c9 : cover.hideBlocked.calls[9]? = some components.has.call := rfl
  have c16 : cover.hideBlocked.calls[16]? = some components.setOf.call := rfl
  have c44 : cover.hideBlocked.calls[44]? = some arjun.variable.call := rfl
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  cases val_of hz (y := cnfValue n cs) (by ev [cover.hideBlocked, problemValue])
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  cases val_of hz (y := .int n) (by ev [cover.hideBlocked, cnfValue])
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  obtain ⟨q1, q2⟩ := and_true hq
  obtain ⟨z, hz1, hz2⟩ := eq_true q1
  cases val_of hz1 (y := cnfValue n' cs') (by ev [cover.hideBlocked])
  obtain ⟨rfl, rfl⟩ := cnf_inj (val_of hz2 (y := cnfValue n cs) (by ev [cover.hideBlocked]))
  rw [eval_call c2 (vs := [cnfValue n cs]) (by ev [cover.hideBlocked]), wellFormed_run] at q2
  obtain ⟨n, rfl, hc⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj q2))
  obtain ⟨a, rfl, hoc⟩ := occurrences_full hc hocc
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  rw [eval_call c16 (vs := [.int n, ints vs]) (by ev [cover.hideBlocked, problemValue])] at hz
  obtain ⟨hv, rfl⟩ := setOf_some hz
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  have hpow : (2 : Int) ^ cs.length + -1 = ((2 ^ cs.length - 1 : Nat) : Int) := by
    have : ((2 ^ cs.length : Nat) : Int) = (2 : Int) ^ cs.length := by simp
    have := Nat.two_pow_pos cs.length
    omega
  cases val_of hz (y := .int (2 ^ cs.length - 1 : Nat)) (by ev [cover.hideBlocked, cnfValue, len_cls, op_bit, hpow])
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  have hfill : Op2.eval .fill (.int (2 * (n : Int) + 1)) (.int (-1)) = some (.list (Array.replicate (2 * n + 1) (.int (-1)))) := op_fill (2 * n + 1) _
  cases val_of hz (y := .list (Array.replicate (2 * n + 1) (.int (-1)))) (by ev [cover.hideBlocked, hfill])
  obtain ⟨e1, h1, h⟩ := seq_some h
  let E (A : Nat) (mk : Array Value) (w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 : Value) : Env :=
    [.list #[cnfValue n cs, .list a], problemValue n cs vs, dropsV ds, cnfValue n cs, .int n, .int (setN vs), .int A, .list mk, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19]
  obtain ⟨A, mk, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, rfl, hinv, -⟩ := loop_inv (n := ds.length)
    (fun s e => ∃ (A : Nat) (mk : Array Value) (w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 : Value), e = E A mk w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 ∧
      (∀ τ, Holds cs A τ → ∃ σ, cnf σ cs = true ∧ ∀ v, (setN vs).testBit v = true → σ v = τ v) ∧
      ∀ j v, Value.get mk j = some v → ∃ u : Int, v = .int u ∧ u < s)
    h1 (by ev [cover.hideBlocked, len_drops]) ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, fun τ hτ => ⟨τ, List.all_eq_true.mpr fun c hcm => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcm
        exact hτ i _ (List.getElem?_eq_getElem hi) (by simp [hi]), fun _ _ => rfl⟩, fun j v hj => by
        obtain ⟨rfl, -, -⟩ := get_fill hj
        exact ⟨-1, rfl, by omega⟩⟩ (by
      rintro s e e' hs ⟨A, mk, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, rfl, hinv, hmk⟩ h
      obtain ⟨ci, pl, os, hds⟩ : ∃ ci pl os, ds[s] = (ci, pl, os) := ⟨_, _, _, rfl⟩
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨z, hz, rfl⟩ := set_some h1
      cases val_of hz (y := .int ci) (by ev [E, get_drops hs, hds, drop0])
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨z, hz, rfl⟩ := set_some h1
      obtain ⟨p, q, hp, hq', hg⟩ := op2_some hz
      cases val_of hp (y := cls cs) (by ev [E, cnfValue])
      cases val_of hq' (y := .int ci) (by ev [E])
      obtain ⟨i, hm, c, hci, rfl⟩ := map_get (f := ints) hg
      cases hm
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨z, hz, rfl⟩ := set_some h1
      obtain ⟨p, q, hp, hq', hg⟩ := op2_some hz
      cases val_of hp (y := ints c) (by ev [E])
      cases val_of hq' (y := .int pl) (by ev [E, get_drops hs, hds, drop1])
      obtain ⟨pl, hm, l, hl, rfl⟩ := map_get (f := Value.int) hg
      cases hm
      have hlc : l ∈ c := List.mem_of_getElem? hl
      have hsc := hc c (List.mem_of_getElem? hci)
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨hq, rfl⟩ := require_some h1
      obtain ⟨q1, q2⟩ := and_true hq
      have hAi : A.testBit i = true :=
        Value.bool.inj (val_of q1 (has_eval c9 (a := .var 6) (b := .var 9) (V := A) (i := i) (by ev [E]) (by ev [E])))
      have hS : (setN vs).testBit l.natAbs = false :=
        Value.bool.inj (val_of (not_true q2) (has_eval c9 (a := .var 5) (V := setN vs) (i := l.natAbs) (by ev [E])
          (variable_eval c44 (a := .var 11) (l := l) (by ev [E]))))
      -- the literals of the clause are marked
      obtain ⟨e1, h1, h⟩ := seq_some h
      simp only [E, List.set_cons_succ, List.set_cons_zero] at h1
      obtain ⟨mk', w12', rfl, hm1, hm2⟩ := put_loop (s := 7) (i := 12)
        (E := fun x w => [.list #[cnfValue n cs, .list a], problemValue n cs vs, dropsV ds, cnfValue n cs, .int n, .int (setN vs), .int A, x,
          .int s, .int i, ints c, .int l, w, w13, w14, w15, w16, w17, w18, w19]) places
        (fun mk => (∀ j v, Value.get mk j = some v → ∃ u : Int, v = .int u ∧ u ≤ s) ∧ ∀ j, Value.get mk j = some (.int s) → ∃ y ∈ c, j = n + y)
        (n := c.length) (a := mk) (w := w12) h1 (by ev [len_ints])
        ⟨fun j v hj => by obtain ⟨u, rfl, hu⟩ := hmk j v hj; exact ⟨u, rfl, by omega⟩, fun j hj => by
          obtain ⟨u, e, hu⟩ := hmk j _ hj
          cases e
          omega⟩
        (fun k a b v j hk ha hv hj hp => by
          ev_at hv []
          subst hv
          ev_at hj [get_ints hk]
          subst hj
          refine ⟨fun j v hj => ?_, fun j hj => ?_⟩
          · rw [hp.2] at hj
            by_cases e : j = n + c[k]
            · rw [if_pos e] at hj; cases hj; exact ⟨s, rfl, by omega⟩
            · rw [if_neg e] at hj; exact ha.1 j v hj
          · rw [hp.2] at hj
            by_cases e : j = n + c[k]
            · exact ⟨c[k], List.getElem_mem hk, e⟩
            · rw [if_neg e] at hj; exact ha.2 j hj)
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨z, hz, rfl⟩ := set_some h1
      cases val_of hz (y := .int 0) (by ev [])
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨z, hz, rfl⟩ := set_some h1
      cases val_of hz (y := hitsV os) (by ev [get_drops hs, hds, drop2])
      -- each of the others has a literal that is negated in the clause
      obtain ⟨e1, h1, h⟩ := seq_some h
      let E2 (T : Nat) (u15 u16 u17 : Value) : Env :=
        [.list #[cnfValue n cs, .list a], problemValue n cs vs, dropsV ds, cnfValue n cs, .int n, .int (setN vs), .int A, .list mk',
          .int s, .int i, ints c, .int l, w12', .int T, hitsV os, u15, u16, u17, w18, w19]
      obtain ⟨T, u15, u16, u17, rfl, hT⟩ := loop_inv (n := os.length)
        (fun k e => ∃ (T : Nat) (u15 u16 u17 : Value), e = E2 T u15 u16 u17 ∧
          ∀ j, T.testBit j = true → ∃ d, cs[j]? = some d ∧ ∃ x ∈ d, -x ∈ c ∧ x ≠ -l)
        h1 (by ev [len_hits]) ⟨0, _, _, _, rfl, fun j hj => by simp at hj⟩ (by
          rintro k e e' hk ⟨T, u15, u16, u17, rfl, hT⟩ h
          obtain ⟨e1, h1, h⟩ := seq_some h
          obtain ⟨z, hz, rfl⟩ := set_some h1
          obtain ⟨p, q, hp, hq', hg⟩ := op2_some hz
          cases val_of hp (y := cls cs) (by ev [E2, cnfValue])
          cases val_of hq' (y := .int os[k].1) (by ev [E2, get_hits hk, hit0])
          obtain ⟨j', hm, d, hdj, rfl⟩ := map_get (f := ints) hg
          have ej : os[k].1 = (j' : Int) := Value.int.inj hm
          obtain ⟨e1, h1, h⟩ := seq_some h
          obtain ⟨z, hz, rfl⟩ := set_some h1
          obtain ⟨p, q, hp, hq', hg⟩ := op2_some hz
          cases val_of hp (y := ints d) (by ev [E2])
          obtain ⟨p', -, x, hx, rfl⟩ := map_get (f := Value.int) hg
          have hxd : x ∈ d := List.mem_of_getElem? hx
          obtain ⟨e1, h1, h⟩ := seq_some h
          obtain ⟨hq, rfl⟩ := require_some h1
          obtain ⟨q1, q2⟩ := and_true hq
          obtain ⟨z, hz1, hz2⟩ := eq_true q1
          cases val_of hz2 (y := .int s) (by ev [E2])
          obtain ⟨p, q, hp, hq', hg⟩ := op2_some hz1
          cases val_of hp (y := .list mk') (by ev [E2])
          cases val_of hq' (y := .int (n + -1 * x)) (by ev [E2])
          rw [op_get] at hg
          obtain ⟨y, hy, ey⟩ := hm2 _ hg
          have hxc : -x ∈ c := by
            have : y = -x := by omega
            rw [← this]; exact hy
          have hne : x ≠ -l := by
            have := ne_of_eq_false (x := .int x) (y := .int (0 + -1 * l)) (not_true q2) (by ev [E2]) (by ev [E2])
            intro e
            exact this (by rw [e]; congr 1; omega)
          obtain ⟨z, hz, rfl⟩ := set_some h
          cases val_of hz (y := .int (T ||| 2 ^ j' : Nat)) (by ev [E2, get_hits hk, hit0, ej, join_pow])
          refine ⟨T ||| 2 ^ j', .int k, ints d, .int x, by simp [E2], fun j hj => ?_⟩
          rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hj
          rcases hj with hj | rfl
          · exact hT j hj
          · exact ⟨d, hdj, x, hxd, hxc, hne⟩)
      -- these are all clauses that are still there and have the negated literal
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨z, hz, rfl⟩ := set_some h1
      obtain ⟨p, q, hp, hq', hv⟩ := op2_some hz
      obtain ⟨p2, q2, hp2, hq2, hg⟩ := op2_some hp
      cases val_of hp2 (y := .list a) (by ev [E2])
      cases val_of hq2 (y := .int (n + -1 * l)) (by ev [E2])
      rw [op_get] at hg
      obtain ⟨s0, hs0⟩ := hoc.1 (n + -1 * l) (by have := (hsc l hlc).2; omega) (by have := (hsc l hlc).2; omega)
      cases hs0.symm.trans hg
      cases val_of hq' (y := .int A) (by ev [E2])
      rw [op_meet] at hv
      cases hv
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨hq, rfl⟩ := require_some h1
      have hsub : (s0 &&& A) &&& T = s0 &&& A := subset_some hq (by ev [E2]) (by ev [E2])
      have hb : ∀ j d, cs[j]? = some d → A.testBit j = true → -l ∈ d → ∃ x ∈ d, -x ∈ c ∧ x ≠ -l := by
        intro j d hd hj hm
        obtain ⟨s1, h1, h2⟩ := hoc.2 j d (List.getElem?_eq_some_iff.mp hd).1 hd (-l) hm
        rw [show (n : Int) + -l = n + -1 * l by omega] at h1
        cases hs0.symm.trans h1
        have : ((s0 &&& A) &&& T).testBit j = true := by rw [hsub, Nat.testBit_and, h2, hj]; rfl
        rw [Nat.testBit_and, Bool.and_eq_true] at this
        obtain ⟨d', hd', hx⟩ := hT j this.2
        cases hd.symm.trans hd'
        exact hx
      obtain ⟨z, hz, rfl⟩ := set_some h
      have hge := Nat.ge_two_pow_of_testBit hAi
      have hsubI : (A : Int) + -(2 : Int) ^ i = ((A - 2 ^ i : Nat) : Int) := by
        have : ((2 ^ i : Nat) : Int) = (2 : Int) ^ i := by simp
        omega
      have hbit : Op1.eval .bit (.int (i : Int)) = some (.int ((2 : Int) ^ i)) := by
        have := op_bit i
        simpa using this
      cases val_of hz (y := .int (A - 2 ^ i : Nat)) (by ev [E2, hbit, hsubI])
      refine ⟨A - 2 ^ i, mk', .int s, .int i, ints c, .int l, w12', .int T, hitsV os, u15, u16, u17, .int (s0 &&& A : Nat), w19, by simp [E2, E], fun τ hτ => ?_, fun j v hj => ?_⟩
      · obtain ⟨τ', h1, h2⟩ := blocked_step (A := A) (S := setN vs) hc hci hlc hS hb (σ := τ)
          fun j d hd hj hne => hτ j d hd (clear_bit hAi hj hne)
        obtain ⟨σ, h3, h4⟩ := hinv τ' h1
        exact ⟨σ, h3, fun v hv => by rw [h4 v hv, h2 v hv]⟩
      · obtain ⟨u, rfl, hu⟩ := hm1 j v hj
        exact ⟨u, rfl, by omega⟩)
  -- the clauses that are left
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  cases val_of hz (y := cls []) (by ev [E, cls])
  obtain ⟨u9, rfl⟩ := loop_inv (n := cs.length)
    (fun k e => ∃ u9, e = [.list #[cnfValue n cs, .list a], problemValue n cs vs, dropsV ds, cnfValue n cs, .int n, .int (setN vs), .int A,
      .list mk, w8, u9, w10, w11, w12, w13, w14, w15, w16, w17, w18, cls (keep cs A k)])
    h (by ev [E, cnfValue, len_cls]) ⟨_, rfl⟩ (by
      rintro k e e' hk ⟨u9, rfl⟩ h
      rcases ite_some h with ⟨hc', h⟩ | ⟨hc', h⟩
      · have hA : A.testBit k = true :=
          Value.bool.inj (val_of hc' (has_eval c9 (a := .var 6) (b := .var 9) (V := A) (i := k) (by ev []) (by ev [])))
        obtain ⟨z, hz, rfl⟩ := set_some h
        cases val_of hz (y := cls (keep cs A k ++ [cs[k]])) (by ev [cnfValue, get_cls hk, push_cls])
        exact ⟨.int k, by simp [keep_succ cs A hk, hA]⟩
      · have hA : A.testBit k = false :=
          Value.bool.inj (val_of hc' (has_eval c9 (a := .var 6) (b := .var 9) (V := A) (i := k) (by ev []) (by ev [])))
        rw [Stmt.exec] at h
        cases h
        exact ⟨.int k, by simp [keep_succ cs A hk, hA]⟩)
  have hrest : InScope n (keep cs A cs.length) := fun d hd => by
    obtain ⟨i, -, -, hi⟩ := mem_keep.mp hd
    exact hc d (List.mem_of_getElem? hi)
  have hW := within_setN hv
  refine ⟨n, cs, vs, n, keep cs A cs.length, vs, 0, hc, hv, hrest, hv, ?_, ?_⟩
  · rw [Nat.pow_zero, Nat.one_mul]
    refine Nat.le_antisymm (projected_le hrest hW hW fun σ hσ => ⟨σ, List.all_eq_true.mpr fun d hd => ?_, fun _ _ => rfl⟩)
      (projected_le hc hW hW fun σ hσ => hinv σ fun i c hci hi => ?_)
    · obtain ⟨i, -, -, hi⟩ := mem_keep.mp hd
      exact List.all_eq_true.mp hσ d (List.mem_of_getElem? hi)
    · exact List.all_eq_true.mp hσ c (mem_keep.mpr ⟨i, (List.getElem?_eq_some_iff.mp hci).1, hi, hci⟩)
  · exact Option.some.inj (hr.symm.trans (by ev [cover.hideBlocked, problemValue, cnfValue]))

end Cert.Cover
