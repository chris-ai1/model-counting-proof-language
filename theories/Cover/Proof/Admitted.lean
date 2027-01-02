import Diagrams.Proof.Ok
import Cover.Proof.Ok
/-
Every function of `cover.lib` that returns a type with an invariant keeps the invariants.
-/
namespace Cert.Cover
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Arjun Cert.Diagrams

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {C : Calls}

theorem variable_eval (hc : C[49]? = some arjun.variable.call) {a : Expr} {env : Env} {l : Int} (ha : a.eval C env = some (.int l)) :
    (Expr.call 49 (.op2 .push (.const (.list #[])) a)).eval C env = some (.int l.natAbs) := by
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

variable (hI : C[31]? = some components.Index.invariant.call) (hR : C[48]? = some arjun.Reduced.invariant.call)

include hI hR in
theorem hideBlocked_keeps : Keeps C cover.hideBlocked cover.hideBlocked.call := by
  intro args v ha h
  refine (reduced_iff hR).mpr ?_
  obtain ⟨X, P, D, rfl, hX, hP, hD⟩ := promised3 ha
  obtain ⟨n', cs', occ, xps, xpl, hocc, -, -, rfl⟩ := index_iff hI hX
  obtain ⟨n, cs, vs, rfl⟩ := problem_ok.mp hP
  obtain ⟨ds, rfl⟩ := (drops_ok _).mp hD
  have c2 : cover.hideBlocked.calls[2]? = some cnf.wellFormed.call := rfl
  have c9 : cover.hideBlocked.calls[9]? = some components.has.call := rfl
  have c16 : cover.hideBlocked.calls[16]? = some components.setOf.call := rfl
  have c49 : cover.hideBlocked.calls[49]? = some arjun.variable.call := rfl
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
    [.list #[cnfValue n cs, .list a, xps, xpl], problemValue n cs vs, dropsV ds, cnfValue n cs, .int n, .int (setN vs), .int A, .list mk, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19]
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
          (variable_eval c49 (a := .var 11) (l := l) (by ev [E]))))
      -- the literals of the clause are marked
      obtain ⟨e1, h1, h⟩ := seq_some h
      simp only [E, List.set_cons_succ, List.set_cons_zero] at h1
      obtain ⟨mk', w12', rfl, hm1, hm2⟩ := put_loop (s := 7) (i := 12)
        (E := fun x w => [.list #[cnfValue n cs, .list a, xps, xpl], problemValue n cs vs, dropsV ds, cnfValue n cs, .int n, .int (setN vs), .int A, x,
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
        [.list #[cnfValue n cs, .list a, xps, xpl], problemValue n cs vs, dropsV ds, cnfValue n cs, .int n, .int (setN vs), .int A, .list mk',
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
    (fun k e => ∃ u9, e = [.list #[cnfValue n cs, .list a, xps, xpl], problemValue n cs vs, dropsV ds, cnfValue n cs, .int n, .int (setN vs), .int A,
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

/-! `covered` -/

theorem promised10 {C : Calls} {t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 : Ty} {args : List Value}
    (h : Promised C [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10] args) :
    ∃ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10, args = [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] ∧ t1.Ok C a1 ∧ t2.Ok C a2 ∧ t3.Ok C a3 ∧
      t4.Ok C a4 ∧ t5.Ok C a5 ∧ t6.Ok C a6 ∧ t7.Ok C a7 ∧ t8.Ok C a8 ∧ t9.Ok C a9 ∧ t10.Ok C a10 := by
  match args, h with
  | [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10], h =>
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩

theorem lt_true {a b : Expr} {env : Env} {x y : Int} (h : (Expr.op2 .lt a b).eval C env = some (.bool true))
    (ha : a.eval C env = some (.int x)) (hb : b.eval C env = some (.int y)) : x < y := by
  rw [eval_op2 ha hb, op_lt] at h
  simpa using h

theorem push_ints (xs : List Int) (x : Int) : Op2.eval .push (ints xs) (.int x) = some (ints (xs ++ [x])) := by
  rw [ints_snoc]; rfl

theorem bit_pow (k : Nat) : Op1.eval .bit (.int (k : Int)) = some (.int ((2 : Int) ^ k)) := by
  have := op_bit k
  simpa using this

/-- Where the table of true literals has `true`: in a finished row, or in the row that is being filled. -/
def YesSound (n : Nat) (ws : List (List Int)) (j : Nat) (cur : List Int) (a : Array Value) : Prop :=
  ∀ (j' : Nat) (row : Array Value) (i : Int), Value.get a j' = some (.list row) → Value.get row i = some (.bool true) →
    (j' < j ∧ ∃ w', ws[j']? = some w' ∧ i - n ∈ w') ∨ (j' = j ∧ i - n ∈ cur)

def YesFull (n j : Nat) (cur : List Int) (a : Array Value) : Prop :=
  ∀ l ∈ cur, ∃ row, Value.get a j = some (.list row) ∧ Value.get row (n + l) = some (.bool true)

theorem yes_init (n r : Nat) (ws : List (List Int)) :
    YesSound n ws 0 [] (Array.replicate r (.list (Array.replicate (2 * n + 1) (.bool false)))) := by
  intro j' row i h1 h2
  have := (get_fill h1).1
  cases this
  have := (get_fill h2).1
  cases this

theorem yes_step {n j : Nat} {ws : List (List Int)} {cur : List Int} {x : Int} {a a' row b : Array Value}
    (hs : YesSound n ws j cur a) (hf : YesFull n j cur a) (hrow : Value.get a j = some (.list row))
    (hb : Put row (n + x) (.bool true) b) (ha : Put a j (.list b) a') :
    YesSound n ws j (cur ++ [x]) a' ∧ YesFull n j (cur ++ [x]) a' := by
  constructor
  · intro j' r i h1 h2
    rw [ha.2] at h1
    by_cases e : (j' : Int) = j
    · rw [if_pos e] at h1
      cases h1
      have e : j' = j := by omega
      rw [hb.2] at h2
      by_cases e2 : i = n + x
      · exact .inr ⟨e, List.mem_append_right _ (by rw [List.mem_singleton]; omega)⟩
      · rw [if_neg e2] at h2
        rcases hs j row i hrow h2 with ⟨h, _⟩ | ⟨_, h⟩
        · omega
        · exact .inr ⟨e, List.mem_append_left _ h⟩
    · rw [if_neg e] at h1
      rcases hs j' r i h1 h2 with h | ⟨h, _⟩
      · exact .inl h
      · omega
  · intro l hl
    refine ⟨b, by rw [ha.2, if_pos rfl], ?_⟩
    rw [hb.2]
    rcases List.mem_append.mp hl with h | h
    · by_cases e2 : (n : Int) + l = n + x
      · rw [if_pos e2]
      · rw [if_neg e2]
        obtain ⟨r0, h1, h2⟩ := hf l h
        rw [hrow] at h1
        cases h1
        exact h2
    · rw [List.mem_singleton] at h
      subst h
      rw [if_pos rfl]

theorem yes_absent {n j : Nat} {cur : List Int} {x : Int} {a row : Array Value} (hf : YesFull n j cur a)
    (hrow : Value.get a j = some (.list row)) (h : Value.get row (n + -1 * x) = some (.bool false)) : -x ∉ cur := by
  intro hm
  obtain ⟨r0, h1, h2⟩ := hf _ hm
  rw [hrow] at h1
  cases h1
  rw [show (n : Int) + -x = n + -1 * x by omega, h] at h2
  cases h2

theorem yes_next {n j : Nat} {ws : List (List Int)} {w : List Int} {a : Array Value} (hs : YesSound n ws j w a)
    (hw : ws[j]? = some w) : YesSound n ws (j + 1) [] a := by
  intro j' row i h1 h2
  rcases hs j' row i h1 h2 with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact .inl ⟨by omega, h'⟩
  · subst h
    exact .inl ⟨by omega, w, hw, h'⟩

theorem get2_some {A J Q : Expr} {env : Env} {a : Array Value} {j i : Int} {v : Value}
    (h : (Expr.op2 .get (.op2 .get A J) Q).eval C env = some v) (hA : A.eval C env = some (.list a))
    (hJ : J.eval C env = some (.int j)) (hQ : Q.eval C env = some (.int i)) :
    ∃ row, Value.get a j = some (.list row) ∧ Value.get row i = some v := by
  obtain ⟨p, q, hp, hq, hg⟩ := op2_some h
  cases val_of hq hQ
  rw [eval_op2 hA hJ, op_get] at hp
  match p, hg with
  | .list row, hg => exact ⟨row, hp, hg⟩
  | .int _, hg => cases hg
  | .bool _, hg => cases hg

theorem fill_row (n : Nat) : Op2.eval .fill (.int (2 * (n : Int) + 1)) (.bool false) =
    some (.list (Array.replicate (2 * n + 1) (.bool false))) := by
  exact_mod_cast op_fill (2 * n + 1) (.bool false)

theorem eq_vals {a b : Expr} {env : Env} {x y : Value} (h : (Expr.op2 .eq a b).eval C env = some (.bool true))
    (ha : a.eval C env = some x) (hb : b.eval C env = some y) : x = y := by
  obtain ⟨z, h1, h2⟩ := eq_true h
  exact (val_of h1 ha).trans (val_of h2 hb).symm

theorem list_one {l : List Int} (h : l.length = 1) : l = [l[0]] := by
  match l, h with
  | [x], _ => rfl

theorem list_two {l : List Int} (h : l.length = 2) : l = [l[0], l[1]] := by
  match l, h with
  | [x, y], _ => rfl

theorem get_int_some {d : List Int} {i v : Value} (h : Op2.eval .get (ints d) i = some v) : ∃ l ∈ d, v = .int l := by
  obtain ⟨m, -, l, hl, rfl⟩ := map_get (f := Value.int) h
  exact ⟨l, List.mem_of_getElem? hl, rfl⟩

variable (hF : C[8]? = some components.Implied.invariant.call) (hP : C[20]? = some components.Component.invariant.call)

set_option maxHeartbeats 1600000 in
include hF hP in
theorem covered_keeps : Keeps C cover.covered cover.covered.call := by
  intro args v ha h
  refine (component_iff hP).mpr ?_
  obtain ⟨D, s, o, b, rej, at_, wv, U, why, e, rfl, hD, ⟨S, rfl⟩, ⟨O, rfl⟩, ⟨b, rfl⟩, hrj, ⟨at_, rfl⟩, hwv, hU, hwhy, ⟨ei, rfl⟩⟩ :=
    promised10 ha
  obtain ⟨n, cs, dsI, hc, hdI, hent, rfl⟩ := (implied_iff hF).mp hD
  obtain ⟨reject, rfl⟩ := (ints_ok _).mp hrj
  obtain ⟨ws, rfl⟩ := (cls_ok _).mp hwv
  obtain ⟨N, gs, us, hg, hus, hentU, rfl⟩ := (implied_iff hF).mp hU
  obtain ⟨ys, rfl⟩ := (whys_ok _).mp hwhy
  have c9 : cover.covered.calls[9]? = some components.has.call := rfl
  have c49 : cover.covered.calls[49]? = some arjun.variable.call := rfl
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  cases val_of hz (y := cnfValue n cs) (by ev [cover.covered, impliedValue])
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  cases val_of hz (y := .int n) (by ev [cover.covered, cnfValue])
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  cases val_of hz (y := .int cs.length) (by ev [cover.covered, cnfValue, len_cls])
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  cases val_of hz (y := .int ws.length) (by ev [cover.covered, len_cls])
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  cases val_of hz (y := cnfValue N gs) (by ev [cover.covered, impliedValue])
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  obtain ⟨hq, q3⟩ := and_true hq
  obtain ⟨q1, q2⟩ := and_true hq
  obtain ⟨S, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some (x := S) (y := 0) q1 (by ev [cover.covered]) (by ev []))
  obtain ⟨O, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some (x := O) (y := 0) q2 (by ev [cover.covered]) (by ev []))
  have hSO := subset_some q3 (S := S) (O := O) (by ev [cover.covered]) (by ev [cover.covered])
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  cases val_of hz (y := .int 0) (by ev [])
  let B : List Value := [impliedValue n cs dsI, .int S, .int O, .bool b, ints reject, .int at_, cls ws, impliedValue N gs us, whysV ys,
    .int ei, cnfValue n cs, .int n, .int cs.length, .int ws.length, cnfValue N gs]
  -- the number of shown variables
  obtain ⟨e1, h1, h⟩ := seq_some h
  let g (v : Nat) : Bool := S.testBit (v + 1)
  obtain ⟨w16, rfl⟩ := loop_inv (n := n) (fun k e => ∃ w16, e = B ++ [.int ((List.range k).countP g : Nat), w16, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0])
    h1 (by ev [cover.covered]) ⟨_, rfl⟩ (by
      rintro k e e' hk ⟨w16, rfl⟩ h
      rcases ite_some h with ⟨hc', h⟩ | ⟨hc', h⟩
      · have hg : g k = true := Value.bool.inj (val_of hc' (has_eval c9 (a := .var 1) (V := S) (i := k + 1) (by ev [B]) (by ev [B])))
        obtain ⟨z, hz, rfl⟩ := set_some h
        cases val_of hz (y := .int (((List.range k).countP g : Nat) + 1)) (by ev [B])
        exact ⟨.int k, by simp [B, List.range_succ, List.countP_append, hg]⟩
      · have hg : g k = false := Value.bool.inj (val_of hc' (has_eval c9 (a := .var 1) (V := S) (i := k + 1) (by ev [B]) (by ev [B])))
        rw [Stmt.exec] at h
        cases h
        exact ⟨.int k, by simp [B, List.range_succ, List.countP_append, hg]⟩)
  let xs : List Nat := ((List.range n).filter g).map (· + 1)
  have hxs : ∀ v, v ∈ xs ↔ In n S v := by
    intro v
    simp only [xs, List.mem_map, List.mem_filter, List.mem_range, In]
    constructor
    · rintro ⟨a, ⟨ha, hg⟩, rfl⟩
      exact ⟨by omega, by omega, hg⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨v - 1, ⟨by omega, by show S.testBit (v - 1 + 1) = true; rw [show v - 1 + 1 = v by omega]; exact h3⟩, by omega⟩
  have hd : xs.Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun hab h => hab (by omega)) (List.Pairwise.filter _ List.nodup_range))
  have hlen : xs.length = (List.range n).countP g := by simp [xs, List.countP_eq_length_filter]
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  cases val_of hz (y := ints []) (by ev [ints])
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  cases val_of hz (y := .int ((2 : Int) ^ xs.length)) (by ev [B, bit_pow, hlen])
  -- the cube
  obtain ⟨e1, h1, h⟩ := seq_some h
  have hA : ∃ (rj : List Int) (w16 w19 w20 : Value),
      e1 = B ++ [.int xs.length, w16, ints (rj.map (- ·)), .int (((ways xs (fun _ => false)).countP fun τ => !(b && cubeB rj τ) : Nat)),
        w19, w20, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0] ∧
      (∀ l ∈ rj, l ≠ 0 ∧ l.natAbs ≤ n ∧ S.testBit l.natAbs = true) ∧
      (b = true → ∀ σ, cnf σ cs = true → clause σ (rj.map (- ·)) = true) := by
    rcases ite_some h1 with ⟨hc', h1⟩ | ⟨hc', h1⟩
    · have hb : b = true := Value.bool.inj (val_of hc' (by ev [B]))
      subst hb
      obtain ⟨e2, h2, h1⟩ := seq_some h1
      obtain ⟨z, hz, rfl⟩ := set_some h2
      cases val_of hz (y := .int 0) (by ev [])
      obtain ⟨e2, h2, h1⟩ := seq_some h1
      obtain ⟨last, w16, w20, rfl, hfac, hpw⟩ := loop_inv (n := reject.length)
        (fun t e => ∃ (last : Nat) (w16 w20 : Value),
          e = B ++ [.int xs.length, w16, ints ((reject.take t).map (- ·)), .int ((2 : Int) ^ xs.length), .int last, w20, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0] ∧
          (∀ l ∈ reject.take t, l ≠ 0 ∧ l.natAbs ≤ n ∧ S.testBit l.natAbs = true ∧ l.natAbs ≤ last) ∧
          ((reject.take t).map Int.natAbs).Pairwise (· < ·))
        h2 (by ev [B, len_ints, hlen]) ⟨0, w16, .int 0, by simp [B, hlen], by simp, by simp⟩ (by
          rintro t e e' hk ⟨last, w16, w20, rfl, hfac, hpw⟩ h
          obtain ⟨e1, h1, h⟩ := seq_some h
          obtain ⟨z, hz, rfl⟩ := set_some h1
          cases val_of hz (variable_eval c49 (a := .op2 .get (.var 4) (.var 20)) (l := reject[t]) (by ev [B, get_ints hk]))
          obtain ⟨e1, h1, h⟩ := seq_some h
          obtain ⟨hq, rfl⟩ := require_some h1
          obtain ⟨hq, q3⟩ := and_true hq
          obtain ⟨q1, q2⟩ := and_true hq
          have l1 : (last : Int) < (reject[t].natAbs : Int) := lt_true q1 (by ev [B]) (by ev [B])
          have l2 : (reject[t].natAbs : Int) ≤ (n : Int) := not_lt_some q2 (by ev [B]) (by ev [B])
          have l3 : S.testBit reject[t].natAbs = true :=
            Value.bool.inj (val_of q3 (has_eval c9 (a := .var 1) (b := .var 16) (V := S) (i := reject[t].natAbs) (by ev [B]) (by ev [B])))
          obtain ⟨e1, h1, h⟩ := seq_some h
          obtain ⟨z, hz, rfl⟩ := set_some h1
          cases val_of hz (y := .int reject[t].natAbs) (by ev [B])
          obtain ⟨z, hz, rfl⟩ := set_some h
          cases val_of hz (y := ints ((reject.take t).map (- ·) ++ [-reject[t]])) (by ev [B, get_ints hk, push_ints])
          refine ⟨reject[t].natAbs, .int reject[t].natAbs, .int t, by rw [List.take_succ_eq_append_getElem hk, List.map_append]; simp [B], fun l hl => ?_, ?_⟩
          · rw [List.take_succ_eq_append_getElem hk, List.mem_append, List.mem_singleton] at hl
            rcases hl with hl | rfl
            · obtain ⟨a1, a2, a3, a4⟩ := hfac l hl
              exact ⟨a1, a2, a3, by omega⟩
            · exact ⟨by omega, by omega, l3, Nat.le_refl _⟩
          · rw [List.take_succ_eq_append_getElem hk, List.map_append, List.pairwise_append]
            refine ⟨hpw, by simp, fun a ha b hb => ?_⟩
            obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
            have := (hfac l hl).2.2.2
            simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
            omega)
      rw [List.take_length] at hfac hpw
      obtain ⟨e2, h2, h1⟩ := seq_some h1
      obtain ⟨hq, rfl⟩ := require_some h2
      obtain ⟨z, hz1, hz2⟩ := eq_true hq
      cases val_of hz2 (y := ints (reject.map (- ·))) (by ev [B, List.take_length])
      obtain ⟨p, q, hp, -, hg'⟩ := op2_some hz1
      cases val_of hp (y := cls dsI) (by ev [B, impliedValue])
      obtain ⟨m, -, d, hdm, ed⟩ := map_get (f := ints) hg'
      have ed := ints_inj ed
      subst ed
      obtain ⟨z, hz, rfl⟩ := set_some h1
      obtain ⟨xa, ya, hxa, hya, hadd⟩ := op2_some hz
      cases val_of hxa (y := .int ((2 : Int) ^ xs.length)) (by ev [B])
      obtain ⟨xm, ym, hxm, hym, hmul⟩ := op2_some hya
      cases val_of hxm (y := .int (-1)) (by ev [])
      obtain ⟨xb, hxb, hb'⟩ := op1_some hym
      cases val_of hxb (y := .int ((xs.length : Int) + -1 * reject.length)) (by ev [B, len_ints])
      obtain ⟨k, ek, rfl⟩ := bit_some hb'
      have ek := Value.int.inj ek
      rw [op_mul] at hmul
      cases hmul
      rw [op_add] at hadd
      cases hadd
      have hm : ∀ l ∈ reject, l ≠ 0 ∧ l.natAbs ∈ xs := fun l hl =>
        ⟨(hfac l hl).1, (hxs _).mpr ⟨by have := (hfac l hl).1; omega, (hfac l hl).2.1, (hfac l hl).2.2.1⟩⟩
      have hcnt : (2 : Int) ^ xs.length + -1 * ((2 ^ k : Nat) : Int) =
          (((ways xs (fun _ => false)).countP fun τ => !(true && cubeB reject τ) : Nat) : Int) := by
        rw [count_out hd _ hpw hm (by omega) true]
        have e1 : ((2 ^ xs.length : Nat) : Int) = (2 : Int) ^ xs.length := by simp
        have e2 : k = xs.length - reject.length := by omega
        have e3 : 2 ^ (xs.length - reject.length) ≤ 2 ^ xs.length := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
        simp only [ite_true]
        rw [e2]
        omega
      refine ⟨reject, w16, .int last, w20, ?_, fun l hl => ⟨(hfac l hl).1, (hfac l hl).2.1, (hfac l hl).2.2.1⟩, fun _ σ hσ => ?_⟩
      · rw [hcnt]; simp [B, List.take_length]
      · exact List.all_eq_true.mp (hent σ hσ) _ (List.mem_of_getElem? hdm)
    · have hb : b = false := Value.bool.inj (val_of hc' (by ev [B]))
      subst hb
      rw [Stmt.exec] at h1
      cases h1
      exact ⟨[], w16, .int 0, .int 0, by simp [B, ways_length, hlen], by simp, by simp⟩
  obtain ⟨rj, w16, w19, w20, rfl, hrj, himp⟩ := hA
  -- the literals that are true in each witness
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  cases val_of hz (y := .list (Array.replicate ws.length (.list (Array.replicate (2 * n + 1) (.bool false)))))
    (by ev [B, len_cls, fill_row, op_fill])
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨a, w20, w22, w23, rfl, hyes, hchk⟩ := loop_inv (n := ws.length)
    (fun j e => ∃ (a : Array Value) (w20 w22 w23 : Value),
      e = B ++ [.int xs.length, w16, ints (rj.map (- ·)), .int (((ways xs (fun _ => false)).countP fun τ => !(b && cubeB rj τ) : Nat)),
        w19, w20, .list a, w22, w23, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0] ∧ YesSound n ws j [] a ∧
      ∀ j' < j, ∀ w, ws[j']? = some w → ∀ l ∈ w, S.testBit l.natAbs = false ∧ (l ≠ 0 → -l ∉ w))
    h1 (by ev [B, len_cls]) ⟨Array.replicate ws.length (.list (Array.replicate (2 * n + 1) (.bool false))), w20, .int 0, .int 0, by simp [B],
      yes_init _ _ _, fun j' hj' => nomatch hj'⟩ (by
      rintro j e e' hk ⟨a, w20, w22, w23, rfl, hs, hchk⟩ h
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨z, hz, rfl⟩ := set_some h1
      cases val_of hz (y := ints ws[j]) (by ev [B, get_cls hk])
      obtain ⟨a, w20, rfl, hs, hf, hc1⟩ := loop_inv (n := ws[j].length)
        (fun t e => ∃ (a : Array Value) (w20 : Value),
          e = B ++ [.int xs.length, w16, ints (rj.map (- ·)),
            .int (((ways xs (fun _ => false)).countP fun τ => !(b && cubeB rj τ) : Nat)), w19, w20, .list a, .int j, ints ws[j], .int 0, .int 0, .int 0, .int 0, .int 0, .int 0] ∧
          YesSound n ws j (ws[j].take t) a ∧ YesFull n j (ws[j].take t) a ∧
          ∀ l ∈ ws[j].take t, S.testBit l.natAbs = false ∧ (l ≠ 0 → -l ∉ ws[j].take t))
        h (by ev [B, len_ints]) ⟨a, w20, by simp [B], by simpa using hs, fun l hl => by simp at hl, fun l hl => by simp at hl⟩ (by
          rintro t e e' hk' ⟨a, w20, rfl, hs, hf, hc1⟩ h
          obtain ⟨e1, h1, h⟩ := seq_some h
          obtain ⟨hq, rfl⟩ := require_some h1
          obtain ⟨q1, q2⟩ := and_true hq
          have q1 := not_true q1
          have q2 := not_true q2
          have l1 : S.testBit ws[j][t].natAbs = false :=
            Value.bool.inj (val_of q1 (has_eval c9 (a := .var 1) (V := S) (i := ws[j][t].natAbs) (by ev [B])
              (variable_eval c49 (by ev [B, get_ints hk']))))
          obtain ⟨row, hrow, hfalse⟩ := get2_some q2 (a := a) (j := j) (i := n + -1 * ws[j][t]) (by ev [B]) (by ev [B])
            (by ev [B, get_ints hk'])
          obtain ⟨v, i1, i2, row', b', a', hv, hi1, hi2, hrow', hpb, hpa, rfl⟩ := put2_some h (a := a) (by simp [B])
          cases val_of hv (y := .bool true) (by ev [])
          cases val_of hi1 (y := .int j) (by ev [B])
          cases val_of hi2 (y := .int (n + ws[j][t])) (by ev [B, get_ints hk'])
          cases hrow.symm.trans hrow'
          obtain ⟨s1, s2⟩ := yes_step hs hf hrow hpb hpa
          have na := yes_absent hf hrow hfalse
          rw [List.take_succ_eq_append_getElem hk']
          refine ⟨a', .int t, by simp [B], s1, s2, fun l hl => ?_⟩
          rcases List.mem_append.mp hl with hl | hl
          · refine ⟨(hc1 l hl).1, fun h0 hm => ?_⟩
            rcases List.mem_append.mp hm with hm | hm
            · exact (hc1 l hl).2 h0 hm
            · rw [List.mem_singleton] at hm
              have : -ws[j][t] = l := by omega
              exact na (this ▸ hl)
          · rw [List.mem_singleton] at hl
            subst hl
            refine ⟨l1, fun h0 hm => ?_⟩
            rcases List.mem_append.mp hm with hm | hm
            · exact na hm
            · rw [List.mem_singleton] at hm
              omega)
      rw [List.take_length] at hs hf hc1
      refine ⟨a, w20, .int j, ints ws[j], by simp [B], yes_next hs (List.getElem?_eq_getElem hk), fun j' hj' w hw => ?_⟩
      by_cases e : j' < j
      · exact hchk j' e w hw
      · have e : j' = j := by omega
        subst e
        rw [List.getElem?_eq_getElem hk] at hw
        cases hw
        exact hc1)
  have hw : ∀ w ∈ ws, ∀ l ∈ w, S.testBit l.natAbs = false ∧ (l ≠ 0 → -l ∉ w) := by
    intro w hm
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
    exact hchk j hj _ (List.getElem?_eq_getElem hj)
  have hyes' : ∀ (j' : Nat) (row : Array Value) (i : Int), Value.get a j' = some (.list row) → Value.get row i = some (.bool true) →
      ∃ w', ws[j']? = some w' ∧ i - n ∈ w' := by
    intro j' row i h1 h2
    rcases hyes j' row i h1 h2 with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · simp at h
  -- the refuted question
  let cnt : Nat := (ways xs (fun _ => false)).countP fun τ => !(b && cubeB rj τ)
  let E (w22 w24 w25 w26 w27 w28 w29 : Value) : List Value :=
    B ++ [.int xs.length, w16, ints (rj.map (- ·)), .int cnt, w19, w20, .list a, w22, w23, w24, w25, w26, w27, w28, w29]
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  obtain ⟨hq, q3⟩ := and_true hq
  obtain ⟨q1, q2⟩ := and_true hq
  have hN : (N : Int) = n + ws.length * cs.length :=
    Value.int.inj (eq_vals q1 (x := .int N) (y := .int (n + ws.length * cs.length)) (by ev [B, cnfValue]) (by ev [B, len_cls]))
  have hys : (ys.length : Int) = gs.length :=
    Value.int.inj (eq_vals q2 (x := .int ys.length) (y := .int gs.length) (by ev [B, len_whys]) (by ev [B, cnfValue, len_cls]))
  have hu : ∀ ρ, cnf ρ gs = false := by
    obtain ⟨z, hz1, hz2⟩ := eq_true q3
    cases val_of hz2 (y := .int 0) (by ev [])
    obtain ⟨x, hx, hl⟩ := op1_some hz1
    obtain ⟨p, q, hp, -, hg'⟩ := op2_some hx
    cases val_of hp (y := cls us) (by ev [B, impliedValue])
    obtain ⟨m, -, d, hdm, rfl⟩ := map_get (f := ints) hg'
    rw [len_ints] at hl
    have hd0 : d = [] := List.eq_nil_of_length_eq_zero (by have := Value.int.inj (Option.some.inj hl); omega)
    subst hd0
    intro ρ
    cases hρ : cnf ρ gs with
    | false => rfl
    | true =>
      have := List.all_eq_true.mp (hentU ρ hρ) _ (List.mem_of_getElem? hdm)
      simp [clause] at this
  obtain ⟨w22, w24, w25, w26, w27, w28, w29, rfl, hjust⟩ := loop_inv (n := gs.length)
    (fun k e => ∃ w22 w24 w25 w26 w27 w28 w29, e = E w22 w24 w25 w26 w27 w28 w29 ∧
      ∀ g ∈ gs.take k, Just cs n S ws (rj.map (- ·)) b g)
    h (by ev [B, cnfValue, len_cls])
    ⟨w22, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, by simp [E, B, cnt], fun g hg => by simp at hg⟩ (by
      rintro k e e' hk ⟨w22, w24, w25, w26, w27, w28, w29, rfl, hjust⟩ h
      have hk2 : k < ys.length := by omega
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨z, hz, rfl⟩ := set_some h1
      cases val_of hz (y := ints gs[k]) (by ev [E, B, cnfValue, get_cls hk])
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨z, hz, rfl⟩ := set_some h1
      cases val_of hz (y := whyV ys[k]) (by ev [E, B, get_whys hk2])
      have key : ∃ w22 w27 w28 w29, e' = E w22 (.int k) (ints gs[k]) (whyV ys[k]) w27 w28 w29 ∧
          Just cs n S ws (rj.map (- ·)) b gs[k] := by
        rcases ite_some h with ⟨hc', h⟩ | ⟨hc', h⟩
        · obtain ⟨hq, rfl⟩ := require_some h
          obtain ⟨q1, q2⟩ := and_true hq
          have hb : b = true := Value.bool.inj (val_of q1 (y := .bool b) (by ev [E, B]))
          have hg := ints_inj (eq_vals q2 (x := ints gs[k]) (y := ints (rj.map (- ·))) (by ev [E, B]) (by ev [E, B]))
          exact ⟨w22, w27, w28, w29, by simp [E, B], .inl ⟨hb, hg⟩⟩
        · obtain ⟨e1, h1, h⟩ := seq_some h
          obtain ⟨z, hz, rfl⟩ := set_some h1
          cases val_of hz (y := .int ys[k].2.1) (by ev [E, B, why1])
          obtain ⟨e1, h1, h⟩ := seq_some h
          obtain ⟨hq, rfl⟩ := require_some h1
          obtain ⟨q1, q2⟩ := and_true hq
          obtain ⟨j, ej⟩ := Int.eq_ofNat_of_zero_le (not_lt_some (x := ys[k].2.1) (y := 0) q1 (by ev [E, B]) (by ev []))
          have hj' : ys[k].2.1 < (ws.length : Int) := lt_true q2 (by ev [E, B]) (by ev [E, B])
          have hj : j < ws.length := by omega
          rw [ej] at h
          obtain ⟨e1, h1, h⟩ := seq_some h
          obtain ⟨z, hz, rfl⟩ := set_some h1
          cases val_of hz (y := .int ((n : Int) + 1 + j * cs.length)) (by ev [E, B])
          have haux : ∀ c : Nat, ((aux n cs.length j c : Nat) : Int) = (n : Int) + 1 + j * cs.length + c := by
            intro c
            simp only [aux]
            push_cast
            rfl
          rcases ite_some h with ⟨hc', h⟩ | ⟨hc', h⟩
          · obtain ⟨e1, h1, h⟩ := seq_some h
            obtain ⟨hq, rfl⟩ := require_some h1
            have hlen' : (gs[k].length : Int) = cs.length :=
              Value.int.inj (eq_vals hq (x := .int gs[k].length) (y := .int cs.length) (by ev [E, B, len_ints]) (by ev [E, B]))
            obtain ⟨w28, rfl, hall⟩ := loop_inv (n := cs.length)
              (fun c e => ∃ w28, e = E (.int j) (.int k) (ints gs[k]) (whyV ys[k]) (.int ((n : Int) + 1 + j * cs.length)) w28 w29 ∧
                ∀ c' < c, ∀ (hc : c' < gs[k].length), gs[k][c'] = (n : Int) + 1 + j * cs.length + c')
              h (by ev [E, B]) ⟨w28, by simp [E, B], fun c' hc' => nomatch hc'⟩ (by
                rintro c e e' hc ⟨w28, rfl, hall⟩ h
                obtain ⟨hq, rfl⟩ := require_some h
                have hc2 : c < gs[k].length := by omega
                have := Value.int.inj (eq_vals hq (x := .int gs[k][c]) (y := .int ((n : Int) + 1 + j * cs.length + c))
                  (by ev [E, B, get_ints hc2]) (by ev [E, B]))
                refine ⟨.int c, by simp [E, B], fun c' hc' hc'' => ?_⟩
                by_cases e : c' < c
                · exact hall c' e hc''
                · have e : c' = c := by omega
                  subst e
                  exact this)
            refine ⟨.int j, _, w28, w29, rfl, .inr (.inl ⟨j, hj, ?_⟩)⟩
            refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
            rw [hall i (by omega) h1]
            simp [haux]
          · obtain ⟨e1, h1, h⟩ := seq_some h
            obtain ⟨z, hz, rfl⟩ := set_some h1
            cases val_of hz (y := .int ys[k].2.2.1) (by ev [E, B, why2])
            obtain ⟨e1, h1, h⟩ := seq_some h
            obtain ⟨z, hz, rfl⟩ := set_some h1
            obtain ⟨p, q, hp, hq, hg'⟩ := op2_some hz
            cases val_of hq (y := .int ys[k].2.2.2) (by ev [E, B, why3])
            obtain ⟨p1, q1, hp1, hq1, hg1⟩ := op2_some hp
            cases val_of hp1 (y := cls cs) (by ev [E, B, cnfValue])
            cases val_of hq1 (y := .int ys[k].2.2.1) (by ev [E, B])
            obtain ⟨c, ec, d, hdc, rfl⟩ := map_get (f := ints) hg1
            have ec := Value.int.inj ec
            obtain ⟨l, hl, rfl⟩ := get_int_some hg'
            rw [ec] at h
            rcases ite_some h with ⟨hc', h⟩ | ⟨hc', h⟩
            · obtain ⟨hq, rfl⟩ := require_some h
              obtain ⟨hq, q3⟩ := and_true hq
              obtain ⟨q1, q2⟩ := and_true hq
              have hl1 : gs[k].length = 1 := by
                have := Value.int.inj (eq_vals q1 (x := .int gs[k].length) (y := .int 1) (by ev [E, B, len_ints]) (by ev []))
                omega
              have g0 : Op2.eval .get (ints gs[k]) (.int 0) = some (.int gs[k][0]) := get_ints (k := 0) (by omega)
              have e0 := Value.int.inj (eq_vals q2 (x := .int gs[k][0]) (y := .int (0 + -1 * ((n : Int) + 1 + j * cs.length + c)))
                (by ev [E, B, g0]) (by ev [E, B]))
              obtain ⟨row, hrow, htrue⟩ := get2_some q3 (a := a) (j := j) (i := n + l) (by ev [E, B]) (by ev [E, B]) (by ev [E, B])
              obtain ⟨w', hw', hmem⟩ := hyes' j row _ hrow htrue
              rw [show (n : Int) + l - n = l by omega] at hmem
              refine ⟨.int j, _, .int c, .int l, rfl, .inr (.inr (.inl ⟨j, c, d, l, w', hw', hdc, hl, hmem, ?_⟩))⟩
              have h0 : gs[k][0] = -((aux n cs.length j c : Nat) : Int) := by rw [e0, haux]; omega
              exact (list_one hl1).trans (by rw [h0])
            · obtain ⟨hq, rfl⟩ := require_some h
              obtain ⟨hq, q5⟩ := and_true hq
              obtain ⟨hq, q4⟩ := and_true hq
              obtain ⟨hq, q3⟩ := and_true hq
              obtain ⟨q1, q2⟩ := and_true hq
              have hl2 : gs[k].length = 2 := by
                have := Value.int.inj (eq_vals q2 (x := .int gs[k].length) (y := .int 2) (by ev [E, B, len_ints]) (by ev []))
                omega
              have g0 : Op2.eval .get (ints gs[k]) (.int 0) = some (.int gs[k][0]) := get_ints (k := 0) (by omega)
              have g1 : Op2.eval .get (ints gs[k]) (.int 1) = some (.int gs[k][1]) := get_ints (k := 1) (by omega)
              have e0 := Value.int.inj (eq_vals q3 (x := .int gs[k][0]) (y := .int (0 + -1 * ((n : Int) + 1 + j * cs.length + c)))
                (by ev [E, B, g0]) (by ev [E, B]))
              have e1 := Value.int.inj (eq_vals q4 (x := .int gs[k][1]) (y := .int (0 + -1 * l)) (by ev [E, B, g1]) (by ev [E, B]))
              have hbit : S.testBit l.natAbs = true :=
                Value.bool.inj (val_of q5 (has_eval c9 (a := .var 1) (V := S) (i := l.natAbs) (by ev [E, B])
                  (variable_eval c49 (by ev [E, B]))))
              refine ⟨.int j, _, .int c, .int l, rfl, .inr (.inr (.inr ⟨j, c, d, l, hj, hdc, hl, hbit, ?_⟩))⟩
              have h0 : gs[k][0] = -((aux n cs.length j c : Nat) : Int) := by rw [e0, haux]; omega
              have h1 : gs[k][1] = -l := by rw [e1]; omega
              exact (list_two hl2).trans (by rw [h0, h1])
      obtain ⟨w22, w27, w28, w29, rfl, hj⟩ := key
      refine ⟨w22, .int k, ints gs[k], whyV ys[k], w27, w28, w29, rfl, fun g hg => ?_⟩
      rw [List.take_succ_eq_append_getElem hk, List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl
      · exact hjust g hg
      · exact hj)
  rw [List.take_length] at hjust
  have hV : ∀ v, 1 ≤ v → v ≤ n → (full n).testBit v = true := fun v h1 h2 => by rw [full_bit]; simp [h1, h2]
  have hok := covered_ok (O := O) (V := full n) (K := 2 ^ cs.length - 1) hc hSO hV hjust hu hw hrj himp hxs hd
  refine ⟨n, cs, S, O, full n, [], 2 ^ cs.length - 1, _, hc, fun l hl => by simp at hl, hSO, hok, ?_⟩
  refine Option.some.inj (hr.symm.trans ?_)
  have eb : Op1.eval .bit (.int ((n : Int) + 1)) = some (.int ((2 : Int) ^ (n + 1))) := by
    have := op_bit (n + 1)
    simpa using this
  have e1 : (2 : Int) ^ (n + 1) + -2 = ((full n : Nat) : Int) := by
    have : ((2 ^ (n + 1) : Nat) : Int) = (2 : Int) ^ (n + 1) := by simp
    have := Nat.one_lt_two_pow (show n + 1 ≠ 0 by omega)
    unfold full; omega
  have e2 : (2 : Int) ^ cs.length + -1 = ((2 ^ cs.length - 1 : Nat) : Int) := by
    have := Nat.two_pow_pos cs.length
    have : ((2 ^ cs.length : Nat) : Int) = (2 : Int) ^ cs.length := by simp
    omega
  have en : ints [] = .list #[] := rfl
  ev [cover.covered, E, B, cnt, cnfValue, componentValue, len_cls, eb, bit_pow, e1, e2, en]

theorem admitted : cover.lib.Admitted := by
  intro i f run hf hr hc
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 27 | 28 | 29 | 30
  | 31 | 35 | 36 | 37 | 38 | 39 | 44 | 47 | 48 | 49 | 55 | 57 | 60 | 61 | 62 => cases hf; cases hc
  | 25 => cases hf; cases hr; exact start_ok rfl
  | 26 => cases hf; cases hr; exact learn_ok rfl
  | 32 => cases hf; cases hr; exact index_ok rfl rfl
  | 33 => cases hf; cases hr; exact empty_ok rfl rfl
  | 34 => cases hf; cases hr; exact product_ok rfl
  | 40 => cases hf; cases hr; exact imply_ok rfl rfl rfl
  | 41 => cases hf; cases hr; exact split_ok rfl rfl rfl
  | 42 => cases hf; cases hr; exact unsat_ok rfl rfl
  | 43 => cases hf; cases hr; exact same_ok rfl
  | 45 => cases hf; cases hr; exact whole_ok rfl rfl rfl
  | 46 => cases hf; cases hr; exact formula_ok
  | 50 => cases hf; cases hr; exact pick_ok
  | 51 => cases hf; cases hr; exact follows_ok rfl rfl
  | 52 => cases hf; cases hr; exact define_ok rfl
  | 53 => cases hf; cases hr; exact big_ok rfl
  | 54 => cases hf; cases hr; exact reduce_ok rfl rfl
  | 56 => cases hf; cases hr; exact twice_ok
  | 58 => cases hf; cases hr; exact determined_ok rfl rfl
  | 59 => cases hf; cases hr; exact reproject_ok rfl rfl
  | 63 => cases hf; cases hr; exact flips_ok rfl rfl
  | 64 => cases hf; cases hr; exact left_ok rfl
  | 65 => cases hf; cases hr; exact chain_ok rfl
  | 66 => cases hf; cases hr; exact back_ok rfl rfl
  | 67 => cases hf; cases hr; exact hideBlocked_keeps rfl rfl
  | 68 => cases hf; cases hr; exact covered_keeps rfl rfl
  | _ + 69 => cases hf

end Cert.Cover
