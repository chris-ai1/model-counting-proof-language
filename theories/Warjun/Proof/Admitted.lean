import Warjun.Proof.Meaning
import ProofKit.Import
/-
The proof of `warjun.lib`: every function keeps the invariants.

`weights` comes first and keeps the numbers of its 75 functions, 47 of which are those of `components`. `arjun` has these 47 at
their old places, and its own 20 behind `weights`. `ProofKit/Import.lean` carries both proofs over. The functions of `warjun.lib`
itself come after these 95.
-/
namespace Cert.Warjun
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Weights

set_option linter.unusedSimpArgs false

variable {C : Calls}

theorem get5 (a : Array Value) : Value.get a 5 = a[5]? := rfl
theorem get6 (a : Array Value) : Value.get a 6 = a[6]? := rfl

/-! The functions. `hK`, `hP`, `hN`: the numbers of the invariants in `C`. -/

variable (hK : C[20]? = some components.Component.invariant.call) (hP : C[60]? = some weights.WComponent.invariant.call)
  (hN : C[56]? = some weights.Weighted.invariant.call)

include hK hP in
theorem wany_ok : Keeps C warjun.wany warjun.wany.call := by
  intro args v ha h
  refine (wcomponent_iff hP).mpr ?_
  obtain ⟨x, y, z, rfl, hx, hy, hz⟩ := promised3 ha
  obtain ⟨n, cs, S', O, V, outer, K, k, hc, ho, hSO, hok, rfl⟩ := (component_iff hK).mp hx
  obtain ⟨S, rfl⟩ := hy
  obtain ⟨wl, rfl⟩ := (ws_ok _).mp hz
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h2⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  obtain ⟨q1, q2⟩ := and_true hq
  obtain ⟨S, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some q1)
  rw [eval_call (run := weights.okWeights.call) rfl (vs := [.int n, wsValue wl]) rfl, okWeights_run] at q2
  have hw := okB_iff.mp (Value.bool.inj (Option.some.inj q2))
  obtain ⟨hq, rfl⟩ := require_some h2
  have hk : k = 0 ∨ V &&& S = 0 := by
    rcases or_true hq with e | e
    · left
      obtain ⟨z, e1, e2⟩ := eq_true e
      cases e2
      exact Int.ofNat.inj (Value.int.inj (Option.some.inj e1))
    · right
      obtain ⟨z, e1, e2⟩ := eq_true e
      cases e2
      rw [eval_op2 (x := .int V) (y := .int S) rfl rfl, op_meet] at e1
      exact Int.ofNat.inj (Value.int.inj (Option.some.inj e1))
  obtain ⟨W, hW, e⟩ := ways_any hok S hk (wfun wl)
  refine ⟨n, cs, S, V, wl, outer, K, if k = 0 then fzero else fone, W, hc, hw, ho, by split <;> decide, hW, ?_, ?_⟩
  · rw [e]; split
    · exact fzero_num
    · exact fone_num
  · refine Option.some.inj (hr.symm.trans ?_)
    by_cases hk0 : k = 0
    · subst hk0
      simp [warjun.wany, Expr.eval, componentValue, op_get, get0, get3, get4, get5, get6, op_push, op_eq,
        show warjun.wany.calls[50]? = some weights.choose.call from rfl, choose_run, wcomponentValue, fzero, Frac.value]
    · have : ((k : Int) = 0) = False := by simp; omega
      simp [warjun.wany, Expr.eval, componentValue, op_get, get0, get3, get4, get5, get6, op_push, op_eq, this, hk0,
        show warjun.wany.calls[50]? = some weights.choose.call from rfl, choose_run, wcomponentValue, fone, Frac.value]

/-! `wreproject` -/

variable (hD : C[23]? = some components.Determined.invariant.call)

include hD hN in
theorem wreproject_ok : Keeps C warjun.wreproject warjun.wreproject.call := by
  intro args v ha h
  refine (weighted_iff hN).mpr ?_
  obtain ⟨x, y, z, rfl, hx, hy, hz⟩ := promised3 ha
  obtain ⟨n, cs, S, O, hc, hSO, hd, rfl⟩ := (determined_iff hD).mp hx
  obtain ⟨n1, cs1, vs, wl, q, hc1, hv, hw, hqd, ex, rfl⟩ := (weighted_iff hN).mp hy
  obtain ⟨ws, rfl⟩ := (ints_ok _).mp hz
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨e3, h3, h⟩ := seq_some h
  obtain ⟨e4, h4, h5⟩ := seq_some h
  obtain ⟨q1, rfl⟩ := require_some h1
  obtain ⟨e, rfl⟩ := same_cnf (n := n1) (cs := cs1) (m := n) (ds := cs) q1 rfl rfl
  cases e
  obtain ⟨x, hx, rfl⟩ := set_some h2
  obtain ⟨hv', rfl⟩ := setOf_some ((eval_call (run := components.setOf.call) rfl (vs := [.int n, ints vs]) rfl).symm.trans hx)
  obtain ⟨x, hx, rfl⟩ := set_some h3
  obtain ⟨hws, rfl⟩ := setOf_some ((eval_call (run := components.setOf.call) rfl (vs := [.int n, ints ws]) rfl).symm.trans hx)
  obtain ⟨hq, rfl⟩ := require_some h4
  obtain ⟨hp, rfl⟩ := require_some h5
  rw [eval_call (run := warjun.plain.call) rfl (vs := [wsValue wl, .int S, .int O]) rfl, plain_run hw] at hp
  have hp : plainB wl S O = true := Value.bool.inj (Option.some.inj hp)
  have hone : ∀ v, 1 ≤ v → v ≤ n → O.testBit v = true → S.testBit v = false → ∀ b, wfun wl v b = 1 := by
    intro v h1 hn hO hS b
    have := List.all_eq_true.mp hp (v - 1) (List.mem_range.mpr (by rw [hw.1]; omega))
    rw [show v - 1 + 1 = v by omega, hO, hS] at this
    simp only [Bool.not_true, Bool.or_self, Bool.false_or, Bool.and_eq_true] at this
    have d := fw_den hw v b
    have := (feq_iff (a := fw wl v b) (b := fone) (by omega) (by decide)).mp (by cases b <;> simp [this.1, this.2])
    rw [fone_num] at this
    exact this
  have key := total_det hc hSO hd hone
  refine ⟨n, cs, ws, wl, q, hc, hws, hw, hqd, ?_, (Option.some.inj hr).symm⟩
  rw [(countF_num hw cs _).2] at ex ⊢
  rcases or_true hq with hq | hq
  · obtain ⟨q1, q2⟩ := and_true hq
    have e1 := Int.ofNat.inj (same_int (a := setN vs) (b := S) q1 rfl rfl)
    have e2 := Int.ofNat.inj (same_int (a := setN ws) (b := O) q2 rfl rfl)
    rw [e1] at ex; rw [e2]
    exact ex.trans key.symm
  · obtain ⟨q1, q2⟩ := and_true hq
    have e1 := Int.ofNat.inj (same_int (a := setN vs) (b := O) q1 rfl rfl)
    have e2 := Int.ofNat.inj (same_int (a := setN ws) (b := S) q2 rfl rfl)
    rw [e1] at ex; rw [e2]
    exact ex.trans key

/-! `wunit` -/

theorem promised6 {C : Calls} {t1 t2 t3 t4 t5 t6 : Ty} {args : List Value} (h : Promised C [t1, t2, t3, t4, t5, t6] args) :
    ∃ a b c d e f, args = [a, b, c, d, e, f] ∧ t1.Ok C a ∧ t2.Ok C b ∧ t3.Ok C c ∧ t4.Ok C d ∧ t5.Ok C e ∧ t6.Ok C f := by
  match args, h with
  | [a, b, c, d, e, f], h => exact ⟨a, b, c, d, e, f, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

variable (hF : C[8]? = some components.Implied.invariant.call)

include hF hN in
theorem wunit_ok : Keeps C warjun.wunit warjun.wunit.call := by
  intro args r ha h
  refine (weighted_iff hN).mpr ?_
  obtain ⟨a0, a1, a2, a3, a4, a5, rfl, hx, ⟨i, rfl⟩, hy, ⟨v, rfl⟩, ⟨side, rfl⟩, hp⟩ := promised6 ha
  obtain ⟨n, cs, ds, hc, hds, hf, rfl⟩ := (implied_iff hF).mp hx
  obtain ⟨n1, cs1, vs, wl, x, hc1, hv, hw, hd, ex, rfl⟩ := (weighted_iff hN).mp hy
  obtain ⟨NP, rfl⟩ := (pair_ok _).mp hp
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨e3, h3, h⟩ := seq_some h
  obtain ⟨e4, h4, h⟩ := seq_some h
  obtain ⟨e5, h5, h6⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  obtain ⟨hq, q4⟩ := and_true hq
  obtain ⟨hq, q3⟩ := and_true hq
  obtain ⟨q1, q2⟩ := and_true hq
  obtain ⟨e, rfl⟩ := same_cnf (n := n) (cs := cs) (m := n1) (ds := cs1) q1 rfl rfl
  cases e
  ev_at q2 []
  have q3 : v ≤ n := not_lt_some (x := n) (y := v) q3 rfl rfl
  rw [eval_call (run := weights.okPair.call) rfl (vs := [pairValue NP]) rfl, okPair_run] at q4
  have q4 : NP.length = 2 ∧ ∀ q ∈ NP, 0 < q.den := by simpa [okPairB] using q4
  obtain ⟨p0, p1, rfl⟩ : ∃ p0 p1, NP = [p0, p1] := by
    match NP, q4.1 with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  obtain ⟨m, rfl⟩ : ∃ m : Nat, v = (m : Int) + 1 := ⟨(v - 1).toNat, by omega⟩
  obtain ⟨hq, rfl⟩ := require_some h2
  -- the literal, and which of the two weights is its own
  have c9 : warjun.wunit.calls[9]? = some components.has.call := rfl
  have c16 : warjun.wunit.calls[16]? = some components.setOf.call := rfl
  have c48 : warjun.wunit.calls[48]? = some weights.numMul.call := rfl
  have c49 : warjun.wunit.calls[49]? = some weights.numEqual.call := rfl
  have one : Value.list #[.int 1, .int 0, .int 1] = fone.value := rfl
  have loc : warjun.wunit.locals = 1 := rfl
  have abs0 : ((m : Int) + 1).natAbs = m + 1 := by omega
  -- the variable is shown
  obtain ⟨hq3, rfl⟩ := require_some h3
  have run := has_run (setN vs) (m + 1)
  push_cast at run
  simp [Expr.eval, op_get, op_push, get0, get1, get_size, wproblemValue, c9, c16, setOf_run hv, run] at hq3
  have hS : (setN vs).testBit (m + 1) = true := hq3
  cases h4
  obtain ⟨hi, i0, i1, e0, e1⟩ := fw_get hw (m := m) (by omega)
  have g0 : Op2.eval .get (pairValue wl[m]) (.int 0) = some wl[m][0].value := get_pair (l := wl[m]) (k := 0) i0
  have g1 : Op2.eval .get (pairValue wl[m]) (.int 1) = some wl[m][1].value := get_pair (l := wl[m]) (k := 1) i1
  have n0 : Op2.eval .get (pairValue [p0, p1]) (.int 0) = some p0.value := rfl
  have n1 : Op2.eval .get (pairValue [p0, p1]) (.int 1) = some p1.value := rfl
  have a2 : (m : Int) + 1 + -1 = m := by omega
  have dm := hw.2 _ (List.getElem_mem hi)
  have d0 := dm.2 _ (List.getElem_mem i0)
  have d1 := dm.2 _ (List.getElem_mem i1)
  have hp0 := q4.2 p0 (by simp)
  have hp1 := q4.2 p1 (by simp)
  obtain ⟨hq5, rfl⟩ := require_some h5
  have hput : Value.put (pairValue [p0, p1]) [.int m] (wsValue wl) = some (wsValue (wl.set m [p0, p1])) := put_map pairValue wl hi rfl
  simp [Stmt.exec, Expr.eval, op_push, op_add, op_mul, op_get, get0, get2, wproblemValue, a2, update, hput, loc, List.replicate] at h6
  subst h6
  have hw' : OkW n (wl.set m [p0, p1]) := ⟨by rw [List.length_set]; exact hw.1, fun l hl => by
    rcases List.mem_or_eq_of_mem_set hl with hl | rfl
    · exact hw.2 l hl
    · exact q4⟩
  have ho : ∀ u b, 1 ≤ u → u ≠ m + 1 → wfun (wl.set m [p0, p1]) u b = wfun wl u b := by
    intro u b h1 hne
    have : (wl.set m [p0, p1]).getD (u - 1) [] = wl.getD (u - 1) [] := by
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_set_ne (by omega)]
    unfold wfun fw
    rw [this]
  have new0 : fw (wl.set m [p0, p1]) (m + 1) true = p0 := by simp [fw, List.getD_eq_getElem?_getD, hi]
  have new1 : fw (wl.set m [p0, p1]) (m + 1) false = p1 := by simp [fw, List.getD_eq_getElem?_getD, hi]
  -- the literal is true in all models
  have lits {l : Int} (hmem : [l] ∈ ds) : ∀ τ, cnf τ cs1 = true → lit τ l = true := fun τ hτ => by
    have := List.all_eq_true.mp (hf τ hτ) _ hmem
    simpa [clause] using this
  have unit {z : Value} {l : Int} (z1 : Op2.eval .get (cls ds) (.int i) = some z) (z2 : ints [l] = z) : [l] ∈ ds := by
    obtain ⟨d, hd, e⟩ := get_cls_some z1
    rw [ints_inj (z2.trans e)]; exact hd
  rcases or_true hq with hq | hq
  · obtain ⟨s1, s2⟩ := and_true hq
    cases same_int (a := side) (b := 0) s1 rfl rfl
    obtain ⟨z, z1, z2⟩ := eq_true s2
    ev_at z2 []
    ev_at z1 []
    have hl := lits (unit (l := (m : Int) + 1) z1 z2)
    simp [Expr.eval, op_get, op_push, op_add, op_mul, a2, get_ws hi, g0, g1, c49, one, numEqual_run, loc, List.replicate] at hq5
    have h1 := (feq_iff (a := wl[m][0]) (b := fone) (by omega) (by decide)).mp hq5
    rw [fone_num] at h1
    have key := total_unit (l := (m : Int) + 1) (S := setN vs) (w := wfun wl) (w' := wfun (wl.set m [p0, p1])) hc1 (by omega)
      (by omega) (by rw [abs0]; exact hS) hl
      (by rw [abs0, decide_eq_true (by omega)]; show (fw wl (m + 1) true).num = 1; rw [e0]; exact h1)
      (fun u b h1 hne => ho u b h1 (by omega))
    have k0 : wfun (wl.set m [p0, p1]) (m + 1) true = p0.num := by show (fw _ _ _).num = _; rw [new0]
    rw [abs0, decide_eq_true (by omega), k0] at key
    refine ⟨n, cs1, vs, wl.set m [p0, p1], fmul x p0, hc1, hv, hw', fmul_den hd hp0, ?_, ?_⟩
    · rw [fmul_num (by omega) (by omega), ex, (countF_num hw cs1 _).2, (countF_num hw' cs1 _).2]
      exact key.symm
    · refine Option.some.inj (hr.symm.trans ?_)
      simp [warjun.wunit, Expr.eval, op_get, op_push, get0, get1, wproblemValue, c48, n0, numMul_run]
  · obtain ⟨s1, s2⟩ := and_true hq
    cases same_int (a := side) (b := 1) s1 rfl rfl
    obtain ⟨z, z1, z2⟩ := eq_true s2
    ev_at z2 []
    ev_at z1 []
    have hl := lits (unit (l := -((m : Int) + 1)) z1 (by rw [← z2]; simp [ints]))
    simp [Expr.eval, op_get, op_push, op_add, op_mul, a2, get_ws hi, g0, g1, c49, one, numEqual_run, loc, List.replicate] at hq5
    have h1 := (feq_iff (a := wl[m][1]) (b := fone) (by omega) (by decide)).mp hq5
    rw [fone_num] at h1
    have abs : (-((m : Int) + 1)).natAbs = m + 1 := by omega
    have key := total_unit (l := -((m : Int) + 1)) (S := setN vs) (w := wfun wl) (w' := wfun (wl.set m [p0, p1])) hc1 (by omega)
      (by omega) (by rw [abs]; exact hS) hl
      (by rw [abs, decide_eq_false (by omega)]; show (fw wl (m + 1) false).num = 1; rw [e1]; exact h1)
      (fun u b h1 hne => ho u b h1 (by omega))
    have k1 : wfun (wl.set m [p0, p1]) (m + 1) false = p1.num := by show (fw _ _ _).num = _; rw [new1]
    rw [abs, decide_eq_false (by omega), k1] at key
    refine ⟨n, cs1, vs, wl.set m [p0, p1], fmul x p1, hc1, hv, hw', fmul_den hd hp1, ?_, ?_⟩
    · rw [fmul_num (by omega) (by omega), ex, (countF_num hw cs1 _).2, (countF_num hw' cs1 _).2]
      exact key.symm
    · refine Option.some.inj (hr.symm.trans ?_)
      simp [warjun.wunit, Expr.eval, op_get, op_push, get0, get1, wproblemValue, c48, n1, numMul_run]

/-! `wfree` -/

include hN in
theorem wfree_ok : Keeps C warjun.wfree warjun.wfree.call := by
  intro args r ha h
  refine (weighted_iff hN).mpr ?_
  obtain ⟨a0, a1, a2, rfl, hy, ⟨v, rfl⟩, hz⟩ := promised3 ha
  obtain ⟨n, cs, vs, wl, x, hc, hv, hw, hd, ex, rfl⟩ := (weighted_iff hN).mp hy
  obtain ⟨ws, rfl⟩ := (ints_ok _).mp hz
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨e3, h3, h4⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  obtain ⟨hq, q3⟩ := and_true hq
  obtain ⟨q1, q2⟩ := and_true hq
  ev_at q1 []
  have q2 : v ≤ n := not_lt_some (x := n) (y := v) q2 rfl rfl
  rw [eval_call (run := warjun.unused.call) rfl (vs := [cls cs, .int v]) rfl, unused_run] at q3
  obtain ⟨m, rfl⟩ : ∃ m : Nat, v = (m : Int) + 1 := ⟨(v - 1).toNat, by omega⟩
  have hun : unusedB cs ((m + 1 : Nat) : Int) = true := by
    have := Value.bool.inj (Option.some.inj q3)
    rw [← this]; congr 1
  have hx := unused_iff hun
  obtain ⟨y, hy', rfl⟩ := set_some h2
  obtain ⟨-, rfl⟩ := setOf_some ((eval_call (run := components.setOf.call) rfl (vs := [.int n, ints vs]) rfl).symm.trans hy')
  obtain ⟨y, hy', rfl⟩ := set_some h3
  obtain ⟨hws, rfl⟩ := setOf_some ((eval_call (run := components.setOf.call) rfl (vs := [.int n, ints ws]) rfl).symm.trans hy')
  obtain ⟨hq, rfl⟩ := require_some h4
  obtain ⟨q4, q5⟩ := and_true hq
  have b1 : Op1.eval .bit (.int ((m : Int) + 1)) = some (.int ((2 ^ (m + 1) : Nat) : Int)) := by
    have h := op_bit (m + 1)
    rw [show ((m + 1 : Nat) : Int) = (m : Int) + 1 from by omega] at h
    exact h
  obtain ⟨z, z1, z2⟩ := eq_true q4
  cases z2
  rw [eval_op2 (x := .int (setN vs)) (y := .int ((2 ^ (m + 1) : Nat) : Int)) rfl (by rw [eval_op1 (x := .int ((m : Int) + 1)) rfl, b1]),
    op_meet] at z1
  have hS : (setN vs).testBit (m + 1) = false := (and_bit _ _).mp (Int.ofNat.inj (Value.int.inj (Option.some.inj z1)))
  obtain ⟨z, z1, z2⟩ := eq_true q5
  rw [eval_op2 (x := .int (setN vs)) (y := .int ((2 ^ (m + 1) : Nat) : Int)) rfl (by rw [eval_op1 (x := .int ((m : Int) + 1)) rfl, b1]),
    op_join] at z2
  have z1 : some (Value.int (setN ws)) = some z := z1
  have hb : setN ws = setN vs ||| 2 ^ (m + 1) :=
    Int.ofNat.inj (Value.int.inj (Option.some.inj (z1.trans z2.symm)))
  obtain ⟨hi, i0, i1, e0, e1⟩ := fw_get hw (m := m) (by omega)
  have g0 : Op2.eval .get (pairValue wl[m]) (.int 0) = some wl[m][0].value := get_pair (l := wl[m]) (k := 0) i0
  have g1 : Op2.eval .get (pairValue wl[m]) (.int 1) = some wl[m][1].value := get_pair (l := wl[m]) (k := 1) i1
  have a2 : (m : Int) + 1 + -1 = m := by omega
  have dm := hw.2 _ (List.getElem_mem hi)
  have d0 := dm.2 _ (List.getElem_mem i0)
  have d1 := dm.2 _ (List.getElem_mem i1)
  have k0 : wfun wl (m + 1) true = wl[m][0].num := by show (fw _ _ _).num = _; rw [e0]
  have k1 : wfun wl (m + 1) false = wl[m][1].num := by show (fw _ _ _).num = _; rw [e1]
  have key := total_unused hc (by omega) (by omega) hS hx (wfun wl)
  rw [k0, k1] at key
  have dsum := fadd_den d0 d1
  refine ⟨n, cs, ws, wl, fmul x (fadd wl[m][0] wl[m][1]), hc, hws, hw, fmul_den hd dsum, ?_, ?_⟩
  · rw [fmul_num (by omega) (by omega), fadd_num (by omega) (by omega), ex, (countF_num hw cs _).2, (countF_num hw cs _).2, hb]
    exact key.symm
  · refine Option.some.inj (hr.symm.trans ?_)
    simp [warjun.wfree, Expr.eval, op_get, op_push, op_add, op_mul, get0, get1, get2, wproblemValue, a2, get_ws hi, g0, g1,
      show warjun.wfree.calls[48]? = some weights.numMul.call from rfl, show warjun.wfree.calls[47]? = some weights.numAdd.call from rfl,
      numMul_run, numAdd_run]

/-! `wequal` -/

theorem promised9 {C : Calls} {t1 t2 t3 t4 t5 t6 t7 t8 t9 : Ty} {args : List Value}
    (h : Promised C [t1, t2, t3, t4, t5, t6, t7, t8, t9] args) :
    ∃ a b c d e f g k l, args = [a, b, c, d, e, f, g, k, l] ∧ t1.Ok C a ∧ t2.Ok C b ∧ t3.Ok C c ∧ t4.Ok C d ∧ t5.Ok C e ∧ t6.Ok C f ∧
      t7.Ok C g ∧ t8.Ok C k ∧ t9.Ok C l := by
  match args, h with
  | [a, b, c, d, e, f, g, k, l], h =>
    exact ⟨a, b, c, d, e, f, g, k, l, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩

theorem pair_two {NP : List Frac}
    (h : some (Value.bool (okPairB NP)) = some (Value.bool true)) : ∃ p0 p1, NP = [p0, p1] ∧ 0 < p0.den ∧ 0 < p1.den := by
  have q4 : NP.length = 2 ∧ ∀ q ∈ NP, 0 < q.den := by simpa [okPairB] using h
  match NP, q4 with
  | [a, b], q4 => exact ⟨a, b, rfl, q4.2 a (by simp), q4.2 b (by simp)⟩

include hF hN in
theorem wequal_ok : Keeps C warjun.wequal warjun.wequal.call := by
  intro args r ha h
  refine (weighted_iff hN).mpr ?_
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, rfl, hx, ⟨i, rfl⟩, ⟨j, rfl⟩, hy, ⟨vx, rfl⟩, ⟨vy, rfl⟩, ⟨flip, rfl⟩, hpx, hpy⟩ := promised9 ha
  obtain ⟨n, cs, ds, hc, hds, hf, rfl⟩ := (implied_iff hF).mp hx
  obtain ⟨n1, cs1, vs, wl, x, hc1, hv, hw, hd, ex, rfl⟩ := (weighted_iff hN).mp hy
  obtain ⟨PX, rfl⟩ := (pair_ok _).mp hpx
  obtain ⟨PY, rfl⟩ := (pair_ok _).mp hpy
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨e3, h3, h⟩ := seq_some h
  obtain ⟨e4, h4, h⟩ := seq_some h
  obtain ⟨e5, h5, h⟩ := seq_some h
  obtain ⟨e6, h6, h⟩ := seq_some h
  obtain ⟨e7, h7, h⟩ := seq_some h
  obtain ⟨e8, h8, h9⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  obtain ⟨hq, q8⟩ := and_true hq
  obtain ⟨hq, q7⟩ := and_true hq
  obtain ⟨hq, q6⟩ := and_true hq
  obtain ⟨hq, q5⟩ := and_true hq
  obtain ⟨hq, q4⟩ := and_true hq
  obtain ⟨hq, q3⟩ := and_true hq
  obtain ⟨q1, q2⟩ := and_true hq
  obtain ⟨e, rfl⟩ := same_cnf (n := n) (cs := cs) (m := n1) (ds := cs1) q1 rfl rfl
  cases e
  ev_at q2 []
  have q3 : vx ≤ n := not_lt_some (x := n) (y := vx) q3 rfl rfl
  ev_at q4 []
  have q5 : vy ≤ n := not_lt_some (x := n) (y := vy) q5 rfl rfl
  ev_at q6 []
  rw [eval_call (run := weights.okPair.call) rfl (vs := [pairValue PX]) rfl, okPair_run] at q7
  rw [eval_call (run := weights.okPair.call) rfl (vs := [pairValue PY]) rfl, okPair_run] at q8
  obtain ⟨a0, a1, rfl, da0, da1⟩ := pair_two q7
  obtain ⟨b0, b1, rfl, db0, db1⟩ := pair_two q8
  obtain ⟨mx, rfl⟩ : ∃ m : Nat, vx = (m : Int) + 1 := ⟨(vx - 1).toNat, by omega⟩
  obtain ⟨my, rfl⟩ : ∃ m : Nat, vy = (m : Int) + 1 := ⟨(vy - 1).toNat, by omega⟩
  have hne : mx ≠ my := fun e => by subst e; exact q6 rfl
  obtain ⟨hq2, rfl⟩ := require_some h2
  have c9 : warjun.wequal.calls[9]? = some components.has.call := rfl
  have c16 : warjun.wequal.calls[16]? = some components.setOf.call := rfl
  have c48 : warjun.wequal.calls[48]? = some weights.numMul.call := rfl
  have c49 : warjun.wequal.calls[49]? = some weights.numEqual.call := rfl
  have one : Value.list #[.int 1, .int 0, .int 1] = fone.value := rfl
  have loc : warjun.wequal.locals = 2 := rfl
  have absx : ((mx : Int) + 1).natAbs = mx + 1 := by omega
  have absy : ((my : Int) + 1).natAbs = my + 1 := by omega
  -- both are shown
  obtain ⟨s, hs, rfl⟩ := set_some h3
  obtain ⟨-, rfl⟩ := setOf_some ((eval_call (run := components.setOf.call) rfl (vs := [.int n, ints vs]) rfl).symm.trans hs)
  obtain ⟨hq4, rfl⟩ := require_some h4
  have runx := has_run (setN vs) (mx + 1)
  have runy := has_run (setN vs) (my + 1)
  push_cast at runx runy
  simp [Expr.eval, op_and, op_push, c9, runx, runy, loc, List.replicate, update] at hq4
  have hSx : (setN vs).testBit (mx + 1) = true := hq4.1
  have hSy : (setN vs).testBit (my + 1) = true := hq4.2
  obtain ⟨w0, hw0, rfl⟩ := set_some h5
  cases hw0
  obtain ⟨hix, ix0, ix1, ex0, ex1⟩ := fw_get hw (m := mx) (by omega)
  obtain ⟨hiy, iy0, iy1, ey0, ey1⟩ := fw_get hw (m := my) (by omega)
  have gx0 : Op2.eval .get (pairValue wl[mx]) (.int 0) = some wl[mx][0].value := get_pair (l := wl[mx]) (k := 0) ix0
  have gx1 : Op2.eval .get (pairValue wl[mx]) (.int 1) = some wl[mx][1].value := get_pair (l := wl[mx]) (k := 1) ix1
  have gy0 : Op2.eval .get (pairValue wl[my]) (.int 0) = some wl[my][0].value := get_pair (l := wl[my]) (k := 0) iy0
  have gy1 : Op2.eval .get (pairValue wl[my]) (.int 1) = some wl[my][1].value := get_pair (l := wl[my]) (k := 1) iy1
  have na0 : Op2.eval .get (pairValue [a0, a1]) (.int 0) = some a0.value := rfl
  have na1 : Op2.eval .get (pairValue [a0, a1]) (.int 1) = some a1.value := rfl
  have nb0 : Op2.eval .get (pairValue [b0, b1]) (.int 0) = some b0.value := rfl
  have nb1 : Op2.eval .get (pairValue [b0, b1]) (.int 1) = some b1.value := rfl
  have ax : (mx : Int) + 1 + -1 = mx := by omega
  have ay : (my : Int) + 1 + -1 = my := by omega
  have dmx := hw.2 _ (List.getElem_mem hix)
  have dmy := hw.2 _ (List.getElem_mem hiy)
  have dx0 := dmx.2 _ (List.getElem_mem ix0)
  have dx1 := dmx.2 _ (List.getElem_mem ix1)
  have dy0 := dmy.2 _ (List.getElem_mem iy0)
  have dy1 := dmy.2 _ (List.getElem_mem iy1)
  obtain ⟨hq6, rfl⟩ := require_some h6
  simp [Expr.eval, op_get, op_push, op_add, op_mul, op_and, ax, get_ws hix, gx0, gx1, c49, one, numEqual_run, loc, List.replicate,
    update] at hq6
  have x1t := (feq_iff (a := wl[mx][0]) (b := fone) (by omega) (by decide)).mp hq6.1
  have x1f := (feq_iff (a := wl[mx][1]) (b := fone) (by omega) (by decide)).mp hq6.2
  rw [fone_num] at x1t x1f
  obtain ⟨hq7, rfl⟩ := require_some h7
  let wl' := (wl.set mx [a0, a1]).set my [b0, b1]
  have hix' : mx < (wl.set mx [a0, a1]).length := by rw [List.length_set]; exact hix
  have hiy' : my < (wl.set mx [a0, a1]).length := by rw [List.length_set]; exact hiy
  have hput1 : Value.put (pairValue [a0, a1]) [.int mx] (wsValue wl) = some (wsValue (wl.set mx [a0, a1])) := put_map pairValue wl hix rfl
  have hput2 : Value.put (pairValue [b0, b1]) [.int my] (wsValue (wl.set mx [a0, a1])) = some (wsValue wl') :=
    put_map pairValue (wl.set mx [a0, a1]) hiy' rfl
  simp [Stmt.exec, Expr.eval, op_push, op_add, op_mul, op_get, ax, update, hput1, loc, List.replicate] at h8
  subst h8
  simp [Stmt.exec, Expr.eval, op_push, op_add, op_mul, op_get, ay, update, hput2, loc, List.replicate] at h9
  subst h9
  have hw' : OkW n wl' := ⟨by simp only [wl', List.length_set]; exact hw.1, fun l hl => by
    rcases List.mem_or_eq_of_mem_set hl with hl | rfl
    · rcases List.mem_or_eq_of_mem_set hl with hl | rfl
      · exact hw.2 l hl
      · exact ⟨rfl, by intro q hq; rcases List.mem_cons.mp hq with rfl | hq; exact da0; rcases List.mem_cons.mp hq with rfl | hq; exact da1; cases hq⟩
    · exact ⟨rfl, by intro q hq; rcases List.mem_cons.mp hq with rfl | hq; exact db0; rcases List.mem_cons.mp hq with rfl | hq; exact db1; cases hq⟩⟩
  have ho : ∀ u b, 1 ≤ u → u ≠ mx + 1 → u ≠ my + 1 → wfun wl' u b = wfun wl u b := by
    intro u b h1 hnx hny
    have : wl'.getD (u - 1) [] = wl.getD (u - 1) [] := by
      simp only [wl', List.getD_eq_getElem?_getD]
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    unfold wfun fw
    rw [this]
  have newx : ∀ b, fw wl' (mx + 1) b = if b then a0 else a1 := by
    intro b
    have : wl'[mx]?.getD [] = [a0, a1] := by
      simp only [wl']
      rw [List.getElem?_set_ne (fun e => hne e.symm), List.getElem?_set_self hix]; rfl
    cases b <;> simp [fw, List.getD_eq_getElem?_getD, this]
  have newy : ∀ b, fw wl' (my + 1) b = if b then b0 else b1 := by
    intro b
    have : wl'[my]?.getD [] = [b0, b1] := by
      simp only [wl']
      rw [List.getElem?_set_self hiy']; rfl
    cases b <;> simp [fw, List.getD_eq_getElem?_getD, this]
  have hwx : ∀ b, wfun wl (mx + 1) b = 1 := by
    intro b
    cases b
    · show (fw wl (mx + 1) false).num = 1; rw [ex1]; exact x1f
    · show (fw wl (mx + 1) true).num = 1; rw [ex0]; exact x1t
  have two {z : Value} {a b : Int} {k : Int} (z1 : Op2.eval .get (cls ds) (.int k) = some z) (z2 : ints [a, b] = z) : [a, b] ∈ ds := by
    obtain ⟨d, hd, e⟩ := get_cls_some z1
    rw [ints_inj (z2.trans e)]; exact hd
  have model {c : List Int} (hmem : c ∈ ds) (τ : Assignment) (hτ : cnf τ cs1 = true) : clause τ c = true :=
    List.all_eq_true.mp (hf τ hτ) _ hmem
  refine ⟨n, cs1, vs, wl', x, hc1, hv, hw', hd, ?_, ?_⟩
  · rw [ex, (countF_num hw cs1 _).2, (countF_num hw' cs1 _).2]
    rcases or_true hq2 with hq | hq
    · obtain ⟨hq, s3⟩ := and_true hq
      obtain ⟨s1, s2⟩ := and_true hq
      cases same_int (a := flip) (b := 0) s1 rfl rfl
      obtain ⟨z, z1, z2⟩ := eq_true s2
      ev_at z2 []
      ev_at z1 []
      have m1 := two (a := -((mx : Int) + 1)) (b := (my : Int) + 1) z1 (by rw [← z2]; simp [ints] <;> omega)
      obtain ⟨z, z1, z2⟩ := eq_true s3
      ev_at z2 []
      ev_at z1 []
      have m2 := two (a := (mx : Int) + 1) (b := -((my : Int) + 1)) z1 (by rw [← z2]; simp [ints] <;> omega)
      simp [Expr.eval, op_get, op_push, op_add, op_mul, op_and, ay, get_ws hiy, gy0, gy1, na0, na1, nb0, nb1, c48, c49, numEqual_run,
        numMul_run, loc, List.replicate, update] at hq7
      have y0 := (feq_iff (a := wl[my][0]) (b := fmul b0 a0) (by omega) (by have := fmul_den db0 da0; omega)).mp hq7.1
      have y1 := (feq_iff (a := wl[my][1]) (b := fmul b1 a1) (by omega) (by have := fmul_den db1 da1; omega)).mp hq7.2
      rw [fmul_num (by omega) (by omega)] at y0 y1
      refine (total_equal (pos := true) (x := mx + 1) (y := my + 1) hc1 (by omega) (by omega) (by omega) (by omega) (by omega) hSx hSy
        (fun τ hτ => ?_) hwx (fun b => ?_) (fun u b h1 hnx hny => ho u b h1 hnx hny)).symm
      · have := equal_of_clauses (a := (mx : Int) + 1) (b := (my : Int) + 1) (by omega) (by omega) (model m1 τ hτ) (model m2 τ hτ)
        rwa [absx, absy] at this
      · cases b
        · show (fw wl (my + 1) false).num = (fw wl' (my + 1) false).num * (fw wl' (mx + 1) (false == true)).num
          rw [ey1, newy, newx]; exact y1
        · show (fw wl (my + 1) true).num = (fw wl' (my + 1) true).num * (fw wl' (mx + 1) (true == true)).num
          rw [ey0, newy, newx]; exact y0
    · obtain ⟨hq, s3⟩ := and_true hq
      obtain ⟨s1, s2⟩ := and_true hq
      cases same_int (a := flip) (b := 1) s1 rfl rfl
      obtain ⟨z, z1, z2⟩ := eq_true s2
      ev_at z2 []
      ev_at z1 []
      have m1 := two (a := -((mx : Int) + 1)) (b := -((my : Int) + 1)) z1 (by rw [← z2]; simp [ints] <;> omega)
      obtain ⟨z, z1, z2⟩ := eq_true s3
      ev_at z2 []
      ev_at z1 []
      have m2 := two (a := (mx : Int) + 1) (b := (my : Int) + 1) z1 (by rw [← z2]; simp [ints] <;> omega)
      simp [Expr.eval, op_get, op_push, op_add, op_mul, op_and, ay, get_ws hiy, gy0, gy1, na0, na1, nb0, nb1, c48, c49, numEqual_run,
        numMul_run, loc, List.replicate, update] at hq7
      have y0 := (feq_iff (a := wl[my][0]) (b := fmul b0 a1) (by omega) (by have := fmul_den db0 da1; omega)).mp hq7.1
      have y1 := (feq_iff (a := wl[my][1]) (b := fmul b1 a0) (by omega) (by have := fmul_den db1 da0; omega)).mp hq7.2
      rw [fmul_num (by omega) (by omega)] at y0 y1
      refine (total_equal (pos := false) (x := mx + 1) (y := my + 1) hc1 (by omega) (by omega) (by omega) (by omega) (by omega) hSx hSy
        (fun τ hτ => ?_) hwx (fun b => ?_) (fun u b h1 hnx hny => ho u b h1 hnx hny)).symm
      · have := opposite_of_clauses (a := (mx : Int) + 1) (b := (my : Int) + 1) (by omega) (by omega) (model m1 τ hτ) (model m2 τ hτ)
        rwa [absx, absy] at this
      · cases b
        · show (fw wl (my + 1) false).num = (fw wl' (my + 1) false).num * (fw wl' (mx + 1) (false == false)).num
          rw [ey1, newy, newx]; exact y1
        · show (fw wl (my + 1) true).num = (fw wl' (my + 1) true).num * (fw wl' (mx + 1) (true == false)).num
          rw [ey0, newy, newx]; exact y0
  · refine Option.some.inj (hr.symm.trans ?_)
    simp [warjun.wequal, Expr.eval, op_get, op_push, get0, get1, wproblemValue, wl']

/-! `wzero` -/

theorem cat_cls (a b : List (List Int)) : Op2.eval .cat (cls a) (cls b) = some (cls (a ++ b)) := by simp [cls, Op2.eval]

include hN in
theorem wzero_ok : Keeps C warjun.wzero warjun.wzero.call := by
  intro args r ha h
  refine (weighted_iff hN).mpr ?_
  obtain ⟨a0, a1, a2, rfl, hy, hp, hz⟩ := promised3 ha
  obtain ⟨n, cs', vs', wl', x, hc, hv, hw, hd, ex, rfl⟩ := (weighted_iff hN).mp hy
  obtain ⟨m, cs, vs, wl, rfl⟩ := wproblem_ok.mp hp
  obtain ⟨ls, rfl⟩ := (ints_ok _).mp hz
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h3⟩ := seq_some h
  obtain ⟨q, hq, rfl⟩ := set_some h1
  ev_at hq [wproblemValue]
  subst hq
  have loc : warjun.wzero.locals = 1 := rfl
  have c16 : warjun.wzero.calls[16]? = some components.setOf.call := rfl
  have c103 : warjun.wzero.calls[103]? = some warjun.against.call := rfl
  have c104 : warjun.wzero.calls[104]? = some warjun.zeros.call := rfl
  obtain ⟨hq, rfl⟩ := require_some h2
  obtain ⟨hq, q3⟩ := and_true hq
  obtain ⟨q1, q2⟩ := and_true hq
  obtain ⟨rfl, rfl⟩ := same_cnf (n := n) (cs := cs') (m := m) (ds := cs ++ against ls) q1
    (by ev [loc, List.replicate, wproblemValue]) (by ev [loc, List.replicate, wproblemValue, cnfValue, c103, against_run, cat_cls])
  obtain ⟨z, z1, z2⟩ := eq_true q2
  ev_at z1 [loc, List.replicate, wproblemValue]
  ev_at z2 [loc, List.replicate, wproblemValue]
  cases ints_inj (z1.trans z2.symm)
  have ew := same_ws (a := wl') (b := wl) q3 (by ev [loc, List.replicate, wproblemValue]) (by ev [loc, List.replicate, wproblemValue])
  subst ew
  -- the literals are those of the unit clauses, so they are variables of the formula
  have hs : Scope n ls := by
    intro l hl
    have := hc [-l] (List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩)) (-l) (by simp)
    exact ⟨by omega, by simpa using this.2⟩
  obtain ⟨hq, rfl⟩ := require_some h3
  ev_at hq [loc, List.replicate, wproblemValue, c16, c104, setOf_run hv, zeros_run hw (setN vs') hs]
  have hz : ∀ l ∈ ls, (setN vs').testBit l.natAbs = true ∧ wfun wl' l.natAbs (decide (0 < l)) = 0 := by
    intro l hl
    have := List.all_eq_true.mp hq l hl
    obtain ⟨t1, t2⟩ := Bool.and_eq_true _ _ ▸ this
    refine ⟨t1, ?_⟩
    unfold swF at t2
    rw [if_pos t1] at t2
    have := (feq_iff (a := fw wl' l.natAbs (decide (0 < l))) (b := fzero) (by have := fw_den hw l.natAbs (decide (0 < l)); omega)
      (by decide)).mp t2
    rw [fzero_num] at this
    exact this
  refine ⟨n, cs, vs', wl', x, fun c h => hc c (List.mem_append_left _ h), hv, hw, hd, ?_, ?_⟩
  · rw [ex, (countF_num hw _ _).2, (countF_num hw _ _).2]
    exact total_zero hc hz
  · refine Option.some.inj (hr.symm.trans ?_)
    simp [warjun.wzero, Expr.eval, op_get, op_push, get0, get1, wproblemValue, loc, List.replicate]

/-! Steps that change the clauses -/

/-- If `p` implies `q` on a list, and both hold as often, they agree on it. -/
theorem countP_agree {α} {p q : α → Bool} : ∀ {L : List α}, (∀ x ∈ L, p x = true → q x = true) →
    L.countP p = L.countP q → ∀ x ∈ L, p x = q x
  | [], _, _, x, hx => by cases hx
  | a :: L, hi, he, x, hx => by
    have hi' : ∀ x ∈ L, p x = true → q x = true := fun x h => hi x (List.mem_cons_of_mem _ h)
    have hle : L.countP p ≤ L.countP q := List.countP_mono_left hi'
    have ha := hi a List.mem_cons_self
    rw [List.countP_cons, List.countP_cons] at he
    have key : p a = q a ∧ L.countP p = L.countP q := by
      cases hp : p a <;> cases hq : q a <;> simp [hp, hq] at he ha ⊢ <;> omega
    rcases List.mem_cons.mp hx with rfl | hx
    · exact key.1
    · exact countP_agree hi' key.2 x hx

/-- Each model of `cs` is one of `ds`, over the same variables, with the same shown ones, and both have the same count. Then they have
the same ways, and so the same weighted count. -/
theorem total_move {cs ds : List (List Int)} {n S : Nat} (hsub : ∀ σ, cnf σ cs = true → cnf σ ds = true)
    (he : projected n cs S = projected n ds S) (w : Nat → Bool → Num) :
    total n S w (ext cs n S) = total n S w (ext ds n S) := by
  have imp : ∀ b ∈ table n, extB cs n S [] b = true → extB ds n S [] b = true := by
    intro b _ h
    obtain ⟨r, hr, h1, h2⟩ := Arjun.extB_iff.mp h
    exact Arjun.extB_iff.mpr ⟨r, hr, hsub _ h1, h2⟩
  have eq := countP_agree imp he
  exact total_congr w fun σ => eq _ (cut_mem n S σ)

theorem wproblem_inj {n m : Int} {cs ds : List (List Int)} {vs ws : List Int} {wl wl' : List (List Frac)}
    (h : wproblemValue n cs vs wl = wproblemValue m ds ws wl') : n = m ∧ cs = ds ∧ vs = ws ∧ wl = wl' := by
  simp only [wproblemValue, Value.list.injEq, Array.mk.injEq, List.cons.injEq, and_true] at h
  obtain ⟨h1, h2⟩ := cnf_inj h.1
  exact ⟨h1, h2, ints_inj h.2.1, ws_inj h.2.2.1⟩

include hF in
theorem keep_ok : Keeps C warjun.keep warjun.keep.call := by
  intro args v ha h
  refine (implied_iff hF).mpr ?_
  obtain ⟨x, y, rfl, hx, hy⟩ := promised2 ha
  obtain ⟨n, cs, ds, hc, hd, hf, rfl⟩ := (implied_iff hF).mp hx
  obtain ⟨ids, rfl⟩ := (ints_ok _).mp hy
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h2⟩ := seq_some h
  cases h1
  obtain ⟨es, w, rfl, hes⟩ := loop_inv (n := ids.length)
    (fun _ e => ∃ es w, e = [.list #[cnfValue n cs, cls ds], ints ids, cls es, w] ∧ ∀ c ∈ es, c ∈ ds) h2 (by ev [])
    ⟨[], _, rfl, fun c h => by cases h⟩ (by
      rintro k e e' hk ⟨es, w, rfl, hes⟩ h
      obtain ⟨u, hu, rfl⟩ := push_some h rfl
      rw [eval_op2 (x := cls ds) (y := .int ids[k]) rfl (by ev [get_ints hk])] at hu
      obtain ⟨d, hdm, rfl⟩ := get_cls_some hu
      refine ⟨es ++ [d], .int k, by simp [cls], fun c hc => ?_⟩
      rcases List.mem_append.mp hc with hc | hc
      · exact hes c hc
      · rw [List.mem_singleton.mp hc]; exact hdm)
  refine ⟨n, cs, es, hc, fun c h => hd c (hes c h), fun σ hσ => ?_, (Option.some.inj hr).symm⟩
  exact List.all_eq_true.mpr fun c h => List.all_eq_true.mp (hf σ hσ) c (hes c h)

variable (hR : C[76]? = some warjun.Reduced.invariant.call)

include hR in
theorem reduced_of (v : Value) (h : warjun.Reduced.Ok C v) : Arjun.IsReduced v := by
  have c2 : warjun.Reduced.invariant.calls[2]? = some cnf.wellFormed.call := rfl
  have c17 : warjun.Reduced.invariant.calls[17]? = some components.projectedCount.call := rfl
  obtain ⟨⟨x, _, rfl, hx, y, _, e, hy, z, _, e1, ⟨k, rfl⟩, e'⟩, _, _, hr, e'', h⟩ := h
  cases e; cases e1; cases e'; cases e''
  cases hR.symm.trans hr
  obtain ⟨_, h1, h⟩ := call_some h
  cases h1
  obtain ⟨n, cs, vs, rfl⟩ := problem_ok.mp hx
  obtain ⟨m, ds, ws, rfl⟩ := problem_ok.mp hy
  obtain ⟨h, h3⟩ := and_true h
  obtain ⟨h1, h2⟩ := and_true h
  rw [eval_call c2 (vs := [cnfValue n cs]) rfl, wellFormed_run] at h1
  rw [eval_call c2 (vs := [cnfValue m ds]) rfl, wellFormed_run] at h2
  obtain ⟨n, rfl, hc⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj h1))
  obtain ⟨m, rfl, hd⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj h2))
  obtain ⟨z, h4, h5⟩ := eq_true h3
  obtain ⟨hv, rfl⟩ := projectedCount_some hc ((eval_call c17 (vs := [problemValue n cs vs]) rfl).symm.trans h4)
  obtain ⟨a, b, ha, hb, h6⟩ := op2_some h5
  obtain ⟨hw, rfl⟩ := projectedCount_some hd ((eval_call c17 (vs := [problemValue m ds ws]) rfl).symm.trans hb)
  obtain ⟨x, hx, ha⟩ := op1_some ha
  obtain ⟨k', rfl, rfl⟩ := Arjun.bit_some ha
  cases hx
  rw [op_mul] at h6
  refine ⟨n, cs, vs, m, ds, ws, k', hc, hv, hd, hw, ?_, rfl⟩
  have := Value.int.inj (Option.some.inj h6)
  exact Int.ofNat.inj (this.symm.trans (Int.natCast_mul _ _).symm)

include hF hN hR in
theorem wmove_ok : Keeps C warjun.wmove warjun.wmove.call := by
  intro args v ha h
  refine (weighted_iff hN).mpr ?_
  obtain ⟨a0, a1, a2, a3, rfl, hx, he, hy, hp⟩ := promised4 ha
  obtain ⟨n, cs, vs, m, ds, ws, k, hc, hv, hd, hw, hk, rfl⟩ := reduced_of hR _ hx
  obtain ⟨n2, cs2, es, hc2, hes, hsub, rfl⟩ := (implied_iff hF).mp he
  obtain ⟨n3, cs3, vs3, wl3, x, hc3, hv3, hw3, hxd, ex, rfl⟩ := (weighted_iff hN).mp hy
  obtain ⟨n4, cs4, vs4, wl4, rfl⟩ := wproblem_ok.mp hp
  have loc : warjun.wmove.locals = 0 := rfl
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨e3, h3, h⟩ := seq_some h
  obtain ⟨e4, h4, h5⟩ := seq_some h
  obtain ⟨q1, rfl⟩ := require_some h1
  obtain ⟨q2, rfl⟩ := require_some h2
  obtain ⟨q3, rfl⟩ := require_some h3
  obtain ⟨q4, rfl⟩ := require_some h4
  obtain ⟨q5, rfl⟩ := require_some h5
  have k0 : (k : Int) = 0 := same_int q1 (by ev [loc, List.replicate]) (by ev [])
  have k0 : k = 0 := by omega
  subst k0
  obtain ⟨e1, e2, e3⟩ := Arjun.same_problem (n := n) (cs := cs) (vs := vs) (m := n4) (ds := cs4) (ws := vs4) q2
    (by ev [loc, List.replicate, problemValue]) (by ev [loc, List.replicate, wproblemValue, problemValue])
  subst n4 cs4 vs4
  obtain ⟨e1, e2⟩ := same_cnf (n := n2) (cs := cs2) (m := n) (ds := cs) q3 (by ev [loc, List.replicate])
    (by ev [loc, List.replicate, wproblemValue])
  have e : n2 = n := by omega
  subst n2 cs2
  obtain ⟨e1, e2, e3⟩ := Arjun.same_problem (n := m) (cs := ds) (vs := ws) (m := n) (ds := es) (ws := vs) q4
    (by ev [loc, List.replicate, problemValue]) (by ev [loc, List.replicate, wproblemValue, problemValue, cnfValue])
  have e : m = n := by omega
  subst m ds ws
  obtain ⟨z, z1, z2⟩ := eq_true q5
  ev_at z1 [loc, List.replicate]
  ev_at z2 [loc, List.replicate, problemValue, wproblemValue]
  obtain ⟨e1, e2, e3, e4⟩ := wproblem_inj (z1.trans z2.symm)
  have e : n3 = n := by omega
  subst n3 cs3 vs3 wl4
  have hcount : projected n cs (setN vs) = projected n es (setN vs) := by simpa using hk
  refine ⟨n, cs, vs, wl3, x, hc, hv, hw3, hxd, ?_, ?_⟩
  · rw [ex, (countF_num hw3 _ _).2, (countF_num hw3 _ _).2]
    exact (total_move hsub hcount _).symm
  · refine Option.some.inj (hr.symm.trans ?_)
    simp [warjun.wmove, Expr.eval, op_get, op_push, get0, get1, wproblemValue, loc, List.replicate]

/-! All functions -/

/-- Where function `i` of `arjun.lib` is in `warjun.lib`. -/
def atArjun (i : Nat) : Nat := if i < 47 then i else i + 28

theorem has_weights : Imports weights.lib warjun.lib id := Library.imports_ok (by decide +kernel)

theorem has_arjun : Imports arjun.lib warjun.lib atArjun := Library.imports_ok (by decide +kernel)

set_option maxRecDepth 100000 in
theorem admitted : warjun.lib.Admitted := by
  refine Library.admitted_of_all fun i hi => ?_
  have hi : i < 111 := hi
  by_cases h1 : i < 75
  · exact has_weights.admitted Weights.admitted (i := i) h1
  · by_cases h2 : i < 95
    · have := has_arjun.admitted Arjun.admitted (i := i - 28) (show i - 28 < 67 by omega)
      rw [show atArjun (i - 28) = i by unfold atArjun; rw [if_neg (by omega)]; omega] at this
      exact this
    · intro f run hf hr hc
      have : i = 95 ∨ i = 96 ∨ i = 97 ∨ i = 98 ∨ i = 99 ∨ i = 100 ∨ i = 101 ∨ i = 102 ∨ i = 103 ∨ i = 104 ∨ i = 105 ∨ i = 106 ∨
        i = 107 ∨ i = 108 ∨ i = 109 ∨ i = 110 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · cases hf; cases hr; exact wany_ok rfl rfl
      · cases hf; cases hc
      · cases hf; cases hr; exact wreproject_ok rfl rfl
      · cases hf; cases hr; exact wunit_ok rfl rfl
      · cases hf; cases hc
      · cases hf; cases hc
      · cases hf; cases hr; exact wfree_ok rfl
      · cases hf; cases hr; exact wequal_ok rfl rfl
      · cases hf; cases hc
      · cases hf; cases hc
      · cases hf; cases hc
      · cases hf; cases hr; exact wzero_ok rfl
      · cases hf; cases hc
      · cases hf; cases hc
      · cases hf; cases hr; exact keep_ok rfl
      · cases hf; cases hr; exact wmove_ok rfl rfl rfl

end Cert.Warjun
