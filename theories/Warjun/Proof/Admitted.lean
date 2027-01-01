import Warjun.Proof.Meaning
import ProofKit.Import
/-
The proof of `warjun.lib`: every function keeps the invariants.

`weights` comes first and keeps the numbers of its 70 functions, 42 of which are those of `components`. `arjun` has these 42 at
their old places, and its own 20 behind `weights`. `ProofKit/Import.lean` carries both proofs over. The functions of `warjun.lib`
itself come after these 90.
-/
namespace Cert.Warjun
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Weights

set_option linter.unusedSimpArgs false

variable {C : Calls}

theorem get5 (a : Array Value) : Value.get a 5 = a[5]? := rfl
theorem get6 (a : Array Value) : Value.get a 6 = a[6]? := rfl

/-! The functions. `hK`, `hP`, `hN`: the numbers of the invariants in `C`. -/

variable (hK : C[20]? = some components.Component.invariant.call) (hP : C[55]? = some weights.WComponent.invariant.call)
  (hN : C[51]? = some weights.Weighted.invariant.call)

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
        show warjun.wany.calls[45]? = some weights.choose.call from rfl, choose_run, wcomponentValue, fzero, Frac.value]
    · have : ((k : Int) = 0) = False := by simp; omega
      simp [warjun.wany, Expr.eval, componentValue, op_get, get0, get3, get4, get5, get6, op_push, op_eq, this, hk0,
        show warjun.wany.calls[45]? = some weights.choose.call from rfl, choose_run, wcomponentValue, fone, Frac.value]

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
  have c43 : warjun.wunit.calls[43]? = some weights.numMul.call := rfl
  have c44 : warjun.wunit.calls[44]? = some weights.numEqual.call := rfl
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
    simp [Expr.eval, op_get, op_push, op_add, op_mul, a2, get_ws hi, g0, g1, c44, one, numEqual_run, loc, List.replicate] at hq5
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
      simp [warjun.wunit, Expr.eval, op_get, op_push, get0, get1, wproblemValue, c43, n0, numMul_run]
  · obtain ⟨s1, s2⟩ := and_true hq
    cases same_int (a := side) (b := 1) s1 rfl rfl
    obtain ⟨z, z1, z2⟩ := eq_true s2
    ev_at z2 []
    ev_at z1 []
    have hl := lits (unit (l := -((m : Int) + 1)) z1 (by rw [← z2]; simp [ints]))
    simp [Expr.eval, op_get, op_push, op_add, op_mul, a2, get_ws hi, g0, g1, c44, one, numEqual_run, loc, List.replicate] at hq5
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
      simp [warjun.wunit, Expr.eval, op_get, op_push, get0, get1, wproblemValue, c43, n1, numMul_run]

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
      show warjun.wfree.calls[43]? = some weights.numMul.call from rfl, show warjun.wfree.calls[42]? = some weights.numAdd.call from rfl,
      numMul_run, numAdd_run]

/-! All functions -/

/-- Where function `i` of `arjun.lib` is in `warjun.lib`. -/
def atArjun (i : Nat) : Nat := if i < 42 then i else i + 28

theorem has_weights : Imports weights.lib warjun.lib id := Library.imports_ok (by decide +kernel)

theorem has_arjun : Imports arjun.lib warjun.lib atArjun := Library.imports_ok (by decide +kernel)

set_option maxRecDepth 100000 in
theorem admitted : warjun.lib.Admitted := by
  refine Library.admitted_of_all fun i hi => ?_
  have hi : i < 97 := hi
  by_cases h1 : i < 70
  · exact has_weights.admitted Weights.admitted (i := i) h1
  · by_cases h2 : i < 90
    · have := has_arjun.admitted Arjun.admitted (i := i - 28) (show i - 28 < 62 by omega)
      rw [show atArjun (i - 28) = i by unfold atArjun; rw [if_neg (by omega)]; omega] at this
      exact this
    · intro f run hf hr hc
      have : i = 90 ∨ i = 91 ∨ i = 92 ∨ i = 93 ∨ i = 94 ∨ i = 95 ∨ i = 96 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · cases hf; cases hr; exact wany_ok rfl rfl
      · cases hf; cases hc
      · cases hf; cases hr; exact wreproject_ok rfl rfl
      · cases hf; cases hr; exact wunit_ok rfl rfl
      · cases hf; cases hc
      · cases hf; cases hc
      · cases hf; cases hr; exact wfree_ok rfl

end Cert.Warjun
