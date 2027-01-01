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

/-! All functions -/

/-- Where function `i` of `arjun.lib` is in `warjun.lib`. -/
def atArjun (i : Nat) : Nat := if i < 42 then i else i + 28

theorem has_weights : Imports weights.lib warjun.lib id := Library.imports_ok (by decide +kernel)

theorem has_arjun : Imports arjun.lib warjun.lib atArjun := Library.imports_ok (by decide +kernel)

theorem admitted : warjun.lib.Admitted := by
  refine Library.admitted_of_all fun i hi => ?_
  have hi : i < 93 := hi
  by_cases h1 : i < 70
  · exact has_weights.admitted Weights.admitted (i := i) h1
  · by_cases h2 : i < 90
    · have := has_arjun.admitted Arjun.admitted (i := i - 28) (show i - 28 < 62 by omega)
      rw [show atArjun (i - 28) = i by unfold atArjun; rw [if_neg (by omega)]; omega] at this
      exact this
    · intro f run hf hr hc
      match i, hi, h2 with
      | 90, _, _ => cases hf; cases hr; exact wany_ok rfl rfl
      | 91, _, _ => cases hf; cases hc
      | 92, _, _ => cases hf; cases hr; exact wreproject_ok rfl rfl

end Cert.Warjun
