import Warjun.Proof.Admitted
/-
The proof of `scaled.lib`: `scaled` keeps the invariant of `Scaled`. `warjun` is its only import, so the 112 functions of
`warjun.lib` keep their numbers, and its proof holds as it is. The invariant of `Scaled` is function 112.
-/
namespace Cert.Scaled
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Weights

set_option linter.unusedSimpArgs false

load_library scaled

/-- A weighted problem and a factor, as data. -/
def sproblemValue (n : Int) (cs : List (List Int)) (vs : List Int) (wl : List (List Frac)) (f : Frac) : Value :=
  .list #[wproblemValue n cs vs wl, f.value]

/-- What the invariant of `Scaled` says. -/
def IsScaled (v : Value) : Prop :=
  ∃ (n : Nat) (cs : List (List Int)) (vs : List Int) (wl : List (List Frac)) (f x : Frac), InScope n cs ∧ Components.Vars n vs ∧
    OkW n wl ∧ 0 < f.den ∧ 0 < x.den ∧ x.num = f.num * (countF n cs (setN vs) wl).num ∧
    v = .list #[sproblemValue n cs vs wl f, x.value]

variable {C : Calls}

theorem sproblem_ok {v : Value} : scaled.SProblem.Ok C v ↔ ∃ n cs vs wl f, v = sproblemValue n cs vs wl f := by
  constructor
  · rintro ⟨x, _, rfl, hx, y, _, e, hy, e'⟩
    cases e; cases e'
    obtain ⟨n, cs, vs, wl, rfl⟩ := wproblem_ok.mp hx
    obtain ⟨f, rfl⟩ := (num_ok _).mp hy
    exact ⟨n, cs, vs, wl, f, rfl⟩
  · rintro ⟨n, cs, vs, wl, f, rfl⟩
    exact ⟨_, _, rfl, wproblem_ok.mpr ⟨_, _, _, _, rfl⟩, _, _, rfl, (num_ok _).mpr ⟨_, rfl⟩, rfl⟩

theorem scaled_iff (hC : C[112]? = some scaled.Scaled.invariant.call) {v : Value} : scaled.Scaled.Ok C v ↔ IsScaled v := by
  have c2 : scaled.Scaled.invariant.calls[2]? = some cnf.wellFormed.call := rfl
  have c48 : scaled.Scaled.invariant.calls[48]? = some weights.numMul.call := rfl
  have c49 : scaled.Scaled.invariant.calls[49]? = some weights.numEqual.call := rfl
  have c52 : scaled.Scaled.invariant.calls[52]? = some weights.okWeights.call := rfl
  have c55 : scaled.Scaled.invariant.calls[55]? = some weights.weightedCount.call := rfl
  constructor
  · rintro ⟨⟨x, _, rfl, hP, y, _, e, hy, e'⟩, _, _, hr, e'', h⟩
    cases e; cases e'; cases e''
    cases hC.symm.trans hr
    obtain ⟨_, h1, h⟩ := call_some h
    cases h1
    obtain ⟨n, cs, vs, wl, f, rfl⟩ := sproblem_ok.mp hP
    obtain ⟨q, rfl⟩ := (num_ok _).mp hy
    obtain ⟨h, h5⟩ := and_true h
    obtain ⟨h, h4⟩ := and_true h
    obtain ⟨h, h3⟩ := and_true h
    obtain ⟨h1, h2⟩ := and_true h
    rw [eval_call c2 (vs := [cnfValue n cs]) rfl, wellFormed_run] at h1
    obtain ⟨n, rfl, hc⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj h1))
    rw [eval_call c52 (vs := [.int n, wsValue wl]) rfl, okWeights_run] at h2
    have hw := okB_iff.mp (Value.bool.inj (Option.some.inj h2))
    have hf := den_some h3 rfl
    have hd := den_some h4 rfl
    cases e : weights.weightedCount.call [wproblemValue n cs vs wl] with
    | none => simp [Expr.eval, c48, c49, c55, op_push, op_get, get0, get1, e, sproblemValue] at h5
    | some a =>
      obtain ⟨hv, rfl⟩ := weightedCount_some hc hw e
      simp [Expr.eval, c48, c49, c55, op_push, op_get, get0, get1, e, sproblemValue, numMul_run, numEqual_run] at h5
      have hm := fmul_den hf (countF_num hw cs (setN vs)).1
      refine ⟨n, cs, vs, wl, f, q, hc, hv, hw, hf, hd, ?_, rfl⟩
      rw [(feq_iff (by omega) (by omega)).mp h5, fmul_num (by omega) (by have := (countF_num hw cs (setN vs)).1; omega)]
  · rintro ⟨n, cs, vs, wl, f, q, hc, hv, hw, hf, hd, hx, rfl⟩
    refine ⟨⟨_, _, rfl, sproblem_ok.mpr ⟨_, _, _, _, _, rfl⟩, _, _, rfl, (num_ok _).mpr ⟨_, rfl⟩, rfl⟩, _, _, hC, rfl, call_run rfl ?_⟩
    have hm := fmul_den hf (countF_num hw cs (setN vs)).1
    refine and_eval (and_eval (and_eval (and_eval ?_ ?_) (den_eval rfl hf)) (den_eval rfl hd)) ?_
    · rw [eval_call c2 (vs := [cnfValue n cs]) rfl, wellFormed_run, wellFormedB_iff.mpr ⟨n, rfl, hc⟩]
    · rw [eval_call c52 (vs := [.int n, wsValue wl]) rfl, okWeights_run, okB_iff.mpr hw]
    · have : feq q (fmul f (countF n cs (setN vs) wl)) = true := by
        refine (feq_iff (by omega) (by omega)).mpr ?_
        rw [hx, fmul_num (by omega) (by have := (countF_num hw cs (setN vs)).1; omega)]
      simp [Expr.eval, c48, c49, c55, op_push, op_get, get0, get1, sproblemValue, weightedCount_run hc hv hw, numMul_run, numEqual_run, this]

variable (hN : C[56]? = some weights.Weighted.invariant.call) (hS : C[112]? = some scaled.Scaled.invariant.call)

include hN hS in
theorem scaled_ok : Keeps C scaled.scaled scaled.scaled.call := by
  intro args v ha h
  refine (scaled_iff hS).mpr ?_
  obtain ⟨x, y, rfl, hx, hy⟩ := promised2 ha
  obtain ⟨n, cs, vs, wl, x, hc, hv, hw, hd, e, rfl⟩ := (weighted_iff hN).mp hx
  obtain ⟨n', cs', vs', wl', f, rfl⟩ := sproblem_ok.mp hy
  have loc : scaled.scaled.locals = 0 := rfl
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨hq, rfl⟩ := require_some h
  obtain ⟨q1, q2⟩ := and_true hq
  have hf := den_some (q := f) q2 (by ev [loc, List.replicate, sproblemValue])
  obtain ⟨z, z1, z2⟩ := eq_true q1
  ev_at z1 [loc, List.replicate]
  ev_at z2 [loc, List.replicate, sproblemValue]
  obtain ⟨e1, e2, e3, e4⟩ := Warjun.wproblem_inj (z1.trans z2.symm)
  have e0 : n' = n := by omega
  subst e0 e2 e3 e4
  refine ⟨n, cs, vs, wl, f, fmul f x, hc, hv, hw, hf, fmul_den hf hd, by rw [fmul_num (by omega) (by omega), e], ?_⟩
  refine Option.some.inj (hr.symm.trans ?_)
  simp [scaled.scaled, Expr.eval, op_get, op_push, get0, get1, sproblemValue, wproblemValue, loc, List.replicate,
    show scaled.scaled.calls[48]? = some weights.numMul.call from rfl, numMul_run]

/-! All functions -/

theorem has_warjun : Imports warjun.lib scaled.lib id := Library.imports_ok (by decide +kernel)

set_option maxRecDepth 100000 in
theorem admitted : scaled.lib.Admitted := by
  refine Library.admitted_of_all fun i hi => ?_
  have hi : i < 115 := hi
  by_cases h1 : i < 112
  · exact has_warjun.admitted Warjun.admitted (i := i) h1
  · intro f run hf hr hc
    have : i = 112 ∨ i = 113 ∨ i = 114 := by omega
    rcases this with rfl | rfl | rfl
    · cases hf; cases hc
    · cases hf; cases hc
    · cases hf; cases hr; exact scaled_ok rfl rfl

end Cert.Scaled
