import Weights.Proof.Admitted
/-
The mathematics of `warjun.lib`. Nothing here is about the language or the library.
-/
namespace Cert.Warjun
open Cert Cert.Cnf Cert.Components Cert.Weights

set_option linter.unusedSimpArgs false

/-! A component that was counted without weights -/

/-- If the number is 0, nothing is allowed, and the set of ways is empty. Otherwise, with no shown variable, the set has the one
way to set nothing. -/
theorem ways_any {cs : List (List Int)} {n S' O V K k : Nat} {outer : List Int} (h : ComponentOk cs n S' O V outer K k) (S : Nat)
    (hk : k = 0 ∨ V &&& S = 0) (w : Nat → Bool → Num) :
    ∃ W, Ways cs n S V (fun σ => cnf σ cs = true ∧ clause σ outer = false) K [] W ∧
      total n (V &&& S) w W = if k = 0 then 0 else 1 := by
  by_cases hk0 : k = 0
  · subst hk0
    obtain ⟨L, hL, hcov⟩ := h.upper
    cases List.eq_nil_of_length_eq_zero hL
    refine ⟨fun _ => false, ⟨fun _ _ _ => rfl, fun σ hσ => ?_, fun σ hσ => by cases hσ⟩, ?_⟩
    · obtain ⟨τ, hτ, -⟩ := hcov σ hσ
      cases hτ
    · rw [if_pos rfl]; exact total_false _ _ _
  · have hVS := hk.resolve_left hk0
    obtain ⟨L, hL, -, hall⟩ := h.lower
    match L, hL, hall with
    | [], hL, _ => exact absurd hL.symm hk0
    | τ :: _, _, hall =>
      refine ⟨fun _ => true, ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun σ _ => ⟨τ, fun v hv => ?_, (hall τ List.mem_cons_self).1, by simp⟩⟩, ?_⟩
      · rw [hVS] at hv
        have := hv.2.2
        simp at this
      · rw [if_neg hk0, hVS]
        have := total_none n S w
        rwa [Nat.zero_and] at this

end Cert.Warjun
