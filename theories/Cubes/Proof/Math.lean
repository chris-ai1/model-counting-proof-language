import Cover.Proof.Math
/-
Witnesses that are guarded by cubes, as mathematics.
-/
namespace Cert.Cubes
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Arjun

/-- The cube has a witness: literals of hidden variables that, with the cube, make each clause true. -/
def Good (cs : List (List Int)) (S : Nat) (c : List Int) : Prop :=
  (∀ l ∈ c, S.testBit l.natAbs = true) ∧
  ∃ w : List Int, (∀ l ∈ w, S.testBit l.natAbs = false ∧ (l ≠ 0 → -l ∉ w)) ∧ ∀ d ∈ cs, ∃ l ∈ d, l ∈ w ∨ l ∈ c

/-- Where the cube is true, the witness gives a model with the same shown variables. -/
theorem good_model {cs : List (List Int)} {n S : Nat} {c : List Int} (hc : InScope n cs) (hg : Good cs S c) (τ : Assignment)
    (hτ : ∀ l ∈ c, lit τ l = true) : ∃ μ, cnf μ cs = true ∧ ∀ v, S.testBit v = true → μ v = τ v := by
  obtain ⟨hshown, w, hw, hall⟩ := hg
  refine ⟨fun v => if S.testBit v then τ v else decide ((v : Int) ∈ w), List.all_eq_true.mpr fun d hd => ?_, fun v hv => by simp [hv]⟩
  obtain ⟨l, hl, hcase⟩ := hall d hd
  have hl0 : l ≠ 0 := (hc _ hd l hl).1
  refine List.any_eq_true.mpr ⟨l, hl, ?_⟩
  rcases hcase with hlw | hlc
  · obtain ⟨hS, hno⟩ := hw l hlw
    have hno := hno hl0
    by_cases hn : l < 0
    · have e : (l.natAbs : Int) = -l := by omega
      simp only [lit, hn, hS, e, ↓reduceIte, Bool.false_eq_true]
      simp [hno]
    · have e : (l.natAbs : Int) = l := by omega
      simp only [lit, hn, hS, e, ↓reduceIte, Bool.false_eq_true]
      simp [hlw]
  · exact (lit_agree (by simp [hshown l hlc])).trans (hτ l hlc)

/-- The clauses `qs`, and 'not in this cube' for each cube, have no model. So each model of `qs` is in a cube, and its witness gives
a model of `cs` with the same shown variables. -/
theorem cubes_core {cs qs : List (List Int)} {n S : Nat} {cubes : List (List Int)} (hc : InScope n cs) (hS : Within n S)
    (hg : ∀ c ∈ cubes, Good cs S c) (hu : ∀ ρ, cnf ρ (qs ++ cubes.map (·.map (- ·))) = false)
    (τ : Assignment) (hτ : cnf τ qs = true) : ∃ μ, cnf μ cs = true ∧ ∀ v, S.testBit v = true → μ v = τ v := by
  classical
  by_cases h : ∃ c ∈ cubes, ∀ l ∈ c, lit τ l = true
  · obtain ⟨c, hcm, hl⟩ := h
    exact good_model hc (hg c hcm) τ hl
  · exfalso
    have hq : qs.all (clause τ) = true := hτ
    have : cnf τ (qs ++ cubes.map (·.map (- ·))) = true := by
      show (qs ++ cubes.map (·.map (- ·))).all (clause τ) = true
      rw [List.all_append, hq, Bool.true_and]
      refine List.all_eq_true.mpr fun d hd => ?_
      obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hd
      have : ∃ l ∈ c, lit τ l = false := by
        refine Classical.byContradiction fun hno => h ⟨c, hcm, fun l hl => ?_⟩
        cases e : lit τ l with
        | true => rfl
        | false => exact absurd ⟨l, hl, e⟩ hno
      obtain ⟨l, hl, e⟩ := this
      have hl0 : l ≠ 0 := by
        intro e0
        have := (hS _ ((hg c hcm).1 l hl)).1
        rw [e0] at this
        simp at this
      exact List.any_eq_true.mpr ⟨-l, List.mem_map.mpr ⟨l, hl, rfl⟩, by rw [lit_neg hl0, e]; rfl⟩
    rw [hu τ] at this
    cases this

end Cert.Cubes
