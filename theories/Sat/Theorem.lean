import Sat.Proof.Admitted
import Meaning.Claim
/-
From assignments with the variables 1, 2, .. to those of `Model.lean`, with 0, 1, ..
-/
namespace Cert.Sat
open Cert Cert.Parts

def up (σ : Assignment) : Assignment := fun v => σ (v - 1)
def down (σ : Assignment) : Assignment := fun v => σ (v + 1)

theorem lit_up {σ : Assignment} {l : Int} (h : l ≠ 0) : lit (up σ) l = (toLit l).holds σ := by
  unfold lit toLit Lit.holds up
  by_cases h1 : l < 0
  · rw [ite_eq_left h1, decide_eq_false (by omega)]; cases σ (l.natAbs - 1) <;> rfl
  · rw [ite_eq_right h1, decide_eq_true (by omega)]; cases σ (l.natAbs - 1) <;> rfl

theorem lit_down {σ : Assignment} {l : Int} (h : l ≠ 0) : (toLit l).holds (down σ) = lit σ l := by
  rw [← lit_up h]
  exact lit_agree (by unfold up down; congr 1; omega)

theorem cnf_up {n : Nat} {cs : List (List Int)} (hc : InScope n cs) (σ : Assignment) : cnf (up σ) cs = (toFormula n cs).holds σ := by
  apply Bool.eq_iff_iff.mpr
  simp only [cnf, clause, Formula.holds, toFormula, Cert.clauseHolds, List.all_map, List.all_eq_true, Function.comp, List.any_map,
    List.any_eq_true]
  refine forall_congr' fun c => forall_congr' fun hm => exists_congr fun l => and_congr_right fun hl => ?_
  rw [lit_up (hc c hm l hl).1]

theorem certified : DecidesModels _root_.sat.lib Formula.signed := by
  intro cmds last input answer h
  obtain ⟨n, cs, b, m, hc, hr, e⟩ := (solved_iff rfl).mp (check_sound admitted h)
  cases e
  refine ⟨_, toFormula_scope hc, (toFormula_signed hc).symm, ?_⟩
  cases b with
  | true =>
    obtain ⟨⟨hm, σ, hσ⟩, hall⟩ := hr
    have e : ints m = signedClause (m.map toLit) := by
      simp only [signedClause, ints, List.map_map]
      congr 2
      exact List.map_congr_left fun l hl => (congrArg Value.int (toLit_signed (hm l hl).1)).symm
    refine .inl ⟨m.map toLit, by rw [← e]; rfl, ⟨down σ, fun l hl => ?_⟩, fun τ hτ => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
      rw [lit_down (hm k hk).1]; exact hσ k hk
    · rw [← cnf_up hc]
      refine hall _ fun l hl => ?_
      rw [lit_up (hm l hl).1]; exact hτ _ (List.mem_map_of_mem hl)
  | false =>
    obtain ⟨rfl, hn⟩ := hr
    refine .inr ⟨rfl, fun σ => ?_⟩
    rw [← cnf_up hc]
    exact Bool.eq_false_iff.mpr fun h => hn ⟨_, h⟩

/-- info: 'Cert.Sat.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms certified

def proven : Proven := ⟨_, IsDecided Formula.signed, certified⟩

end Cert.Sat
