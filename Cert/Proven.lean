import Cert.Count.Proof
import Cert.Clauses.Proof
/-
The libraries whose certificates `check` accepts as proven, and what that means.
-/
namespace Cert

/-- An accepted certificate gives the input's count, and the input is a CNF. -/
def CountsModels (lib : Library) : Prop :=
  ∀ {cmds last input answer}, check lib cmds last input = some answer →
    ∃ F : Formula, F.InScope ∧ input = F.value ∧ answer = .int F.count

theorem count_correct : CountsModels _root_.count.lib := by
  intro cmds last input answer h
  obtain ⟨F, hF, e⟩ := (Count.counted_iff rfl).mp (check_sound Count.admitted h)
  cases e
  exact ⟨F, hF, rfl, rfl⟩

theorem clauses_correct : CountsModels _root_.clauses.lib := by
  intro cmds last input answer h
  obtain ⟨F, hF, e⟩ := (Count.counted_iff rfl).mp (check_sound Clauses.admitted h)
  cases e
  exact ⟨F, hF, rfl, rfl⟩

structure Proven where
  lib : Library
  correct : CountsModels lib

def proven : List Proven := [⟨_, count_correct⟩, ⟨_, clauses_correct⟩]

end Cert
