import Cert.Count.Proof
import Cert.Clauses.Proof
import Cert.Parts.Final
import Cert.Arjun.Proof
import Cert.Stream
/-
The libraries whose certificates `check` accepts as proven, and what that means.
-/
namespace Cert

/-- An accepted certificate gives the input's count, and the input is a CNF, written as `write` says. -/
def CountsModels (lib : Library) (write : Formula → Value) : Prop :=
  ∀ {cmds last input answer}, check lib cmds last input = some answer →
    ∃ F : Formula, F.InScope ∧ input = write F ∧ answer = .int F.count

theorem count_correct : CountsModels _root_.count.lib Formula.value := by
  intro cmds last input answer h
  obtain ⟨F, hF, e⟩ := (Count.counted_iff rfl).mp (check_sound Count.admitted h)
  cases e
  exact ⟨F, hF, rfl, rfl⟩

theorem clauses_correct : CountsModels _root_.clauses.lib Formula.value := by
  intro cmds last input answer h
  obtain ⟨F, hF, e⟩ := (Count.counted_iff rfl).mp (check_sound Clauses.admitted h)
  cases e
  exact ⟨F, hF, rfl, rfl⟩

theorem parts_correct : CountsModels _root_.parts.lib Formula.signed := by
  intro cmds last input answer h
  obtain ⟨n, cs, hc, e⟩ := (Parts.counted_iff rfl).mp (check_sound Parts.admitted h)
  cases e
  exact ⟨_, Parts.toFormula_scope hc, (Parts.toFormula_signed hc).symm, by rw [Parts.table_count hc]⟩

theorem arjun_correct : CountsModels _root_.arjun.lib Formula.signed := by
  intro cmds last input answer h
  obtain ⟨n, cs, hc, e⟩ := (Parts.counted_iff rfl).mp (check_sound Arjun.admitted h)
  cases e
  exact ⟨_, Parts.toFormula_scope hc, (Parts.toFormula_signed hc).symm, by rw [Parts.table_count hc]⟩

structure Proven where
  lib : Library
  write : Formula → Value
  correct : CountsModels lib write

def proven : List Proven := [⟨_, _, count_correct⟩, ⟨_, _, clauses_correct⟩, ⟨_, _, parts_correct⟩, ⟨_, _, arjun_correct⟩]

/-- The input is a CNF, as one of the libraries writes it, and the answer is its count. -/
def IsCount (input answer : Value) : Prop :=
  ∃ p ∈ proven, ∃ F : Formula, F.InScope ∧ input = p.write F ∧ answer = .int F.count

theorem accepted_count {lib : Library} (h : proven.any (·.lib = lib) = true) {input answer} (ha : Accepted lib input answer) :
    IsCount input answer := by
  obtain ⟨p, hp, e⟩ := List.any_eq_true.mp h
  cases of_decide_eq_true e
  obtain ⟨cs, last, ha⟩ := ha
  exact ⟨p, hp, p.correct ha⟩

end Cert
