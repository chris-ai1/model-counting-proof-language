import Meaning.Model
import Checker.Stream
/- What an answer means. This is the statement to read; it mentions no library. -/
namespace Cert

/-- `input` is the CNF `F` as `write` writes it, all its variables are in scope, and `answer` is its number of models. -/
def IsCount (write : Formula → Value) (input answer : Value) : Prop :=
  ∃ F : Formula, F.InScope ∧ input = write F ∧ answer = .int F.count

/-- Every certificate that `check` accepts for `lib` gives the count of its input. -/
def CountsModels (lib : Library) (write : Formula → Value) : Prop :=
  ∀ {cmds last input answer}, check lib cmds last input = some answer → IsCount write input answer

/-- A library with its proof. `write`: how its inputs are written -/
structure Proven where
  lib : Library
  write : Formula → Value
  correct : CountsModels lib write

theorem Proven.sound (p : Proven) {input answer} (h : Accepted p.lib input answer) : IsCount p.write input answer := by
  obtain ⟨cs, last, h⟩ := h
  exact p.correct h

end Cert
