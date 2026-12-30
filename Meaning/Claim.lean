import Meaning.Model
import Checker.Stream
/- What an answer means. This is the statement to read; it mentions no library. -/
namespace Cert

/-- `input` is the CNF `F` as `write` writes it, all its variables are in scope, and `answer` is its number of models. -/
def IsCount (write : Formula → Value) (input answer : Value) : Prop :=
  ∃ F : Formula, F.InScope ∧ input = write F ∧ answer = .int F.count

/-- `[true, [..]]`: `F` has a model, and all assignments that make these literals true are models; there is one.
`[false, []]`: `F` has no model. -/
def IsDecided (write : Formula → Value) (input answer : Value) : Prop :=
  ∃ F : Formula, F.InScope ∧ input = write F ∧
    ((∃ m : List Lit, answer = .list #[.bool true, signedClause m] ∧ (∃ σ, ∀ l ∈ m, l.holds σ = true) ∧
        ∀ σ, (∀ l ∈ m, l.holds σ = true) → F.holds σ = true) ∨
      (answer = .list #[.bool false, .list #[]] ∧ ∀ σ, F.holds σ = false))

/-- What `check` accepts for `lib` is as `claim` says. -/
def Certifies (lib : Library) (claim : (input answer : Value) → Prop) : Prop :=
  ∀ {cmds last input answer}, check lib cmds last input = some answer → claim input answer

def CountsModels (lib : Library) (write : Formula → Value) : Prop := Certifies lib (IsCount write)
def DecidesModels (lib : Library) (write : Formula → Value) : Prop := Certifies lib (IsDecided write)

/-- A library with its proof -/
structure Proven where
  lib : Library
  claim : (input answer : Value) → Prop
  correct : Certifies lib claim

theorem Proven.sound (p : Proven) {input answer} (h : Accepted p.lib input answer) : p.claim input answer := by
  obtain ⟨cs, last, h⟩ := h
  exact p.correct h

end Cert
