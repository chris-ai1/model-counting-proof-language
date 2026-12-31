import Meaning.Model
import Checker.Stream
/- What an answer means. This is the statement to read; it mentions no library. -/
namespace Cert

/-- `input` is the CNF `F` as `write` writes it, all its variables are in scope, and `answer` is its number of models. -/
def IsCount (write : Formula → Value) (input answer : Value) : Prop :=
  ∃ F : Formula, F.InScope ∧ input = write F ∧ answer = .int F.count

/-- `input` is a CNF `F` with a list `S` of its variables, and `answer` is the number of ways to set those in `S` that are part of a
model. -/
def IsProjectedCount (input answer : Value) : Prop :=
  ∃ (F : Formula) (S : List Nat), F.InScope ∧ (∀ v ∈ S, v < F.size) ∧ input = F.problem S ∧ answer = .int (F.projected S)

/-- `input` is a CNF `F` with a list `S` of its variables, and `answer` is another one, `G` with `T`, and a number `k`. The first has
`2 ^ k` times as many ways to set the variables in the list as the second. -/
def IsReduction (input answer : Value) : Prop :=
  ∃ (F : Formula) (S : List Nat) (G : Formula) (T : List Nat) (k : Nat), F.InScope ∧ (∀ v ∈ S, v < F.size) ∧ G.InScope ∧
    (∀ v ∈ T, v < G.size) ∧ input = F.problem S ∧ answer = .list #[G.problem T, .int k] ∧ F.projected S = 2 ^ k * G.projected T

/-- `[true, [..]]`: `F` has a model, and all assignments that make these literals true are models; there is one.
`[false, []]`: `F` has no model. -/
def IsDecided (write : Formula → Value) (input answer : Value) : Prop :=
  ∃ F : Formula, F.InScope ∧ input = write F ∧
    ((∃ m : List Lit, answer = .list #[.bool true, signedClause m] ∧ (∃ σ, ∀ l ∈ m, l.holds σ = true) ∧
        ∀ σ, (∀ l ∈ m, l.holds σ = true) → F.holds σ = true) ∨
      (answer = .list #[.bool false, .list #[]] ∧ ∀ σ, F.holds σ = false))

/-- What `check` accepts for `lib` is as `claim` says. -/
def Certifies (lib : Library) (claim : (input answer : Value) → Prop) : Prop :=
  ∀ {cmds input answer}, check lib cmds input = some answer → claim input answer

def CountsModels (lib : Library) (write : Formula → Value) : Prop := Certifies lib (IsCount write)
def CountsProjected (lib : Library) : Prop := Certifies lib IsProjectedCount
def Simplifies (lib : Library) : Prop := Certifies lib IsReduction
def DecidesModels (lib : Library) (write : Formula → Value) : Prop := Certifies lib (IsDecided write)

/-- A library with its proof -/
structure Proven where
  lib : Library
  claim : (input answer : Value) → Prop
  correct : Certifies lib claim

theorem Proven.sound (p : Proven) {input answer} (h : Accepted p.lib input answer) : p.claim input answer := by
  obtain ⟨cs, h⟩ := h
  exact p.correct h

end Cert
