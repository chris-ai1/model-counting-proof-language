import Meaning.Claim
/-
Weighted counts, and what an answer for one means. This is the statement to read for weights; it mentions no library.
Each literal of a shown variable has a weight, a number `re + im·i` with rational parts. The weight of a way to set the shown
variables is the product of the weights of the literals that it makes true. The weighted count is the sum of these, over the
ways that are part of a model. With all weights 1, it is the projected count.
-/
namespace Cert

/-- The number `re + im·i`. A real one has `im = 0`. -/
structure Num where
  re : Rat
  im : Rat

def Num.add (a b : Num) : Num := ⟨a.re + b.re, a.im + b.im⟩
def Num.mul (a b : Num) : Num := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

/-- The sum of `f` over all ways to set the variables `0 .. n-1`; the others are as in `σ`. -/
def sum : (n : Nat) → (f : Assignment → Num) → (σ : Assignment) → Num
  | 0, f, σ => f σ
  | n + 1, f, σ => (sum n f (upd σ n false)).add (sum n f (upd σ n true))

/-- The product of the weights of the literals that `σ` makes true, over the variables in `S` that are below `n`.
`w v true` is the weight of variable `v`, and `w v false` that of its negation. -/
def weight (w : Nat → Bool → Num) (S : List Nat) : (n : Nat) → (σ : Assignment) → Num
  | 0, _ => ⟨1, 0⟩
  | n + 1, σ => if n ∈ S then (weight w S n σ).mul (w n (σ n)) else weight w S n σ

open Classical in
/-- The weighted count: the sum of the weights of the ways to set the variables in `S` that are part of a model. -/
noncomputable def Formula.weighted (F : Formula) (S : List Nat) (w : Nat → Bool → Num) : Num :=
  sum F.size (fun σ => if F.Extends S σ then weight w S F.size σ else ⟨0, 0⟩) (fun _ => false)

/-! How they are written as data -/

/-- A number as three integers: `(re + im·i) / den`. -/
structure Frac where
  re : Int
  im : Int
  den : Int

def Frac.value (q : Frac) : Value := .list #[.int q.re, .int q.im, .int q.den]
def Frac.num (q : Frac) : Num := ⟨(q.re : Rat) / (q.den : Rat), (q.im : Rat) / (q.den : Rat)⟩

/-- The weights that a list gives: for variable `v`, at place `v`, that of the variable and that of its negation. -/
def weightOf (ws : List (Frac × Frac)) (v : Nat) (positive : Bool) : Num :=
  match ws[v]? with
  | some p => if positive then p.1.num else p.2.num
  | none => ⟨1, 0⟩

/-- A formula with the list of its shown variables, and the weights of all variables. -/
def Formula.weightedProblem (F : Formula) (S : List Nat) (ws : List (Frac × Frac)) : Value :=
  .list #[F.signed, .list (S.map fun v : Nat => .int (v + 1)).toArray, .list (ws.map fun p => .list #[p.1.value, p.2.value]).toArray]

/-- `input` is a CNF `F` with a list `S` of its variables and a pair of weights for each variable, and `answer` is the weighted count,
as three integers. No denominator is 0. Only the weights of the variables in `S` count: the reader of DIMACS gives the others 1 and
1, whatever the file says, as Ganak does. -/
def IsWeightedCount (input answer : Value) : Prop :=
  ∃ (F : Formula) (S : List Nat) (ws : List (Frac × Frac)) (a : Frac), F.InScope ∧ (∀ v ∈ S, v < F.size) ∧ ws.length = F.size ∧
    (∀ p ∈ ws, p.1.den ≠ 0 ∧ p.2.den ≠ 0) ∧ a.den ≠ 0 ∧ input = F.weightedProblem S ws ∧ answer = a.value ∧
    a.num = F.weighted S (weightOf ws)

def CountsWeighted (lib : Library) : Prop := Certifies lib IsWeightedCount

/-- A weighted problem, and a factor: a line `c MUST MULTIPLY BY`. -/
def Formula.scaledProblem (F : Formula) (S : List Nat) (ws : List (Frac × Frac)) (f : Frac) : Value :=
  .list #[F.weightedProblem S ws, f.value]

/-- `input` is a weighted problem as in `IsWeightedCount` and a factor `f` from the input, and `answer` is `f` times the weighted
count. -/
def IsScaledCount (input answer : Value) : Prop :=
  ∃ (F : Formula) (S : List Nat) (ws : List (Frac × Frac)) (f a : Frac), F.InScope ∧ (∀ v ∈ S, v < F.size) ∧ ws.length = F.size ∧
    (∀ p ∈ ws, p.1.den ≠ 0 ∧ p.2.den ≠ 0) ∧ f.den ≠ 0 ∧ a.den ≠ 0 ∧ input = F.scaledProblem S ws f ∧ answer = a.value ∧
    a.num = f.num.mul (F.weighted S (weightOf ws))

def CountsScaled (lib : Library) : Prop := Certifies lib IsScaledCount

end Cert
