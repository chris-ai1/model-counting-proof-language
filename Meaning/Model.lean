import Checker.Lang
/-
CNFs and their counts as mathematics, for the proofs. The proof of `count` shows that the definitions in `count.lib` say the same.
-/
namespace Cert

/-- Says which variables are true. -/
abbrev Assignment := Nat → Bool

def upd (σ : Assignment) (x : Nat) (b : Bool) : Assignment := fun y => if y = x then b else σ y

structure Lit where
  var : Nat
  positive : Bool
deriving DecidableEq

/-- A CNF over the variables `0 .. size-1`. -/
structure Formula where
  size : Nat
  clauses : List (List Lit)

def Lit.holds (σ : Assignment) (l : Lit) : Bool := σ l.var == l.positive
def clauseHolds (σ : Assignment) (c : List Lit) : Bool := c.any (·.holds σ)
def Formula.holds (F : Formula) (σ : Assignment) : Bool := F.clauses.all (clauseHolds σ)
def Formula.InScope (F : Formula) : Prop := ∀ c ∈ F.clauses, ∀ l ∈ c, l.var < F.size

/-- The number of ways to set the variables `0 .. n-1` that make `f` true; the others are as in `σ`. -/
def count : (n : Nat) → (f : Assignment → Bool) → (σ : Assignment) → Nat
  | 0, f, σ => if f σ then 1 else 0
  | n + 1, f, σ => count n f (upd σ n false) + count n f (upd σ n true)

def Formula.count (F : Formula) : Nat := Cert.count F.size F.holds (fun _ => false)

/-- Is the assignment, on the variables in `S`, part of a model? All other variables are false, so that each way to set those in `S`
is one assignment. -/
def Formula.Extends (F : Formula) (S : List Nat) (σ : Assignment) : Prop :=
  (∀ v, v ∉ S → σ v = false) ∧ ∃ τ, (∀ v ∈ S, τ v = σ v) ∧ F.holds τ = true

open Classical in
/-- The projected count: the number of ways to set the variables in `S` that are part of a model. -/
noncomputable def Formula.projected (F : Formula) (S : List Nat) : Nat :=
  Cert.count F.size (fun σ => decide (F.Extends S σ)) (fun _ => false)

/-! How they are written as data -/

def Lit.value (l : Lit) : Value := .list #[.int l.var, .bool l.positive]
def clauseValue (c : List Lit) : Value := .list (c.map Lit.value).toArray
def clausesValue (cs : List (List Lit)) : Value := .list (cs.map clauseValue).toArray
def Formula.value (F : Formula) : Value := .list #[.int F.size, clausesValue F.clauses]

/-! The same with signed numbers for the literals, as in DIMACS: variable `v` is `v+1`, and its negation `-(v+1)`. -/

def Lit.signed (l : Lit) : Int := if l.positive then l.var + 1 else -(l.var + 1)
def signedClause (c : List Lit) : Value := .list (c.map fun l => .int l.signed).toArray
def Formula.signed (F : Formula) : Value := .list #[.int F.size, .list (F.clauses.map signedClause).toArray]

/-- A formula with the list of its shown variables -/
def Formula.problem (F : Formula) (S : List Nat) : Value := .list #[F.signed, .list (S.map fun v : Nat => .int (v + 1)).toArray]

end Cert
