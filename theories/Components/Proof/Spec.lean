import Components.Proof.Gather
import Components.Proof.Pieces
/-
What `extendBy` of `components.lib` does, as mathematics: `Extends`. Both ways to compute it, `extendDense` and `extendWords`, are
proven to do this, and all that is said about `extendBy` follows from it.
-/
namespace Cert.Components
open Cert Cert.Count Cert.Cnf

set_option linter.unusedSimpArgs false

variable {C : Calls}

def indexValue (n : Int) (cs : List (List Int)) (occ ps pl : Array Value) : Value :=
  .list #[cnfValue n cs, .list occ, .list ps, .list pl]

/-- An index of the clauses `cs`: the sets of clauses with each literal, as numbers and in pieces, and where numbers are in pieces. -/
def IndexOk (n : Nat) (cs : List (List Int)) (X : Value) : Prop :=
  ∃ occ ps pl, X = indexValue n cs occ ps pl ∧ Occ n cs occ ∧ Parts n cs ps ∧ At (n + cs.length) pl

theorem index_good {n : Nat} {cs : List (List Int)} {occ ps pl : Value} (hc : InScope n cs)
    (h1 : components.occurrences.call [cnfValue n cs] = some occ) (h2 : components.pieces.call [cnfValue n cs] = some ps)
    (h3 : components.places.call [.int ((n : Int) + cs.length)] = some pl) : IndexOk n cs (.list #[cnfValue n cs, occ, ps, pl]) := by
  obtain ⟨a, rfl, ha⟩ := occurrences_some hc h1
  obtain ⟨b, rfl, hb⟩ := pieces_some hc h2
  obtain ⟨c, rfl, hc⟩ := places_some (k := n + cs.length) (by simpa using h3)
  exact ⟨a, b, c, rfl, ha, hb, hc⟩

def extendedValue (V K k : Int) : Value := .list #[.int V, .int K, .int k]

theorem fields (n : Int) (cs : List (List Int)) (S O V : Int) (outer : List Int) (K k : Int) :
    let P := componentValue n cs S O V outer K k
    Op2.eval .get P (.int 0) = some (cnfValue n cs) ∧ Op2.eval .get P (.int 1) = some (.int S) ∧ Op2.eval .get P (.int 2) = some (.int O) ∧
      Op2.eval .get P (.int 3) = some (.int V) ∧ Op2.eval .get P (.int 4) = some (ints outer) ∧ Op2.eval .get P (.int 5) = some (.int K) ∧
      Op2.eval .get P (.int 6) = some (.int k) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The variables that a branch adds, in this order: those of the literals, of the chosen literals, and the free ones. -/
def newVars (lits chosen free : List Int) : List Nat := lits.map Int.natAbs ++ chosen.map Int.natAbs ++ free.map Int.toNat

/-- `V` with the variables `vs`, one after the other. -/
def addVars (V : Nat) (vs : List Nat) : Nat := vs.foldl (fun V v => V ||| 2 ^ v) V

/-! `addVars` -/

theorem addVars_nil (V : Nat) : addVars V [] = V := rfl

theorem addVars_append (V : Nat) (vs ws : List Nat) : addVars V (vs ++ ws) = addVars (addVars V vs) ws := by
  simp [addVars, List.foldl_append]

theorem addVars_snoc (V : Nat) (vs : List Nat) (v : Nat) : addVars V (vs ++ [v]) = addVars V vs ||| 2 ^ v := by
  simp [addVars, List.foldl_append]

theorem testBit_addVars (V : Nat) (vs : List Nat) (x : Nat) : (addVars V vs).testBit x = (V.testBit x || decide (x ∈ vs)) := by
  induction vs generalizing V with
  | nil => simp [addVars]
  | cons v vs ih =>
    show (addVars (V ||| 2 ^ v) vs).testBit x = _
    rw [ih, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases h : v = x
    · simp [h]
    · simp [h, Ne.symm h]

/-- `extendBy` gives `V'`, `K'`, `k'` for the component with `S`, `O`, `V`, `K`, `k` and the branch with `lits`, `chosen`, `free`:
the new variables are those of the branch, each once and none of them in `V`; the new clauses have a literal of the branch; and
the count doubles for each free variable in `O`. -/
structure Extends (n : Nat) (cs : List (List Int)) (S O V K : Nat) (k : Int) (lits chosen free : List Int) (V' K' : Nat) (k' : Int) :
    Prop where
  litsOk : ∀ l ∈ lits, l ≠ 0 ∧ l.natAbs ≤ n
  chosenOk : ∀ l ∈ chosen, l ≠ 0 ∧ l.natAbs ≤ n ∧ S.testBit l.natAbs = false
  freeOk : ∀ v ∈ free, 0 < v ∧ v ≤ n
  nodup : (newVars lits chosen free).Nodup
  fresh : ∀ v ∈ newVars lits chosen free, V.testBit v = false
  varsEq : V' = addVars V (newVars lits chosen free)
  clausesOk : ∃ G : Nat, K' = K ||| G ∧ ∀ i c, cs[i]? = some c → G.testBit i = true → ∃ l ∈ lits ++ chosen, l ∈ c
  countEq : k' = k * 2 ^ (free.countP fun v => O.testBit v.toNat)

end Cert.Components
