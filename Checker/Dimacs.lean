import Checker.Read
/-
Reads a DIMACS CNF as data: `[[variables, clauses], shown]`. Clauses and literals are as in the file and in its order, also
those that say nothing. `shown`: the variables of the line `c p show .. 0`, ascending and each once; all if there is none.
Strict, as this says what the question is: what could mean something else is an error.
-/
namespace Cert.Dimacs
open Parse (R)
open Read (after isDigit text number)

/-- Data never starts like this. -/
def isDimacs (b : ByteArray) : Bool :=
  let i := after Read.isSpace b 0
  if h : i < b.size then b[i] == 99 || b[i] == 112 else false

def isBlank (c : UInt8) : Bool := c == 32 || c == 9 || c == 13

/-- The words from `i` on in this line -/
partial def words (b : ByteArray) (i : Nat) (l : List String := []) : List String :=
  let i := after isBlank b i
  if h : i < b.size then
    if b[i] == 10 then l.reverse
    else
      let j := after (fun c => !isBlank c && c != 10) b i
      words b j (text b i j :: l)
  else l.reverse

def nat (s : String) : R Nat :=
  if s.utf8ByteSize > 0 && s.toList.all Char.isDigit then .ok (number s.toUTF8 0 s.utf8ByteSize 0) else .error s!"'{s}' is no number"

structure State where
  header : Option (Nat × Nat) := none
  shown : Option (List String) := none
  clauses : Array Value := #[]
  clause : Array Value := #[]

/-- A line with a `c` as its first letter. What says something about the count is not skipped, unless we know it. -/
def comment (s : State) : List String → R State
  | "c" :: "p" :: "show" :: vs => if s.shown.isSome then .error "two lines 'c p show'" else .ok { s with shown := some vs }
  | "c" :: "p" :: "weight" :: _ | "c" :: "MUST" :: "MULTIPLY" :: _ => .error "weights are not supported"
  | "c" :: "t" :: t :: _ => if ["wmc", "pwmc", "wpmc"].contains t then .error "weights are not supported" else .ok s
  | "c" :: "ind" :: _ => .error "'c ind' is not supported, use 'c p show'"
  | _ => .ok s

partial def lines (b : ByteArray) (i : Nat) (n : Nat) (s : State) : R State :=
  let i := after Read.isSpace b i
  if h : i < b.size then
    let c := b[i]
    if c == 99 then do lines b (after (· != 10) b i) n (← comment s (words b i))
    else if c == 112 then
      match s.header, words b i with
      | none, ["p", "cnf", v, m] => do
        let v ← nat v
        lines b (after (· != 10) b i) v { s with header := some (v, ← nat m) }
      | none, _ => .error "the header has to be 'p cnf VARIABLES CLAUSES'"
      | some _, _ => .error "two headers"
    else if s.header.isNone then .error "no header before the first clause"
    else
      let k := if c == 45 then i + 1 else i
      let j := after isDigit b k
      let e := after (!Read.isSpace ·) b i
      if k = j || j != e then .error s!"'{text b i e}' is no literal"
      else
        let v := number b k j 0
        if v > n then .error s!"variable {v} is larger than the header says"
        else if v = 0 then
          let ⟨h, w, cs, cl⟩ := s
          lines b j n ⟨h, w, cs.push (.list cl), #[]⟩
        else
          let ⟨h, w, cs, cl⟩ := s
          lines b j n ⟨h, w, cs, cl.push (.int (if c == 45 then -(v : Int) else v))⟩
  else .ok s

/-- Marks the variables of the line `c p show`. -/
def mark (n : Nat) (m : Array Bool) : List String → R (Array Bool)
  | ["0"] => .ok m
  | [] => .error "the line 'c p show' has to end in 0"
  | w :: ws => do
    let v ← nat w
    if v = 0 || v > n then .error s!"'c p show': there is no variable {w}"
    mark n (m.set! v true) ws

def read (b : ByteArray) : R Value := do
  let s ← lines b 0 0 {}
  let some (n, m) := s.header | .error "no header"
  if s.clause.size ≠ 0 then .error "the last clause does not end in 0"
  if s.clauses.size ≠ m then .error s!"{s.clauses.size} clauses, but the header says {m}"
  let shown ← match s.shown with
    | none => pure (Array.replicate (n + 1) true)
    | some ws => mark n (Array.replicate (n + 1) false) ws
  let shown := (Array.range (n + 1)).filterMap fun v => if v ≠ 0 && shown[v]! then some (.int v) else none
  return .list #[.list #[.int n, .list s.clauses], .list shown]

/-! Tests -/

private def same (cnf data : String) : Bool :=
  match read cnf.toUTF8, Read.data data.toUTF8 with
  | .ok a, .ok b => a == b
  | _, _ => false
private def wrong (cnf : String) : Bool := match read cnf.toUTF8 with | .error _ => true | .ok _ => false

#guard same "c hi\np cnf 3 2\n1 -2 0\n3 0\n" "[[3,[[1,-2],[3]]],[1,2,3]]"
-- Lines do not matter for clauses. Clauses that say nothing, or the same twice, stay.
#guard same "p cnf 3 4\r\n1 -1\nc in between\n 0 2 2 0\r\n0 2 2 0\nc p show 3 1 3 0" "[[3,[[1,-1],[2,2],[],[2,2]]],[1,3]]"
#guard same "c p show 0\nc t pmc\np cnf 1 0\n" "[[1,[]],[]]"
#guard wrong ""
#guard wrong "1 0\n"
#guard wrong "p cnf 2 1\n1 3 0\n"
#guard wrong "p cnf 2 1\n1 2\n"
#guard wrong "p cnf 2 2\n1 2 0\n"
#guard wrong "p cnf 2 1\np cnf 2 1\n1 2 0\n"
#guard wrong "p cnf 2 1\nx1 2 0\n"
#guard wrong "p cnf 2 1\n1 2- 0\n"
#guard wrong "p cnf 2 1\n1 0\nc p show 1 0\nc p show 2 0\n"
#guard wrong "p cnf 2 1\n1 0\nc p show 1\n"
#guard wrong "p cnf 2 1\n1 0\nc p show 1 0 2 0\n"
#guard wrong "p cnf 2 1\n1 0\nc p show 3 0\n"
#guard wrong "p cnf 2 1\n1 0\nc p weight 1 0.5 0\n"
#guard wrong "c t wmc\np cnf 2 1\n1 0\n"

end Cert.Dimacs
