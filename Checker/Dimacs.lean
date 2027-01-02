import Checker.Read
/-
Reads a DIMACS CNF as data: `[[variables, clauses], shown]`. Clauses and literals are as in the file and in its order, also
those that say nothing. `shown`: the variables of the line `c p show .. 0`, ascending and each once; all if there is none.
With weights (`c p weight LITERAL WEIGHT 0`, or `c t wmc`), it is `[[variables, clauses], shown, weights]`: for each variable
`[weight of v, weight of -v]`, and a weight is `[re, im, den]` for the number `(re + im·i) / den`, in lowest terms with `den > 0`.
In a weighted file the shown variables are those of `c p show` and those of `c p optshow`, as Ganak multiplies by the weights
of both; two lines `c p optshow` are an error there. Without weights `c p optshow` is not read. A weight of a variable that is not
shown does not count, as in Ganak, which drops it: such a variable has `[1, 1]`. So `IsWeightedCount` has the weights of the
shown variables only.
With a line `c MUST MULTIPLY BY FACTOR 0` it is `[[[variables, clauses], shown, weights], factor]`, and the count is the factor
times the weighted count. The factor is a number as a weight is, and an integer with `c t mc` or `c t pmc`. With more than one
such line the last one counts, as in Ganak.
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

/-- The number `(re + im·i) / den`. `den` is not 0. -/
structure Weight where
  re : Int
  im : Int
  den : Nat

/-- The number that the digits at the start are, how many digits these are, and what comes after them. There has to be one digit. -/
def digits (cs : List Char) : Option (Nat × Nat × List Char) :=
  let ds := cs.takeWhile Char.isDigit
  if ds.isEmpty then none else some (ds.foldl (fun n c => n * 10 + (c.toNat - 48)) 0, ds.length, cs.dropWhile Char.isDigit)

def sign : List Char → Int × List Char
  | '-' :: cs => (-1, cs)
  | '+' :: cs => (1, cs)
  | cs => (1, cs)

/-- A rational number at the start, as Ganak reads it: `-3`, `0.25`, `1/4`, `25e-2`, but not `1/4e2`.
Gives its numerator, its denominator, and what comes after it. -/
def rational (cs : List Char) : Option (Int × Nat × List Char) := do
  let (s, cs) := sign cs
  let (head, _, cs) ← digits cs
  let (num, den, cs, fraction) ← match cs with
    | '.' :: cs => do
      let (tail, len, cs) ← digits cs
      pure (head * 10 ^ len + tail, 10 ^ len, cs, false)
    | '/' :: cs => do
      let (tail, _, cs) ← digits cs
      if tail = 0 then none else pure (head, tail, cs, true)
    | cs => pure (head, 1, cs, false)
  match cs with
  | 'e' :: cs | 'E' :: cs =>
    if fraction then none
    else do
      let (t, cs) := sign cs
      let (e, _, cs) ← digits cs
      if t < 0 then pure (s * num, den * 10 ^ e, cs) else pure (s * (num * 10 ^ e : Nat), den, cs)
  | cs => pure (s * num, den, cs)

/-- A weight: a rational number `a`, or `a+bi` or `a-bi` with two of them. -/
def weight (cs : List Char) : Option Weight := do
  let (a, d, cs) ← rational cs
  match cs with
  | [] => pure ⟨a, 0, d⟩
  | c :: cs =>
    if c != '+' && c != '-' then none
    else do
      let (b, e, cs) ← rational cs
      if cs != ['i'] then none
      else pure ⟨a * e, (if c == '-' then -b else b) * d, d * e⟩

/-- The two projected weighted spellings describe the same task. Keep projection
separate from weighting so conflicting task declarations cannot silently agree. -/
inductive Task where
  | mc | pmc | wmc | pwmc
  deriving BEq

def Task.weighted : Task → Bool
  | .wmc | .pwmc => true
  | _ => false

structure State where
  header : Option (Nat × Nat) := none
  shown : Option (List String) := none
  task : Option Task := none
  /-- The lines `c p weight`: the literal and its weight. -/
  weights : List (Int × Weight) := []
  /-- The line `c MUST MULTIPLY BY`, the last one if there are more. -/
  factor : Option Weight := none
  /-- The words after `c p optshow` of each such line, the last one first. -/
  optshow : List (List String) := []
  clauses : Array Value := #[]
  clause : Array Value := #[]

def weightForm := "a weight has to be 'c p weight LITERAL WEIGHT 0'"
def factorForm := "a factor has to be 'c MUST MULTIPLY BY FACTOR 0'"

/-- A number and 0, at the end of a line. A number `a+bi` can also be three words. `form` is the error if the words are not so. -/
def weightWords (form : String) (ws : List String) : R Weight :=
  let w : Option String := match ws with
    | [w, "0"] => some w
    | [a, "+", b, "0"] => some (a ++ "+" ++ b)
    | [a, "-", b, "0"] => some (a ++ "-" ++ b)
    | _ => none
  match w with
  | none => .error form
  | some w => match weight w.toList with
    | some x => .ok x
    | none => .error s!"'{w}' is no weight"

/-- The words of a line `c p weight`, after these three: a literal, its weight, and 0. -/
def weightLine : List String → R (Int × Weight)
  | [] => .error weightForm
  | l :: ws => do
    let x ← weightWords weightForm ws
    let v ← nat (if l.startsWith "-" then (l.drop 1).toString else l)
    if v = 0 then .error "0 is no literal"
    .ok (if l.startsWith "-" then -(v : Int) else v, x)

/-- A line with a `c` as its first letter. What says something about the count is not skipped, unless we know it. -/
def comment (s : State) : List String → R State
  | "c" :: "p" :: "show" :: vs => if s.shown.isSome then .error "two lines 'c p show'" else .ok { s with shown := some vs }
  | "c" :: "p" :: "weight" :: ws => do .ok { s with weights := (← weightLine ws) :: s.weights }
  | "c" :: "p" :: "optshow" :: vs => .ok { s with optshow := vs :: s.optshow }
  | "c" :: "MUST" :: "MULTIPLY" :: "BY" :: ws => do .ok { s with factor := some (← weightWords factorForm ws) }
  | "c" :: "MUST" :: _ => .error factorForm
  | "c" :: "t" :: t :: _ =>
    let task : Option Task := match t with
      | "mc" => some .mc
      | "pmc" => some .pmc
      | "wmc" => some .wmc
      | "pwmc" | "wpmc" => some .pwmc
      | _ => none
    if task.isSome && s.task.isSome && task != s.task then .error "two lines 'c t' that say different things"
    else .ok { s with task := task <|> s.task }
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
          lines b j n { s with clauses := s.clauses.push (.list s.clause), clause := #[] }
        else
          lines b j n { s with clause := s.clause.push (.int (if c == 45 then -(v : Int) else v)) }
  else .ok s

/-- Marks the variables of the line `c p LINE`, `show` or `optshow`. -/
def mark (line : String) (n : Nat) (m : Array Bool) : List String → R (Array Bool)
  | ["0"] => .ok m
  | [] => .error s!"the line 'c p {line}' has to end in 0"
  | w :: ws => do
    let v ← nat w
    if v = 0 || v > n then .error s!"'c p {line}': there is no variable {w}"
    mark line n (m.set! v true) ws

/-- As data, in lowest terms: `[re, im, den]` with `den > 0` and no common divisor. So everyone writes a weight in the same way. -/
def Weight.value (w : Weight) : Value :=
  let g := (w.re.natAbs.gcd w.im.natAbs).gcd w.den
  .list #[.int (w.re / g), .int (w.im / g), .int (w.den / g)]

/-- The weights of `v` and `-v`. If the file has one of them, the other is 1 minus that one, as the competition and Ganak have it.
If it has none, both are 1. -/
def pair : Option Weight → Option Weight → Value
  | some p, some q => .list #[p.value, q.value]
  | some p, none => .list #[p.value, Weight.value ⟨p.den - p.re, -p.im, p.den⟩]
  | none, some q => .list #[Weight.value ⟨q.den - q.re, -q.im, q.den⟩, q.value]
  | none, none => .list #[Weight.value ⟨1, 0, 1⟩, Weight.value ⟨1, 0, 1⟩]

/-- Puts the weights at their places: that of `v` at `2v`, that of `-v` at `2v + 1`. Each literal has at most one. -/
def place (n : Nat) (got : Array (Option Weight)) : List (Int × Weight) → R (Array (Option Weight))
  | [] => .ok got
  | (l, w) :: rest => do
    let k := 2 * l.natAbs + (if l < 0 then 1 else 0)
    if l.natAbs > n then .error s!"'c p weight': there is no variable {l.natAbs}"
    if got[k]!.isSome then .error s!"two weights for the literal {l}"
    place n (got.set! k (some w)) rest

def read (b : ByteArray) : R Value := do
  let s ← lines b 0 0 {}
  let some (n, m) := s.header | .error "no header"
  if s.clause.size ≠ 0 then .error "the last clause does not end in 0"
  if s.clauses.size ≠ m then .error s!"{s.clauses.size} clauses, but the header says {m}"
  let weighted := s.task.map Task.weighted
  let plain := s.weights.isEmpty && weighted != some true && s.factor.isNone
  let marks ← match s.shown with
    | none => pure (Array.replicate (n + 1) true)
    | some ws => mark "show" n (Array.replicate (n + 1) false) ws
  -- With weights, the variables of `c p optshow` are shown too.
  let marks ← match plain, s.optshow with
    | true, _ | false, [] => pure marks
    | false, [ws] => mark "optshow" n marks ws
    | false, _ => .error "two lines 'c p optshow'"
  let shown := (Array.range (n + 1)).filterMap fun v => if v ≠ 0 && marks[v]! then some (.int v) else none
  let problem := #[.list #[.int n, .list s.clauses], .list shown]
  if plain then return .list problem
  if !s.weights.isEmpty && weighted == some false then .error "there are weights, but a line 'c t' says that there are none"
  if let some f := s.factor then
    if weighted == some false && (f.im ≠ 0 || f.re % f.den ≠ 0) then .error "with 'c t mc' or 'c t pmc', the factor has to be an integer"
  let got ← place n (Array.replicate (2 * n + 2) none) s.weights
  -- Those of variables that are not shown are dropped.
  let ws := (Array.range n).map fun v => if marks[v + 1]! then pair got[2 * v + 2]! got[2 * v + 3]! else pair none none
  let p := Value.list (problem.push (.list ws))
  match s.factor with
  | none => return p
  | some f => return .list #[p, f.value]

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
-- Weights: decimals, fractions, exponents, complex numbers. One weight of a variable: the other is 1 minus it. None: both are 1.
#guard same "c t wmc\np cnf 3 1\n1 0\nc p weight 1 0.25 0\nc p weight -1 3/4 0\nc p weight -2 -5e-1 0\n"
  "[[3,[[1]]],[1,2,3],[[[1,0,4],[3,0,4]],[[3,0,2],[-1,0,2]],[[1,0,1],[1,0,1]]]]"
#guard same "p cnf 2 0\nc p weight 1 1/2+4i 0\nc p weight 2 3 - 2.5i 0\nc p weight -2 12E1 0\nc p show 2 1 0\n"
  "[[2,[]],[1,2],[[[1,8,2],[1,-8,2]],[[6,-5,2],[120,0,1]]]]"
#guard same "c t pwmc\np cnf 1 0\n" "[[1,[]],[1],[[[1,0,1],[1,0,1]]]]"
#guard wrong "c t mc\np cnf 2 1\n1 0\nc p weight 1 0.5 0\n"
#guard wrong "c t mc\nc t pmc\np cnf 1 0\n"
#guard wrong "c t wmc\nc t pwmc\np cnf 1 0\n"
#guard same "c t pwmc\nc t wpmc\np cnf 0 0\n" "[[0,[]],[],[]]"
#guard wrong "c t mc\nc t wmc\np cnf 2 1\n1 0\n"
#guard wrong "p cnf 2 1\n1 0\nc p weight 1 0.5 0\nc p weight 1 0.5 0\n"
#guard wrong "p cnf 2 1\n1 0\nc p weight 3 0.5 0\n"
#guard wrong "p cnf 2 1\n1 0\nc p weight 0 0.5 0\n"
#guard wrong "p cnf 2 1\n1 0\nc p weight 1 0.5\n"
#guard wrong "p cnf 2 1\n1 0\nc p weight 1 0.5 1\n"
#guard wrong "p cnf 2 1\n1 0\nc p weight 1 1/0 0\n"
#guard wrong "p cnf 2 1\n1 0\nc p weight 1 1/2e3 0\n"
#guard wrong "p cnf 2 1\n1 0\nc p weight 1 .5 0\n"
#guard wrong "p cnf 2 1\n1 0\nc p weight 1 4 3 0\n"
#guard wrong "p cnf 2 1\n1 0\nc p weight 1 4i 0\n"
#guard wrong "p cnf 2 1\n1 0\nc p weight 1 1+2 0\n"
#guard wrong "p cnf 2 1\n1 0\nc p weight 1 x 0\n"
-- A weight of a hidden variable does not count: 1 and 1. Two for one literal are still wrong.
#guard same "p cnf 2 1\n1 0\nc p weight 2 0.5 0\nc p weight -1 3 0\nc p show 1 0\n"
  "[[2,[[1]]],[1],[[[-2,0,1],[3,0,1]],[[1,0,1],[1,0,1]]]]"
#guard same "c t pwmc\np cnf 2 0\nc p weight 2 0.5 0\nc p show 1 0\n" "[[2,[]],[1],[[[1,0,1],[1,0,1]],[[1,0,1],[1,0,1]]]]"
#guard wrong "p cnf 2 1\n1 0\nc p weight 2 0.5 0\nc p weight 2 0.5 0\nc p show 1 0\n"
#guard wrong "p cnf 2 1\n1 0\nc p weight 3 0.5 0\nc p show 1 0\n"
-- A factor: also without weights, also zero, negative or complex. The last line counts.
#guard same "p cnf 2 1\n1 0\nc MUST MULTIPLY BY 2 0\n" "[[[2,[[1]]],[1,2],[[[1,0,1],[1,0,1]],[[1,0,1],[1,0,1]]]],[2,0,1]]"
#guard same "c t pwmc\np cnf 1 0\nc p weight 1 1/4 0\nc MUST MULTIPLY BY -0.50 0\nc p show 1 0\n"
  "[[[1,[]],[1],[[[1,0,4],[3,0,4]]]],[-1,0,2]]"
#guard same "c t wmc\np cnf 1 0\nc MUST MULTIPLY BY 0 0\n" "[[[1,[]],[1],[[[1,0,1],[1,0,1]]]],[0,0,1]]"
#guard same "c t wmc\np cnf 1 0\nc MUST MULTIPLY BY 1/2 + -3i 0\n" "[[[1,[]],[1],[[[1,0,1],[1,0,1]]]],[1,-6,2]]"
#guard same "c MUST MULTIPLY BY 3 0\nc t wmc\np cnf 1 0\nc MUST MULTIPLY BY 5 0\n" "[[[1,[]],[1],[[[1,0,1],[1,0,1]]]],[5,0,1]]"
#guard same "c t mc\np cnf 1 0\nc MUST MULTIPLY BY 1 0\n" "[[[1,[]],[1],[[[1,0,1],[1,0,1]]]],[1,0,1]]"
#guard wrong "p cnf 2 1\n1 0\nc MUST MULTIPLY BY 2\n"
#guard wrong "p cnf 2 1\n1 0\nc MUST MULTIPLY BY x 0\n"
#guard wrong "p cnf 2 1\n1 0\nc MUST MULTIPLY BY 1/0 0\n"
#guard wrong "p cnf 2 1\n1 0\nc MUST MULTIPLY 2 0\n"
#guard wrong "p cnf 2 1\n1 0\nc MUST multiply BY 2 0\n"
-- Without weights, the factor is an integer.
#guard same "c t pmc\np cnf 1 0\nc MUST MULTIPLY BY 6/3 0\n" "[[[1,[]],[1],[[[1,0,1],[1,0,1]]]],[2,0,1]]"
#guard wrong "c t mc\np cnf 1 0\nc MUST MULTIPLY BY 1/2 0\n"
#guard wrong "c t pmc\np cnf 1 0\nc MUST MULTIPLY BY 0.5 0\n"
#guard wrong "c t mc\np cnf 1 0\nc MUST MULTIPLY BY 2+1i 0\n"
-- 'c p optshow' says nothing about a count without weights: it is not read, also if there are two or it is not well formed.
#guard same "p cnf 2 2\n1 -2 0\n-1 2 0\nc p show 1 0\nc p optshow 1 2 0\n" "[[2,[[1,-2],[-1,2]]],[1]]"
#guard same "c t pmc\np cnf 2 0\nc p show 1 0\nc p optshow 2 0\nc p optshow 3\n" "[[2,[]],[1]]"
-- With weights its variables are shown too: Ganak multiplies by their weights, here 0.5 and 0.5 for 2, and prints 1.
#guard same "c t pwmc\np cnf 2 2\n1 -2 0\n-1 2 0\nc p show 1 0\nc p optshow 1 2 0\nc p weight 2 0.5 0\n"
  "[[2,[[1,-2],[-1,2]]],[1,2],[[[1,0,1],[1,0,1]],[[1,0,2],[1,0,2]]]]"
-- Before 'c p show', in it too, without it (then all are shown), with a factor and no 'c t'. The weight of 3 still does not count.
#guard same "c t wmc\np cnf 3 0\nc p optshow 2 1 2 0\nc p show 1 0\nc p weight 2 0.5 0\nc p weight 3 0.5 0\n"
  "[[3,[]],[1,2],[[[1,0,1],[1,0,1]],[[1,0,2],[1,0,2]],[[1,0,1],[1,0,1]]]]"
#guard same "c t pwmc\np cnf 2 0\nc p optshow 1 0\nc p weight 2 0.5 0\n" "[[2,[]],[1,2],[[[1,0,1],[1,0,1]],[[1,0,2],[1,0,2]]]]"
#guard same "p cnf 2 0\nc p show 1 0\nc p optshow 1 2 0\nc MUST MULTIPLY BY 2 0\n"
  "[[[2,[]],[1,2],[[[1,0,1],[1,0,1]],[[1,0,1],[1,0,1]]]],[2,0,1]]"
#guard same "c t pwmc\np cnf 2 0\nc p show 1 0\nc p optshow 0\nc p weight 2 0.5 0\n" "[[2,[]],[1],[[[1,0,1],[1,0,1]],[[1,0,1],[1,0,1]]]]"
-- Two lines (Ganak takes the last one), one without 0, one with a variable that is not there.
#guard wrong "c t pwmc\np cnf 2 0\nc p show 1 0\nc p optshow 1 2 0\nc p optshow 1 0\n"
#guard wrong "c t pwmc\np cnf 2 0\nc p show 1 0\nc p optshow 1 2\n"
#guard wrong "c t pwmc\np cnf 2 0\nc p show 1 0\nc p optshow 1 3 0\n"

end Cert.Dimacs
