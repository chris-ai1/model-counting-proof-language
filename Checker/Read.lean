import Checker.Parse
/-
Reads data and the lines of a certificate, straight from their bytes. Every loop is a loop: long lists need no stack.
-/
namespace Cert.Read
open Parse (R)

def isDigit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57
def isWord (c : UInt8) : Bool := isDigit c || (97 ≤ c && c ≤ 122) || (65 ≤ c && c ≤ 90) || c == 95
def isSpace (c : UInt8) : Bool := c == 32 || c == 9 || c == 10 || c == 13

/-- The first place from `i` on where `p` does not hold. -/
@[specialize] partial def after (p : UInt8 → Bool) (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then if p b[i] then after p b (i + 1) else i else i

/-- After spaces and comments -/
partial def skip (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then
    if isSpace b[i] then skip b (i + 1)
    else if b[i] == 35 then skip b (after (· != 10) b i)
    else i
  else i

/-- The digits from `i` to `j`, after the number `n` -/
partial def number (b : ByteArray) (i j n : Nat) : Nat :=
  if h : i < b.size then if i < j then number b (i + 1) j (n * 10 + (b[i].toNat - 48)) else n else n

def text (b : ByteArray) (i j : Nat) : String := (String.fromUTF8? (b.extract i j)).getD "?"

def unexpected {α} (b : ByteArray) (i : Nat) : R α :=
  if i < b.size then
    let j := after isWord b i
    .error s!"unexpected '{if i < j then text b i j else text b i (i + 1)}'"
  else .error "unexpected end"

/-- What can come next: an element or `]`, an element, or `,` or `]`. -/
inductive Want where | first | item | sep

/-- Data. `cur`: the elements of the innermost open list. `open'`: those of the lists around it; at the end of these is an
empty one, for the data itself. -/
partial def value (b : ByteArray) (i : Nat) (open' : List (Array Value)) (cur : Array Value) (w : Want) : R (Value × Nat) :=
  let i := skip b i
  if h : i < b.size then
    let c := b[i]
    match w with
    | .sep =>
      if c == 44 then value b (i + 1) open' cur .item
      else if c == 93 then close i open' cur
      else unexpected b i
    | .first => if c == 93 then close i open' cur else element i c open' cur
    | .item => element i c open' cur
  else unexpected b i
where
  @[inline] put (v : Value) (j : Nat) (open' : List (Array Value)) (cur : Array Value) : R (Value × Nat) :=
    match open' with
    | [] => .ok (v, j)
    | _ => value b j open' (cur.push v) .sep
  @[inline] close (i : Nat) (open' : List (Array Value)) (cur : Array Value) : R (Value × Nat) :=
    match open' with
    | p :: rest => put (.list cur) (i + 1) rest p
    | [] => unexpected b i
  @[inline] element (i : Nat) (c : UInt8) (open' : List (Array Value)) (cur : Array Value) : R (Value × Nat) :=
    if c == 91 then value b (i + 1) (cur :: open') #[] .first
    else
      let neg := c == 45
      let k := if neg then i + 1 else i
      let j := after isDigit b k
      if k < j then
        let n := number b k j 0
        put (.int (if neg then -(n : Int) else n)) j open' cur
      else
        let j := after isWord b i
        match text b i j with
        | "true" => put (.bool true) j open' cur
        | "false" => put (.bool false) j open' cur
        | _ => unexpected b i

/-- A file with one value -/
def data (b : ByteArray) : R Value := do
  let (v, i) ← value b 0 [] #[] .item
  if skip b i < b.size then unexpected b (skip b i)
  return v

/-! The lines of a certificate. The state is the place in the line. -/

abbrev P := ReaderT ByteArray (StateT Nat R)

def fail {α} : P α := do unexpected (← read) (← get)
/-- Goes to the next token. Is there one? -/
def more : P Bool := do
  let b ← read
  modify (skip b)
  return (← get) < b.size
def word : P String := do
  discard more
  let b ← read
  let i ← get
  let j := after isWord b i
  if i = j then fail
  set j
  return text b i j
def expect (s : String) : P Unit := do
  discard more
  let b ← read
  let i ← get
  if text b i (i + s.utf8ByteSize) != s then fail
  set (i + s.utf8ByteSize)
def address : P Nat := do
  discard more
  let b ← read
  let i ← get
  let j := after isDigit b i
  if i = j || after isWord b j != j then fail
  set j
  return number b i j 0
partial def addresses (l : Array Nat := #[]) : P (List Nat) := do
  if ← more then addresses (l.push (← address)) else return l.toList

partial def type (n : Parse.Names) : P Ty := do
  match ← word with
  | "int" => return .int
  | "bool" => return .bool
  | "list" => expect "("; let t ← type n; expect ")"; return .list t
  | t => match n.records.lookup t with
    | some (_, t) => return t
    | none => throw s!"unknown type '{t}'"

inductive Line where
  | empty
  | library (name : String)
  | cmds (l : List Cmd)
  | finish (last : Nat)

/-- `k`: the next address -/
def line (n : Parse.Names) (k : Nat) : P Line := do
  if !(← more) then return .empty
  let start ← get
  let l ← match ← word with
    | "library" => pure (.library (← word))
    | "finish" => pure (.finish (← address))
    | "delete" => pure (.cmds ((← addresses).map .delete))
    | _ =>
      set start
      let a ← address
      expect ":="
      let c ← match ← word with
        | "literal" =>
          let t ← type n
          let (v, i) ← value (← read) (← get) [] #[] .item
          set i
          pure (Cmd.literal t v)
        | x =>
          let some (f, _) := n.fn? x | throw s!"unknown function '{x}'"
          pure (.call f (← addresses))
      if a ≠ k then throw s!"the next address is {k}"
      pure (.cmds [c])
  if ← more then fail
  return l

end Cert.Read
