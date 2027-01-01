import Checker.Parse
import Std.Data.HashMap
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

/-! The lines of a certificate -/

/-- The end of a number. It may not go on as a word. -/
@[inline] def numberEnd (b : ByteArray) (i : Nat) : R Nat :=
  let j := after isDigit b i
  if i = j || (if h : j < b.size then isWord b[j] else false) then unexpected b i else .ok j

/-- An address, before that of line `k`: its number, or `-n` for the `n`-th last one. That one is not needed after this line, so it is
also deleted. -/
@[inline] def address (b : ByteArray) (i k : Nat) (gone : List Nat) : R (Nat × List Nat × Nat) := do
  if (if h : i < b.size then b[i] == 45 else false) then
    let j ← numberEnd b (i + 1)
    let n := number b (i + 1) j 0
    if n = 0 || k < n then .error s!"there is no entry {text b i j}" else return (k - n, (k - n) :: gone, j)
  else
    let j ← numberEnd b i
    return (number b i j 0, gone, j)

/-- The arguments of a call. `gone`: the addresses that are deleted after it -/
partial def arguments (b : ByteArray) (i k : Nat) (args : List Arg) (gone : List Nat) : R (List Arg × List Nat) :=
  let i := skip b i
  if h : i < b.size then
    let c := b[i]
    if c == 61 then do
      let (v, j) ← value b (i + 1) [] #[] .item
      match v with
      | .int _ =>
        if (if h : j < b.size then isWord b[j] else false) then unexpected b j
        else arguments b j k (.data v :: args) gone
      | _ => .error "expected an integer after '='"
    else if c == 91 || c == 116 || c == 102 then match value b i [] #[] .item with
      | .ok (v, i) => arguments b i k (.data v :: args) gone
      | .error e => .error e
    else match address b i k gone with
      | .ok (a, gone, i) => arguments b i k (.entry a :: args) gone
      | .error e => .error e
  else .ok (args.reverse, gone)

partial def addresses (b : ByteArray) (i k : Nat) (gone : List Nat) : R (List Nat) := do
  let i := skip b i
  if i < b.size then
    let (a, _, i) ← address b i k []
    addresses b i k (a :: gone)
  else return gone.reverse

def wordAt (b : ByteArray) (i : Nat) : R (String × Nat) :=
  let i := skip b i
  let j := after isWord b i
  if i = j then unexpected b i else .ok (text b i j, j)

partial def type (n : Parse.Names) (b : ByteArray) (i : Nat) : R (Ty × Nat) := do
  let expect (c : UInt8) (i : Nat) : R Nat :=
    let i := skip b i
    if (if h : i < b.size then b[i] == c else false) then .ok (i + 1) else unexpected b i
  match ← wordAt b i with
  | ("int", i) => return (.int, i)
  | ("bool", i) => return (.bool, i)
  | ("list", i) => do
    let (t, i) ← type n b (← expect 40 i)
    return (.list t, ← expect 41 i)
  | (t, i) => match n.records.lookup t with
    | some (_, t) => return (t, i)
    | none => .error s!"unknown type '{t}'"

inductive Line where
  | empty
  | library (name : String) (bindInput : Bool)
  | cmds (l : List Cmd)

/-- What is looked up in a library while reading -/
structure Names where
  names : Parse.Names := {}
  fns : Std.HashMap String Nat := {}

def Names.of (n : Parse.Names) : Names := ⟨n, .ofList (n.fns.mapIdx fun i f => (f.name, i))⟩

/-- `k`: the address of what the line makes. It may be written in front, for people. -/
def line (n : Names) (k : Nat) (b : ByteArray) : R Line := do
  let i := skip b 0
  if h : i < b.size then
    let i ← if isDigit b[i] then do
        let j ← numberEnd b i
        let e := skip b j
        if (if h : e + 1 < b.size then b[e] == 58 && b[e + 1] == 61 else false) then
          if number b i j 0 ≠ k then .error s!"the next address is {k}" else pure (e + 2)
        else unexpected b e
      else pure i
    let (w, j) ← wordAt b i
    match w with
    | "literal" => typed j
    | "delete" => return .cmds ((← addresses b j k []).map .delete)
    | "library" =>
      if (n.names.records.lookup w).isSome then return ← typed i
      let (l, j) ← wordAt b j
      if skip b j = b.size then return .library l false
      let (mode, e) ← wordAt b j
      if mode ≠ "input" then unexpected b (skip b j)
      else if skip b e < b.size then unexpected b (skip b e)
      else return .library l true
    | _ => match n.fns[w]? with
      | some f =>
        let (args, gone) ← arguments b j k [] []
        return .cmds (.call f args :: gone.map .delete)
      | none => typed i
  else return .empty
where
  typed (i : Nat) : R Line := do
    let (t, j) ← type n.names b i
    let (v, j) ← value b j [] #[] .item
    if skip b j < b.size then unexpected b (skip b j)
    return .cmds [.literal t v]

end Cert.Read
