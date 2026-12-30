import Cert.Core
/-
Reads libraries, certificates and data. Blocks are given by indentation, as in Python.
-/
namespace Cert.Parse

abbrev R := Except String

/-! Tokens -/

def isWord (c : Char) : Bool := c.isAlphanum || c == '_'

def symbols : List String := [":=", "==", "<=", "++", "->"]

partial def tokens (cs : List Char) : R (List String) :=
  match cs with
  | [] => return []
  | '#' :: _ => return []
  | c :: rest =>
    if c.isWhitespace then tokens rest
    else if isWord c then
      return String.ofList (cs.takeWhile isWord) :: (← tokens (cs.dropWhile isWord))
    else match rest with
      | d :: rest' =>
        if symbols.contains (String.ofList [c, d]) then return String.ofList [c, d] :: (← tokens rest')
        else single c rest
      | [] => single c rest
where
  single (c : Char) (rest : List Char) : R (List String) :=
    if "()[],.:<+-*&|".contains c then return String.singleton c :: (← tokens rest)
    else throw s!"unexpected character '{c}'"

structure Line where
  number : Nat
  indent : Nat
  toks : List String

def lines (text : String) : R (List Line) := do
  let mut out := []
  let mut n := 0
  for l in text.splitOn "\n" do
    n := n + 1
    let toks ← (tokens l.toList).mapError (s!"line {n}: " ++ ·)
    if !toks.isEmpty then
      out := ⟨n, (l.toList.takeWhile (· == ' ')).length, toks⟩ :: out
  return out.reverse

/-! Types. Functions are checked against them when a library is read. -/

def Ty.show : Ty → String
  | .int => "int"
  | .bool => "bool"
  | .list t => s!"list({Ty.show t})"
  | .record n _ _ => n
  | _ => "?"

/-- The type of data that has both types, if there is any. The elements of `[]` have the type `nil`, until
something is put in. -/
def Ty.join : Ty → Ty → Option Ty
  | .nil, t | t, .nil => some t
  | .list a, .list b => (Ty.join a b).map .list
  | a, b => if a = b then some a else none

/-- Records with the names of their fields, the last one first, and all functions in their order. -/
structure Names where
  records : List (String × List String × Ty) := []
  fns : List Fn := []

def Names.fn? (n : Names) (x : String) : Option (Nat × Fn) := do
  let i ← n.fns.findIdx? (·.name = x)
  return (i, ← n.fns[i]?)

abbrev Vars := List (String × Ty)

def fieldTypes : Ty → List Ty
  | .record _ fs _ => fieldTypes fs
  | .cons t ts => t :: fieldTypes ts
  | _ => []

abbrev P := StateT (List String) R

def peek : P (Option String) := return (← get).head?
def next : P String := do
  match ← get with
  | t :: ts => set ts; return t
  | [] => throw "unexpected end of line"
def expect (t : String) : P Unit := do
  let u ← next
  if u ≠ t then throw s!"expected '{t}', found '{u}'"
def accept (t : String) : P Bool := do
  if (← peek) == some t then discard next; return true
  return false
def word : P String := do
  let t ← next
  if t.toList.all isWord then return t else throw s!"expected a name, found '{t}'"
def number? (t : String) : Option Nat := t.toNat?

partial def commas {α} (close : String) (item : P α) : P (List α) := do
  if ← accept close then return []
  let rec go : P (List α) := do
    let x ← item
    if ← accept close then return [x]
    expect ","
    return x :: (← go)
  go

partial def type (n : Names) : P Ty := do
  match ← word with
  | "int" => return .int
  | "bool" => return .bool
  | "list" => expect "("; let t ← type n; expect ")"; return .list t
  | t => match n.records.lookup t with
    | some (_, t) => return t
    | none => throw s!"unknown type '{t}'"

def both (what : String) (a b : Ty) : P Ty :=
  match Ty.join a b with
  | some t => return t
  | none => throw s!"{what}: expected {Ty.show a}, found {Ty.show b}"

def elements (what : String) : Ty → P Ty
  | .list t => return t
  | .nil => return .nil
  | t => throw s!"{what}: expected a list, found {Ty.show t}"

/-! Expressions with their types, the loosest operator first -/

abbrev Typed := Expr × Ty

def listOf (es : List Expr) : Expr := es.foldl (.op2 .push) (.const (.list #[]))

/-- Two operands of type `t`, and a result of type `r`. -/
def binary (what : String) (o : Op2) (t r : Ty) (a b : Typed) : P Typed := do
  discard <| both what t a.2
  discard <| both what t b.2
  return (.op2 o a.1 b.1, r)

mutual
partial def expr (n : Names) (vars : Vars) : P Typed := do
  let mut a ← conj n vars
  while ← accept "or" do a ← binary "or" .or .bool .bool a (← conj n vars)
  return a
partial def conj (n : Names) (vars : Vars) : P Typed := do
  let mut a ← neg n vars
  while ← accept "and" do a ← binary "and" .and .bool .bool a (← neg n vars)
  return a
partial def neg (n : Names) (vars : Vars) : P Typed := do
  if ← accept "not" then
    let (a, t) ← neg n vars
    discard <| both "not" .bool t
    return (.op1 .not a, .bool)
  let a ← sum n vars
  if ← accept "==" then
    let b ← sum n vars
    return ← binary "==" .eq (← both "==" a.2 b.2) .bool a b
  if ← accept "<" then return ← binary "<" .lt .int .bool a (← sum n vars)
  if ← accept "<=" then
    let (e, t) ← binary "<=" .lt .int .bool (← sum n vars) a
    return (.op1 .not e, t)
  return a
partial def sum (n : Names) (vars : Vars) : P Typed := do
  let mut a ← product n vars
  repeat
    if ← accept "+" then a ← binary "+" .add .int .int a (← product n vars)
    else if ← accept "-" then a ← binary "-" .add .int .int a (← binary "-" .mul .int .int (.const (.int (-1)), .int) (← product n vars))
    else if ← accept "++" then
      let b ← product n vars
      let t ← both "++" (.list .nil) (← both "++" a.2 b.2)
      a ← binary "++" .cat t t a b
    else break
  return a
partial def product (n : Names) (vars : Vars) : P Typed := do
  let mut a ← atom n vars
  repeat
    if ← accept "*" then a ← binary "*" .mul .int .int a (← atom n vars)
    else if ← accept "&" then a ← binary "&" .and .int .int a (← atom n vars)
    else if ← accept "|" then a ← binary "|" .or .int .int a (← atom n vars)
    else break
  return a
partial def atom (n : Names) (vars : Vars) : P Typed := do
  let t ← next
  let a : Typed ← match t with
    | "(" => do let e ← expr n vars; expect ")"; pure e
    | "[" =>
      let es ← commas "]" (expr n vars)
      pure (listOf (es.map (·.1)), .list (← es.foldlM (fun t e => both "[..]" t e.2) .nil))
    | "true" => pure (.const (.bool true), .bool)
    | "false" => pure (.const (.bool false), .bool)
    | _ =>
      if let some k := number? t then pure (.const (.int k), .int)
      else if ← accept "(" then
        let args ← commas ")" (expr n vars)
        match t, args with
        | "len", [a] => discard <| elements "len" a.2; pure (.op1 .len a.1, .int)
        | "bit", [a] => discard <| both "bit" .int a.2; pure (.op1 .bit a.1, .int)
        | "push", [a, b] => pure (.op2 .push a.1 b.1, .list (← both "push" (← elements "push" a.2) b.2))
        | "array", [a, b] => discard <| both "array" .int a.2; pure (.op2 .fill a.1 b.1, .list b.2)
        | _, _ =>
          let given (ts : List Ty) : P Expr := do
            if args.length ≠ ts.length then throw s!"{t} takes {ts.length}, found {args.length}"
            for (a, u) in args.zip ts do discard <| both t u a.2
            return listOf (args.map (·.1))
          if let some (_, r) := n.records.lookup t then pure (← given (fieldTypes r), r)
          else match n.fn? t with
            | some (i, f) => pure (.call i (← given f.params), f.result)
            | none => throw s!"unknown function or record '{t}', or a wrong number of arguments"
      else match vars.idxOf? (vars.find? (·.1 = t) |>.getD (t, .nil)) with
        | some i => pure (.var i, (vars.lookup t).getD .nil)
        | none => throw s!"unknown variable '{t}'"
  let (path, u) ← indices n vars a.2
  return (path.foldl (.op2 .get) a.1, u)
/-- `[i].field ..`, for data of type `t`. Also gives the type of what is there. -/
partial def indices (n : Names) (vars : Vars) (t : Ty) : P (List Expr × Ty) := do
  if ← accept "[" then
    let u ← elements "[ ]" t
    let (e, i) ← expr n vars
    discard <| both "an index" .int i
    expect "]"
    let (es, u) ← indices n vars u
    return (e :: es, u)
  if ← accept "." then
    let f ← word
    let .record r _ _ := t | throw s!"{Ty.show t} has no field '{f}'"
    let fs := ((n.records.lookup r).getD ([], t)).1
    let some i := fs.idxOf? f | throw s!"{r} has no field '{f}'"
    let (es, u) ← indices n vars ((fieldTypes t)[i]?.getD .nil)
    return (.const (.int i) :: es, u)
  return ([], t)
end

def onLine {α} (l : Line) (p : P α) : R α :=
  match p.run l.toks with
  | .ok (a, []) => .ok a
  | .ok (_, t :: _) => .error s!"line {l.number}: unexpected '{t}'"
  | .error e => .error s!"line {l.number}: {e}"

/-! Statements. The names of the local variables are collected on the way. -/

inductive Head where
  | plain (s : Stmt)
  | ifThen (c : Expr)
  | orElse
  | loop (slot : Nat) (bound : Expr)
  | ret (e : Expr)

/-- The number of variable `x`, which gets data of type `t`. A variable keeps its type. -/
def slot (vars : Vars) (x : String) (t : Ty) : P (Nat × Vars) :=
  match vars.findIdx? (·.1 = x) with
  | some i => do
    let t ← both s!"variable '{x}'" ((vars.lookup x).getD .nil) t
    return (i, vars.set i (x, t))
  | none => return (vars.length, vars ++ [(x, t)])

def condition (n : Names) (vars : Vars) : P Expr := do
  let (e, t) ← expr n vars
  discard <| both "a condition" .bool t
  return e

/-- `result`: the type that the function returns. -/
def head (n : Names) (result : Ty) (vars : Vars) : P (Head × Vars) := do
  match ← next with
  | "require" => return (.plain (.require (← condition n vars)), vars)
  | "return" =>
    let (e, t) ← expr n vars
    discard <| both "return" result t
    return (.ret e, vars)
  | "if" => let c ← condition n vars; expect ":"; return (.ifThen c, vars)
  | "else" => expect ":"; return (.orElse, vars)
  | "for" =>
    let x ← word
    expect "<"
    let (b, t) ← expr n vars
    discard <| both "the bound of a loop" .int t
    expect ":"
    let (s, vars) ← slot vars x .int
    return (.loop s b, vars)
  | x =>
    if !x.toList.all isWord || (number? x).isSome then throw s!"expected a statement, found '{x}'"
    let old := (vars.lookup x).getD .nil
    let (path, t) ← indices n vars old
    expect ":="
    let (e, u) ← expr n vars
    let (s, vars) ← if path.isEmpty then slot vars x u else do
      discard <| both "':='" t u
      match vars.findIdx? (·.1 = x) with
      | some s => pure (s, vars)
      | none => throw s!"unknown variable '{x}'"
    -- `x := push(x, e)` appends in place, as `x[len(x)] := e`.
    if let .op2 .push a b := e then
      if a = path.foldl (.op2 .get) (.var s) then return (.plain (.set s (listOf (path ++ [.op1 .len a])) b), vars)
    return (.plain (.set s (listOf path) e), vars)

/-- The statements that are indented by more than `above`. A `return` is given back on its own. -/
partial def block (n : Names) (result : Ty) (above : Nat) (vars : Vars) (ls : List Line) :
    R (Stmt × Option Expr × Vars × List Line) := do
  match ls with
  | [] => return (.skip, none, vars, [])
  | l :: rest =>
    if l.indent ≤ above then return (.skip, none, vars, ls)
    let depth := l.indent
    let body (vars : Vars) (ls : List Line) := do
      let (s, r, vars, ls) ← block n result depth vars ls
      if r.isSome then throw s!"line {l.number}: 'return' has to be the last line of a function"
      return (s, vars, ls)
    let (h, vars) ← onLine l (head n result vars)
    let (s, vars, rest) ← match h with
      | .ret e =>
        if let r :: _ := rest then
          if r.indent > above then throw s!"line {r.number}: nothing can follow 'return'"
        return (.skip, some e, vars, rest)
      | .plain s => pure (s, vars, rest)
      | .loop x b => do let (s, vars, rest) ← body vars rest; pure (Stmt.loop x b s, vars, rest)
      | .ifThen c => do
        let (yes, vars, rest) ← body vars rest
        match rest with
        | e :: rest' =>
          if e.indent = depth && e.toks == ["else", ":"] then
            let (no, vars, rest) ← body vars rest'
            pure (Stmt.ite c yes no, vars, rest)
          else pure (Stmt.ite c yes .skip, vars, rest)
        | [] => pure (Stmt.ite c yes .skip, vars, rest)
      | .orElse => throw s!"line {l.number}: 'else' without 'if'"
    if let r :: _ := rest then
      if r.indent > above && r.indent ≠ depth then throw s!"line {r.number}: wrong indentation"
    let (s', r, vars, rest) ← block n result above vars rest
    return (match s' with | .skip => s | _ => .seq s s', r, vars, rest)

/-! Libraries -/

structure Draft where
  names : Names := {}
  answer : Option Ty := none

def Draft.lib (d : Draft) : Library := ⟨d.names.fns, d.answer.getD .int⟩

def reserved : List String :=
  ["int", "bool", "list", "len", "bit", "push", "array", "true", "false", "and", "or", "not", "literal", "delete", "finish"]

/-- `base`: reads the library that is extended. -/
partial def library {m} [Monad m] [MonadExceptOf String m] (base : String → m Draft) (text : String) : m Draft := do
  let rec go (d : Draft) (ls : List Line) : m Draft := do
    match ls with
    | [] =>
      if d.answer.isNone then throw "the library has no 'answer'"
      return d
    | l :: rest =>
      if l.indent > 0 then throw s!"line {l.number}: wrong indentation"
      let new (name : String) : m Unit := do
        if (d.names.records.lookup name).isSome || d.names.fns.any (·.name = name) || reserved.contains name then
          throw s!"line {l.number}: '{name}' exists already"
      match l.toks with
      | ["extends", b] =>
        if !(d.names.fns.isEmpty && d.names.records.isEmpty) then throw s!"line {l.number}: 'extends' has to come first"
        go (← base b) rest
      | ["answer", k] =>
        let some (fs, t) := d.names.records.lookup k | throw s!"line {l.number}: unknown record '{k}'"
        if fs.length ≠ 2 then
          throw s!"line {l.number}: 'answer' needs a record of two fields, the input and the answer"
        go { d with answer := some t } rest
      | "record" :: _ =>
        let (name, fs) ← lift (onLine l do
          discard next
          let name ← word
          expect "("
          return (name, ← commas ")" (do let f ← word; expect ":"; return (f, ← type d.names))))
        new name
        if !decide (fs.map (·.1)).Nodup then throw s!"line {l.number}: two fields have the same name"
        let fields := fs.foldr (fun f ts => Ty.cons f.2 ts) .nil
        let add (inv : Option Nat) (fns : List Fn) (rest : List Line) :=
          go { d with names := ⟨(name, fs.map (·.1), .record name fields inv) :: d.names.records, fns⟩ } rest
        if let l :: rest' := rest then
          if l.indent > 0 then
            let e ← lift (onLine l do expect "invariant"; condition d.names fs)
            let f : Fn := ⟨name ++ ".invariant", false, fs.map (·.2), .bool, 0, .skip, e⟩
            return ← add (some d.names.fns.length) (d.names.fns ++ [f]) rest'
        add none d.names.fns rest
      | kind :: _ =>
        if kind ≠ "fn" && kind ≠ "define" then
          throw s!"line {l.number}: expected 'extends', 'record', 'define', 'fn' or 'answer', found '{kind}'"
        let (name, ps, result) ← lift (onLine l do
          discard next
          let name ← word
          expect "("
          let ps ← commas ")" (do let x ← word; expect ":"; return (x, ← type d.names))
          if !decide (ps.map (·.1)).Nodup then throw "two parameters have the same name"
          expect "->"
          let t ← type d.names
          expect ":"
          return (name, ps, t))
        new name
        let (body, ret, vars, rest) ← lift (block d.names result 0 ps rest)
        let some ret := ret | throw s!"line {l.number}: '{name}' has no 'return'"
        let f : Fn := ⟨name, kind = "fn", ps.map (·.2), result, vars.length - ps.length, body, ret⟩
        go { d with names := { d.names with fns := d.names.fns ++ [f] } } rest
      | [] => go d rest
  go {} (← lift (lines text))
where
  lift {α} (x : R α) : m α := match x with
    | .ok a => pure a
    | .error e => throw e

/-- Reads the library `name` in the folder `dir`, with those that it extends. -/
partial def libraryFile (dir : System.FilePath) (name : String) : ExceptT String IO Draft := do
  if !name.toList.all isWord then throw s!"'{name}' is no name of a library"
  let text ← IO.FS.readFile (dir / s!"{name}.lib")
  let r : Except String Draft ← ExceptT.lift (library (m := ExceptT String IO) (libraryFile dir) text).run
  match r with
  | .ok d => return d
  | .error e => throw s!"{name}.lib, {e}"

/-! Data and certificates -/

partial def value : P Value := do
  match ← next with
  | "[" => return .list (← commas "]" value).toArray
  | "true" => return .bool true
  | "false" => return .bool false
  | "-" => return .int (-(← nat))
  | t => match number? t with
    | some k => return .int k
    | none => throw s!"expected data, found '{t}'"
where nat : P Int := do
  let t ← next
  match number? t with
  | some k => return k
  | none => throw s!"expected a number, found '{t}'"

def data (text : String) : R Value := do
  let ls ← lines text
  onLine ⟨(ls.head?.map (·.number)).getD 1, 0, ls.flatMap (·.toks)⟩ value

structure Certificate where
  cmds : List Cmd
  last : Nat

def address : P Nat := do
  let t ← next
  match number? t with
  | some k => return k
  | none => throw s!"expected an address, found '{t}'"

partial def addresses : P (List Nat) := do
  if (← get).isEmpty then return []
  let a ← address
  return a :: (← addresses)

/-- The name of the library, and the other lines. -/
def openCertificate (text : String) : R (String × List Line) := do
  let l :: ls ← lines text | throw "the certificate is empty"
  return (← onLine l (do expect "library"; word), ls)

def certificate (n : Names) (ls : List Line) : R Certificate := do
  let mut cmds := #[]
  let mut k := 0
  let mut last? := none
  for l in ls do
    if last?.isSome then throw s!"line {l.number}: nothing can follow 'finish'"
    match l.toks with
    | "finish" :: _ => last? := some (← onLine l (do discard next; address))
    | "delete" :: _ => cmds := cmds ++ (← onLine l (do discard next; addresses)).toArray.map .delete
    | _ =>
      let (a, c) ← onLine l (do
        let a ← address
        expect ":="
        match ← word with
        | "literal" => return (a, Cmd.literal (← type n) (← value))
        | x =>
          let some (f, _) := n.fn? x | throw s!"unknown function '{x}'"
          return (a, Cmd.call f (← addresses)))
      if a ≠ k then throw s!"line {l.number}: the next address is {k}"
      cmds := cmds.push c
      k := k + 1
  let some last := last? | throw "the certificate has no 'finish'"
  return ⟨cmds.toList, last⟩

end Cert.Parse
