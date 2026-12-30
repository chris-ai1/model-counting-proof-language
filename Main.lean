import Cert
import Cert.Read
/- check [--unproven] [--time] [--invariants] CERTIFICATE INPUT
The certificate is read, checked and forgotten line by line. `-` reads it from the standard input. -/
open Cert

partial def render : Value → String
  | .int i => toString i
  | .bool b => toString b
  | .list a => "[" ++ ", ".intercalate (a.toList.map render) ++ "]"

/-- Nothing else prints `PROVEN`, and it takes a proof. -/
def sayProven (input answer : Value) (_ : IsCount input answer) : IO Unit := IO.println s!"PROVEN {render answer}"

def refused (lib : Library) (k : Nat) : Cmd → String
  | .call f _ => s!"{k} := {(lib.fns[f]?.map (·.name)).getD ""} .. is refused"
  | .delete a => s!"delete {a} is refused"
  | .literal t _ => s!"{k} := literal .. is no plain {Parse.Ty.show t}"

/-- For tests, slow: does the invariant of the last entry hold? -/
def holds (C : Calls) (t : Table) : Bool :=
  match t.back? with
  | some (some (.record _ _ (some i), .list xs)) => (C[i]?.bind (· xs.toList)) = some (.bool true)
  | _ => true

structure Options where
  unproven : Bool
  time : Bool
  invariants : Bool

abbrev M := ExceptT String IO

/-- Runs `f` now, and adds the time to `r`. -/
def timed {α} (r : IO.Ref Nat) (f : Unit → α) : M α := do
  let start ← IO.monoNanosNow
  let x ← (IO.lazyPure f : IO α)
  let stop ← IO.monoNanosNow
  r.modify (· + (stop - start))
  return x

structure Source where
  handle : IO.FS.Stream
  name : String
  number : IO.Ref Nat
  read : IO.Ref Nat
  check : IO.Ref Nat

/-- The next line that is not empty, if there is one -/
partial def Source.next (s : Source) (n : Parse.Names) (k : Nat) : M (Option Read.Line) := do
  let start ← IO.monoNanosNow
  let l ← s.handle.getLine
  let stop ← IO.monoNanosNow
  s.read.modify (· + (stop - start))
  if l.isEmpty then return none
  s.number.modify (· + 1)
  let r : Except String (Read.Line × Nat) ← timed s.read fun _ => (Read.line n k).run l.toUTF8 |>.run 0
  match r with
  | .ok (.empty, _) => s.next n k
  | .ok (l, _) => return some l
  | .error e => throw s!"{s.name}, line {← s.number.get}: {e}"

/-- All commands of one line. `k`: the next address -/
def runLine {lib : Library} (o : Options) (C : Ready lib) (s : Source) : List Cmd → Nat → Reached lib → M (Nat × Reached lib)
  | [], k, t => return (k, t)
  | c :: cs, k, t => do
    let r : Option (Reached lib) ← timed s.check fun _ => t.step C c
    match r with
    | none => throw (refused lib k c)
    | some t =>
      match c with
      | .delete _ => runLine o C s cs k t
      | _ =>
        if o.invariants && !holds C.1 t.1 then throw s!"the invariant of {k} does not hold"
        runLine o C s cs (k + 1) t

partial def runAll {lib : Library} (o : Options) (n : Parse.Names) (C : Ready lib) (s : Source) (input : Value) (k : Nat)
    (t : Reached lib) : M { a // Accepted lib input a } := do
  match ← s.next n k with
  | some (.cmds cs) =>
    let (k, t) ← runLine o C s cs k t
    runAll o n C s input k t
  | some (.finish last) =>
    match t.finish last input with
    | some a =>
      if (← s.next n k).isSome then throw s!"{s.name}, line {← s.number.get}: nothing can follow 'finish'"
      return a
    | none => throw "the last entry is not an answer for this input"
  | some _ => throw s!"{s.name}, line {← s.number.get}: 'library' has to come first"
  | none => throw s!"{s.name}: the certificate has no 'finish'"

def go (o : Options) (certFile inputFile : String) : M Unit := do
  let handle : IO.FS.Stream ← if certFile = "-" then IO.getStdin else IO.FS.Stream.ofHandle <$> IO.FS.Handle.mk certFile .read
  let s : Source := ⟨handle, certFile, ← IO.mkRef 0, ← IO.mkRef 0, ← IO.mkRef 0⟩
  let some (.library name) ← s.next {} 0 | throw s!"{certFile}: the first line has to be 'library' and a name"
  let d ← Parse.libraryFile "libraries" name
  let lib := d.lib
  let bytes ← IO.FS.readBinFile inputFile
  let r : Except String Value ← timed s.read fun _ => Read.data bytes
  let input ← match r with
    | .ok v => pure v
    | .error e => throw s!"{inputFile}: {e}"
  let known := proven.any (·.lib = lib)
  if !known && !o.unproven then throw s!"library '{name}' has no proof"
  let r : Except String { a // Accepted lib input a } ← ExceptT.lift (runAll o d.names lib.ready s input 0 (.start lib)).run
  if o.time then IO.eprintln s!"read {(← s.read.get) / 1000000} ms, check {(← s.check.get) / 1000000} ms"
  let ⟨a, ha⟩ ← ExceptT.mk (pure r)
  if h : proven.any (·.lib = lib) then sayProven input a (accepted_count h ha)
  else IO.println s!"UNPROVEN {render a}"

def main (args : List String) : IO UInt32 := do
  let files := args.filter (!["--unproven", "--time", "--invariants"].contains ·)
  match files with
  | [c, i] => match ← (go ⟨args.contains "--unproven", args.contains "--time", args.contains "--invariants"⟩ c i).run with
    | .ok _ => return 0
    | .error e => IO.println s!"REJECTED {e}"; return 1
  | _ => IO.eprintln "usage: check [--unproven] [--time] [--invariants] CERTIFICATE INPUT"; return 2
