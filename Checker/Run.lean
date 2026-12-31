import Checker.Stream
import Checker.Dimacs
/- Reads a certificate line by line and runs it. Says nothing about what an accepted answer means. -/
namespace Cert.Run
open Cert

partial def render : Value → String
  | .int i => toString i
  | .bool b => toString b
  | .list a => "[" ++ ", ".intercalate (a.toList.map render) ++ "]"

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
  /-- What was read last, and the place in it up to which it is used -/
  block : IO.Ref (ByteArray × Nat)
  number : IO.Ref Nat
  read : IO.Ref Nat
  check : IO.Ref Nat

/-- The next line, without its end. `none`: there is no more. `start`: the part of it from the blocks before -/
partial def Source.line (s : Source) (start : ByteArray := .empty) : IO (Option ByteArray) := do
  let (b, i) ← s.block.get
  if i < b.size then
    let j := Read.after (· != 10) b i
    s.block.set (b, j + 1)
    let part := b.extract i j
    let l := if start.isEmpty then part else start ++ part
    if j < b.size then return some l else s.line l
  else
    let b ← s.handle.read 65536
    if b.isEmpty then return if start.isEmpty then none else some start
    s.block.set (b, 0)
    s.line start

/-- The next line that is not empty, if there is one -/
partial def Source.next (s : Source) (n : Parse.Names) (k : Nat) : M (Option Read.Line) := do
  let start ← IO.monoNanosNow
  let l ← s.line
  let stop ← IO.monoNanosNow
  s.read.modify (· + (stop - start))
  let some l := l | return none
  s.number.modify (· + 1)
  let r : Except String (Read.Line × Nat) ← timed s.read fun _ => (Read.line n k).run l |>.run 0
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
  | some _ => throw s!"{s.name}, line {← s.number.get}: 'library' has to come first"
  | none =>
    match t.answer input with
    | some a => return a
    | none => throw "the last entry is not an answer for this input"

/-- An accepted certificate, for the library as it was read -/
structure Result where
  name : String
  lib : Library
  input : Value
  answer : Value
  accepted : Accepted lib input answer

/-- `load`: the library of this name, with those that it imports. `ready`: how to run its functions; the type says that they do the same. -/
def go (o : Options) (load : String → M Parse.Draft) (certFile inputFile : String) (ready : (lib : Library) → Ready lib := Library.ready) :
    M Result := do
  let handle : IO.FS.Stream ← if certFile = "-" then IO.getStdin else IO.FS.Stream.ofHandle <$> IO.FS.Handle.mk certFile .read
  let s : Source := ⟨handle, certFile, ← IO.mkRef (.empty, 0), ← IO.mkRef 0, ← IO.mkRef 0, ← IO.mkRef 0⟩
  let some (.library name) ← s.next {} 0 | throw s!"{certFile}: the first line has to be 'library' and a name"
  let d ← load name
  if d.answer.isNone then throw s!"{name}.lib: the library has no 'answer'"
  let lib := d.lib
  let bytes ← IO.FS.readBinFile inputFile
  let r : Except String Value ← timed s.read fun _ =>
    if Dimacs.isDimacs bytes then Dimacs.read bytes else Read.data bytes
  let input ← match r with
    | .ok v => pure v
    | .error e => throw s!"{inputFile}: {e}"
  let r : Except String { a // Accepted lib input a } ← ExceptT.lift (runAll o d.names (ready lib) s input 0 (.start lib)).run
  if o.time then IO.eprintln s!"read {(← s.read.get) / 1000000} ms, check {(← s.check.get) / 1000000} ms"
  let ⟨a, ha⟩ ← ExceptT.mk (pure r)
  return ⟨name, lib, input, a, ha⟩

def options (args : List String) : Options × List String :=
  (⟨args.contains "--time", args.contains "--invariants"⟩, args.filter (!["--time", "--invariants"].contains ·))

end Cert.Run
