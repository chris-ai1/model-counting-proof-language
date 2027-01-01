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

/-- Runs `f` now. `r`: adds the time to it. -/
@[inline] def timed {α} (r : Option (IO.Ref Nat)) (f : IO α) : M α := do
  match r with
  | none => f
  | some r =>
    let start ← IO.monoNanosNow
    let x ← f
    let stop ← IO.monoNanosNow
    r.modify (· + (stop - start))
    return x

structure Source where
  handle : IO.FS.Stream
  name : String
  /-- What was read last, and the place in it up to which it is used -/
  block : IO.Ref (ByteArray × Nat)
  number : IO.Ref Nat
  /-- With `--time`: how long reading and checking took -/
  read : Option (IO.Ref Nat)
  check : Option (IO.Ref Nat)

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
partial def Source.next (s : Source) (n : Read.Names) (k : Nat) : M (Option Read.Line) := do
  let l : Option ByteArray ← timed s.read s.line
  let some l := l | return none
  s.number.modify (· + 1)
  let r : Except String Read.Line ← timed s.read (IO.lazyPure fun _ => Read.line n k l)
  match r with
  | .ok .empty => s.next n k
  | .ok l => return some l
  | .error e => throw s!"{s.name}, line {← s.number.get}: {e}"

/-- All commands of one line. `k`: the next address -/
def runLine {lib : Library} (o : Options) (C : Ready lib) (s : Source) : List Cmd → Nat → Reached lib → M (Nat × Reached lib)
  | [], k, t => return (k, t)
  | c :: cs, k, t => do
    let r : Option (Reached lib) ← timed s.check (IO.lazyPure fun _ => t.step C c)
    match r with
    | none => throw (refused lib k c)
    | some t =>
      match c with
      | .delete _ => runLine o C s cs k t
      | _ =>
        if o.invariants && !holds C.1 t.1 then throw s!"the invariant of {k} does not hold"
        runLine o C s cs (k + 1) t

partial def runAll {lib : Library} (o : Options) (n : Read.Names) (C : Ready lib) (s : Source) (input : Value) (k : Nat)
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

/-- The text of a certificate. What is compressed goes through `gzip` or `zstd`; they are not trusted, as nothing in a certificate is.
Also says, at the end, if that worked. `-`: standard input -/
def openText (file : String) : M (IO.FS.Stream × IO Bool) := do
  if file = "-" then return (← IO.getStdin, pure true)
  let h ← IO.FS.Handle.mk file .read
  let start ← h.read 4
  let tool := if start.extract 0 2 == ⟨#[0x1f, 0x8b]⟩ then some "gzip" else if start == ⟨#[0x28, 0xb5, 0x2f, 0xfd]⟩ then some "zstd" else none
  match tool with
  | none => h.rewind; return (.ofHandle h, pure true)
  | some tool =>
    let p ← IO.Process.spawn { cmd := tool, args := #["-dc", "--", file], stdout := .piped }
    return (.ofHandle p.stdout, return (← p.wait) = 0)

/-- `load`: the library of this name, with those that it extends. `ready`: how to run its functions; the type says that they do the same. -/
def go (o : Options) (load : String → M Parse.Draft) (certFile inputFile : String) (ready : (lib : Library) → Ready lib := Library.ready) :
    M Result := do
  let (handle, done) ← openText certFile
  let clock := if o.time then some <$> IO.mkRef 0 else pure none
  let s : Source := ⟨handle, certFile, ← IO.mkRef (.empty, 0), ← IO.mkRef 0, ← clock, ← clock⟩
  let some (.library name bindInput) ← s.next {} 0 | throw s!"{certFile}: the first line has to be 'library' and a name"
  let d ← load name
  if d.answer.isNone then throw s!"{name}.lib: the library has no 'answer'"
  let lib := d.lib
  let bytes ← IO.FS.readBinFile inputFile
  let r : Except String Value ← timed s.read <| IO.lazyPure fun _ =>
    if Dimacs.isDimacs bytes then Dimacs.read bytes else Read.data bytes
  let input ← match r with
    | .ok v => pure v
    | .error e => throw s!"{inputFile}: {e}"
  let C := ready lib
  let start := Reached.start lib
  let (k, start) ← if bindInput then do
      let .record _ (.cons t _) _ := lib.answer | throw s!"{name}.lib: no input type"
      let some start ← timed s.check (IO.lazyPure fun _ => start.step C (.literal t input))
        | throw s!"{inputFile}: the input does not have the type {Parse.Ty.show t}"
      pure (1, start)
    else pure (0, start)
  let r : Except String { a // Accepted lib input a } ← ExceptT.lift (runAll o (.of d.names) C s input k start).run
  if let (some x, some y) := (s.read, s.check) then
    IO.eprintln s!"read {(← x.get) / 1000000} ms, check {(← y.get) / 1000000} ms"
  let ⟨a, ha⟩ ← ExceptT.mk (pure r)
  if !(← done) then throw s!"{certFile} cannot be decompressed"
  return ⟨name, lib, input, a, ha⟩

def options (args : List String) : Options × List String :=
  (⟨args.contains "--time", args.contains "--invariants"⟩, args.filter (!["--time", "--invariants"].contains ·))

end Cert.Run
