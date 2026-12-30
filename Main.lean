import Cert
/- check [--unproven] [--time] [--invariants] CERTIFICATE INPUT -/
open Cert

def readData (file : String) : ExceptT String IO Value := do
  match Parse.data (← IO.FS.readFile file) with
  | .ok v => return v
  | .error e => throw s!"{file}, {e}"

partial def render : Value → String
  | .int i => toString i
  | .bool b => toString b
  | .list a => "[" ++ ", ".intercalate (a.toList.map render) ++ "]"

/-- The first command that fails, for the message. -/
def firstBad (lib : Library) : List Cmd → Nat → Table → Option String
  | [], _, _ => none
  | c :: cs, k, t => match step lib lib.calls t c with
    | some t => firstBad lib cs (match c with | .delete _ => k | _ => k + 1) t
    | none => some <| match c with
      | .call f _ => s!"{k} := {(lib.fns[f]?.map (·.name)).getD ""} .. is refused"
      | .delete a => s!"delete {a} is refused"
      | .literal t _ => s!"{k} := literal .. is no plain {Parse.Ty.show t}"

/-- For tests, slow: the first entry whose invariant does not hold. -/
partial def wrong (lib : Library) (C : Calls) (cs : List Cmd) (k : Nat) (t : Table) : Option Nat :=
  match cs with
  | [] => none
  | c :: cs => match step lib C t c with
    | none => none
    | some t => match c, t.back? with
      | .delete _, _ => wrong lib C cs k t
      | _, some (some (.record _ _ (some i), .list xs)) =>
        if (C[i]?.bind (· xs.toList)) = some (.bool true) then wrong lib C cs (k + 1) t else some k
      | _, _ => wrong lib C cs (k + 1) t

def go (unproven time invariants : Bool) (certFile inputFile : String) : ExceptT String IO Unit := do
  let start ← IO.monoMsNow
  let parsed {α} : Except String α → ExceptT String IO α
    | .ok a => pure a
    | .error e => throw s!"{certFile}, {e}"
  let (name, ls) ← parsed (Parse.openCertificate (← IO.FS.readFile certFile))
  let d ← Parse.libraryFile "libraries" name
  let lib := d.lib
  let c ← parsed (Parse.certificate d.names ls)
  let input ← readData inputFile
  let known := proven.any (·.lib = lib)
  if !known && !unproven then throw s!"library '{name}' has no proof"
  if invariants then
    if let some k := wrong lib lib.calls c.cmds 0 #[] then throw s!"the invariant of {k} does not hold"
  let read ← IO.monoMsNow
  let result ← (IO.lazyPure fun _ => check lib c.cmds c.last input : IO _)
  if time then IO.eprintln s!"read {read - start} ms, check {(← IO.monoMsNow) - read} ms"
  match result with
  | some a => IO.println s!"{if known then "PROVEN" else "UNPROVEN"} {render a}"
  | none => throw ((firstBad lib c.cmds 0 #[]).getD "the last entry is not an answer for this input")

def main (args : List String) : IO UInt32 := do
  let files := args.filter (!["--unproven", "--time", "--invariants"].contains ·)
  match files with
  | [c, i] => match ← (go (args.contains "--unproven") (args.contains "--time") (args.contains "--invariants") c i).run with
    | .ok _ => return 0
    | .error e => IO.println s!"REJECTED {e}"; return 1
  | _ => IO.eprintln "usage: check [--unproven] [--time] CERTIFICATE INPUT"; return 2
