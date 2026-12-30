import Cert
/- check [--unproven] CERTIFICATE INPUT -/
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

def go (unproven : Bool) (certFile inputFile : String) : ExceptT String IO Unit := do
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
  match check lib c.cmds c.last input with
  | some a => IO.println s!"{if known then "PROVEN" else "UNPROVEN"} {render a}"
  | none => throw ((firstBad lib c.cmds 0 #[]).getD "the last entry is not an answer for this input")

def main (args : List String) : IO UInt32 := do
  let (unproven, files) := (args.contains "--unproven", args.filter (· ≠ "--unproven"))
  match files with
  | [c, i] => match ← (go unproven c i).run with
    | .ok _ => return 0
    | .error e => IO.println s!"REJECTED {e}"; return 1
  | _ => IO.eprintln "usage: check [--unproven] CERTIFICATE INPUT"; return 2
