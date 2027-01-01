import Meaning.Claim
import Checker.Run
/- The checker for one proven library. The text of the library, and of those that it imports, is part of the program. -/
namespace Cert
open Cert.Run

/-- Nothing else prints `PROVEN`, and it takes a proof. -/
def sayProven (p : Proven) (input answer : Value) (_ : p.claim input answer) : IO Unit :=
  IO.println s!"PROVEN {render answer}"

partial def loadFrom (texts : List (String × String)) (name : String) (d : Parse.Draft := {}) : M Parse.Draft := do
  let some text := texts.lookup name | throw s!"this checker is for another library, not '{name}'"
  let r : Except String Parse.Draft ← ExceptT.lift (Parse.library (m := ExceptT String IO) (fun b d => loadFrom texts b d) name d text).run
  match r with
  | .ok d => return d
  | .error e => throw s!"{name}.lib, {e}"

/-- An accepted certificate counts only if the library that was run is the one that is proven.
`compiled`: its functions as Lean code, from `compile_library`. -/
def sealedMain (p : Proven) (compiled : Ready p.lib) (texts : List (String × String)) (args : List String) : IO UInt32 := do
  match options args with
  | (o, [c, i]) =>
    let r ← (go o (fun n => loadFrom texts n) c i fun lib => if h : p.lib = lib then h ▸ compiled else lib.ready).run
    match r with
    | .ok r =>
      if h : p.lib = r.lib then sayProven p r.input r.answer (p.sound (h ▸ r.accepted)); return 0
      else IO.println s!"REJECTED the library '{r.name}' is not the one that is proven"; return 1
    | .error e => IO.println s!"REJECTED {e}"; return 1
  | _ => IO.eprintln "usage: check-LIBRARY [--time] [--invariants] CERTIFICATE INPUT"; return 2

end Cert
