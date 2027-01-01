import Checker.Run
/- check [--time] [--invariants] [--libraries DIR] CERTIFICATE INPUT
Knows no library and no proof. `ACCEPTED n`: `Cert.check` accepts the certificate for the library as it is in DIR or `theories`. That n is the
count follows if the library is proven: `lake build` its proof, or use `check-LIBRARY`, which has it built in. -/
open Cert Cert.Run

def main (args : List String) : IO UInt32 := do
  let (dirs, args) := match args with
    | "--libraries" :: d :: rest => ([d, "theories"], rest)
    | _ => (["theories"], args)
  match options args with
  | (o, [c, i]) => match ← (go o (fun n => Parse.libraryFile (dirs.map (⟨·⟩)) n) c i).run with
    | .ok r => IO.println s!"ACCEPTED {render r.answer}"; return 0
    | .error e => IO.println s!"REJECTED {e}"; return 1
  | _ => IO.eprintln "usage: check [--libraries DIR] [--time] [--invariants] CERTIFICATE INPUT"; return 2
