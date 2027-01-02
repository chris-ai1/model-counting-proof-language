import ProofKit.Load
import ProofKit.Import
/-
`admitted_by foo with | f => proof ..` proves `foo.lib.Admitted` from one proof for each function of `foo.lib` that returns a type with
an invariant, given by its name. Functions that return a plain type need none. With `after bar baz by h`, the functions of the imports,
which come first, are covered by `h : ∀ i, i < n → foo.lib.AdmittedAt i`, as `Imports.admitted` and `Imports.append` give it.
The proof names no numbers of functions, so it stays the same when functions are added to a library that `foo` imports.
-/
namespace Cert
open Lean Elab Tactic

syntax (name := admittedBy) "admitted_by " ident (" after " ident+ " by " term)? " with" (" | " ident " => " term)* : tactic

/-- The functions of a library: their names, and if their result is plain. -/
def libraryKinds (name : Name) : TacticM (Array (String × Bool)) := do
  match ← (Parse.libraryFile ["theories"] name.toString).run with
  | .ok d => return (d.names.fns.map fun f => (f.name, f.result.plain)).toArray
  | .error e => throwError e

/-- Closes the first goal with `t`, and goes on with the others. -/
def first (t : TSyntax `tactic) : TacticM Unit := do
  match ← getGoals with
  | g :: rest =>
    setGoals [g]
    evalTactic t
    setGoals rest
  | [] => throwError "admitted_by: no goal"

@[tactic admittedBy] def evalAdmittedBy : Tactic := fun stx => do
  let lib := stx[1].getId
  let kinds ← libraryKinds lib
  -- Taking apart the list of functions goes as deep as it is long.
  withTheReader Core.Context (fun c => { c with maxRecDepth := max c.maxRecDepth (100 * kinds.size) }) do
    -- The imported functions come first: as many as the imports have together, each once.
    let (start, pre) ← if stx[2].isNone then pure (0, none) else do
      let mut names : Std.HashSet String := {}
      for a in stx[2][1].getArgs do
        for (n, _) in ← libraryKinds a.getId do names := names.insert n
      pure (names.size, some (⟨stx[2][3]⟩ : Term))
    let arms : Array (String × Term) := stx[4].getArgs.map fun a => (a[1].getId.toString, ⟨a[3]⟩)
    for (n, _) in arms do
      match kinds.findIdx? (·.1 == n) with
      | none => throwError "{lib}.lib has no function '{n}'"
      | some i =>
        if i < start then throwError "'{n}' is a function of the imported library"
        if kinds[i]!.2 then logWarning m!"'{n}' returns a plain type and needs no proof"
    evalTactic (← `(tactic| apply Cert.Library.admitted_of_all; intro i hi))
    let libC := mkIdent (lib ++ `lib)
    evalTactic (← `(tactic| replace hi : i < $(quote kinds.size) :=
      (show ($libC).fns.length = $(quote kinds.size) by decide +kernel) ▸ hi))
    match pre with
    | some h =>
      evalTactic (← `(tactic| by_cases hp : i < $(quote start)))
      first (← `(tactic| exact $h i (Nat.lt_of_lt_of_le hp (by decide +kernel))))
    | none => evalTactic (← `(tactic| have hp : ¬ i < 0 := Nat.not_lt_zero i))
    -- From the last function down: `i` is that one, or smaller.
    for k' in [0:kinds.size - start] do
      let k := kinds.size - 1 - k'
      let (n, plain) := kinds[k]!
      let arm ← if plain then `(tactic| (intro f run hf hr hc; cases hf; cases hc))
        else match arms.find? (·.1 == n) with
          | some (_, t) => `(tactic| (intro f run hf hr hc; cases hf; cases hr; exact $t))
          | none => throwError "no proof for '{n}', which returns a type with an invariant"
      evalTactic (← `(tactic| by_cases hk : i = $(quote k)))
      first (← `(tactic| (subst hk; $arm:tactic)))
      evalTactic (← `(tactic| replace hi : i < $(quote k) := by omega))
    evalTactic (← `(tactic| omega))

end Cert
