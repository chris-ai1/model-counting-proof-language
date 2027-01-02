import ProofKit.Admit
import Horn.Proof.Relation
/-
Each function of horn.lib whose result has an invariant keeps it. Those of diagrams.lib come first, with their proofs.
-/
namespace Cert.Horn
open Cert Cert.Components Cert.Diagrams

theorem has_diagrams : Imports diagrams.lib horn.lib id := Library.imports_ok (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem admitted : horn.lib.Admitted := by
  admitted_by horn after diagrams by fun _ h => has_diagrams.admitted Diagrams.admitted h with
    | hornStart => hornStart_keeps rfl rfl
    | hornGrow => hornGrow_keeps rfl
    | hornFacts => hornFacts_keeps rfl
    | hornPart => hornPart_keeps rfl
    | hornExclude => hornExclude_keeps rfl
    | hornFix => hornFix_keeps rfl
    | hornForce => hornForce_keeps rfl
    | hornForcing => hornForcing_keeps rfl
    | hornCovered => hornCovered_keeps rfl
    | hornUpper => hornUpper_keeps rfl
    | hornWiden => hornWiden_keeps rfl
    | hornClause => hornClause_keeps rfl
    | hornTrue => hornTrue_keeps rfl
    | hornJoin => hornJoin_keeps rfl
    | hornRelation => hornRelation_keeps rfl rfl

end Cert.Horn
