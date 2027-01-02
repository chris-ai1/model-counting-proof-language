import ProofKit.Admit
import Layers.Proof.Start
import Layers.Proof.Step
import ProofKit.Import
/-
Each function of layers.lib whose result has an invariant keeps it. Those of horn.lib come first, with their numbers, and
keep their proofs (`has_horn`).
-/
namespace Cert.Layers
open Cert Cert.Components Cert.Diagrams Cert.Horn

theorem has_horn : Imports horn.lib layers.lib id := Library.imports_ok (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem admitted : layers.lib.Admitted := by
  admitted_by layers after horn by fun _ h => has_horn.admitted Horn.admitted h with
    | sweepStart => sweepStart_keeps rfl rfl
    | sweepStep => sweepStep_keeps rfl
    | sweepSplit => sweepSplit_keeps rfl
    | sweepEnd => sweepEnd_keeps rfl
    | sweepCount => sweepCount_keeps rfl rfl

end Cert.Layers
