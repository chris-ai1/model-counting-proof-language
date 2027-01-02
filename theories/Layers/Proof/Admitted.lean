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
  apply Library.admitted_of_all
  intro i hi
  by_cases old : i < horn.lib.fns.length
  · exact has_horn.admitted Horn.admitted old
  · have hl : horn.lib.fns.length = 110 := by decide +kernel
    obtain ⟨j, rfl⟩ : ∃ j, i = 110 + j := ⟨i - 110, by omega⟩
    intro f run hf hr hc
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 => cases hf; cases hc
    | 6 => cases hf; cases hr; exact sweepStart_keeps rfl rfl
    | 7 => cases hf; cases hr; exact sweepStep_keeps rfl
    | 8 => cases hf; cases hr; exact sweepSplit_keeps rfl
    | 9 => cases hf; cases hr; exact sweepEnd_keeps rfl
    | 10 => cases hf; cases hr; exact sweepCount_keeps rfl rfl
    | _ + 11 => have : layers.lib.fns.length = 121 := (by decide +kernel); omega

end Cert.Layers
