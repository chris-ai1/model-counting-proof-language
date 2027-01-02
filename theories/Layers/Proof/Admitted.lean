import Layers.Proof.Start
import Layers.Proof.Step
/-
Each function of layers.lib whose result has an invariant keeps it. The first 93 are those of horn.lib, with their proofs.
-/
namespace Cert.Layers
open Cert Cert.Components Cert.Diagrams Cert.Horn

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem admitted : layers.lib.Admitted := by
  intro i f run hf hr hc
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 27 | 28 | 32 | 33 | 34
  | 39 | 42 | 43 | 44 | 45 | 46 | 47 | 50 | 51 | 53 | 54 => cases hf; cases hc
  | 58 | 59 | 60 | 61 | 62 | 63 | 64 | 65 | 66 | 67 | 68 | 69 | 70 | 71 | 72 | 73 | 74 | 79 | 82 | 83 => cases hf; cases hc
  | 25 => cases hf; cases hr; exact Components.start_ok rfl
  | 26 => cases hf; cases hr; exact learn_ok rfl
  | 29 => cases hf; cases hr; exact index_ok rfl rfl
  | 30 => cases hf; cases hr; exact empty_ok rfl rfl
  | 31 => cases hf; cases hr; exact product_ok rfl
  | 35 => cases hf; cases hr; exact imply_ok rfl rfl rfl
  | 36 => cases hf; cases hr; exact split_ok rfl rfl rfl
  | 37 => cases hf; cases hr; exact unsat_ok rfl rfl
  | 38 => cases hf; cases hr; exact same_ok rfl
  | 40 => cases hf; cases hr; exact whole_ok rfl rfl rfl
  | 41 => cases hf; cases hr; exact formula_ok
  | 48 => cases hf; cases hr; exact ddClause_keeps rfl rfl
  | 49 => cases hf; cases hr; exact ddTrue_keeps rfl rfl
  | 52 => cases hf; cases hr; exact ddAnd_keeps rfl
  | 55 => cases hf; cases hr; exact ddCofactor_keeps rfl rfl
  | 56 => cases hf; cases hr; exact ddExists_keeps rfl rfl
  | 57 => cases hf; cases hr; exact ddCount_keeps rfl rfl
  | 75 => cases hf; cases hr; exact hornStart_keeps rfl rfl
  | 76 => cases hf; cases hr; exact hornGrow_keeps rfl
  | 77 => cases hf; cases hr; exact hornFacts_keeps rfl
  | 78 => cases hf; cases hr; exact hornPart_keeps rfl
  | 80 => cases hf; cases hr; exact hornExclude_keeps rfl
  | 81 => cases hf; cases hr; exact hornFix_keeps rfl
  | 84 => cases hf; cases hr; exact hornForce_keeps rfl
  | 85 => cases hf; cases hr; exact hornForcing_keeps rfl
  | 86 => cases hf; cases hr; exact hornCovered_keeps rfl
  | 87 => cases hf; cases hr; exact hornUpper_keeps rfl
  | 88 => cases hf; cases hr; exact hornWiden_keeps rfl
  | 89 => cases hf; cases hr; exact hornClause_keeps rfl
  | 90 => cases hf; cases hr; exact hornTrue_keeps rfl
  | 91 => cases hf; cases hr; exact hornJoin_keeps rfl
  | 92 => cases hf; cases hr; exact hornRelation_keeps rfl rfl
  | 93 | 94 | 95 | 96 | 97 | 98 => cases hf; cases hc
  | 99 => cases hf; cases hr; exact sweepStart_keeps rfl rfl
  | 100 => cases hf; cases hr; exact sweepStep_keeps rfl
  | 101 => cases hf; cases hr; exact sweepSplit_keeps rfl
  | 102 => cases hf; cases hr; exact sweepEnd_keeps rfl
  | 103 => cases hf; cases hr; exact sweepCount_keeps rfl rfl
  | _ + 104 => cases hf

end Cert.Layers
