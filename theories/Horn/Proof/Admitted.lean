import Horn.Proof.Relation
/-
Each function of horn.lib whose result has an invariant keeps it. The first 63 are those of diagrams.lib, with their proofs.
-/
namespace Cert.Horn
open Cert Cert.Components Cert.Diagrams

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem admitted : horn.lib.Admitted := by
  intro i f run hf hr hc
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 27 | 28 | 29 | 30
  | 31 | 35 | 36 | 37 | 38 | 39 | 44 | 47 | 48 | 49 | 50 | 51 | 52 | 55 | 56 | 58 | 59 => cases hf; cases hc
  | 25 => cases hf; cases hr; exact start_ok rfl
  | 26 => cases hf; cases hr; exact learn_ok rfl
  | 32 => cases hf; cases hr; exact index_ok rfl rfl
  | 33 => cases hf; cases hr; exact empty_ok rfl rfl
  | 34 => cases hf; cases hr; exact product_ok rfl
  | 40 => cases hf; cases hr; exact imply_ok rfl rfl rfl
  | 41 => cases hf; cases hr; exact split_ok rfl rfl rfl
  | 42 => cases hf; cases hr; exact unsat_ok rfl rfl
  | 43 => cases hf; cases hr; exact same_ok rfl
  | 45 => cases hf; cases hr; exact whole_ok rfl rfl rfl
  | 46 => cases hf; cases hr; exact formula_ok
  | 53 => cases hf; cases hr; exact ddClause_keeps rfl rfl
  | 54 => cases hf; cases hr; exact ddTrue_keeps rfl rfl
  | 57 => cases hf; cases hr; exact ddAnd_keeps rfl
  | 60 => cases hf; cases hr; exact ddCofactor_keeps rfl rfl
  | 61 => cases hf; cases hr; exact ddExists_keeps rfl rfl
  | 62 => cases hf; cases hr; exact ddCount_keeps rfl rfl
  | 63 | 64 | 65 | 66 | 67 | 68 | 69 | 70 | 71 | 72 | 73 | 74 | 75 | 76 | 77 | 78 | 79 | 80 | 81 | 82 | 83 | 84
  | 85 | 86 | 87 | 88 | 89 | 90 | 91 | 96 | 99 | 100 => cases hf; cases hc
  | 92 => cases hf; cases hr; exact hornStart_keeps rfl rfl
  | 93 => cases hf; cases hr; exact hornGrow_keeps rfl
  | 94 => cases hf; cases hr; exact hornFacts_keeps rfl
  | 95 => cases hf; cases hr; exact hornPart_keeps rfl
  | 97 => cases hf; cases hr; exact hornExclude_keeps rfl
  | 98 => cases hf; cases hr; exact hornFix_keeps rfl
  | 101 => cases hf; cases hr; exact hornForce_keeps rfl
  | 102 => cases hf; cases hr; exact hornForcing_keeps rfl
  | 103 => cases hf; cases hr; exact hornCovered_keeps rfl
  | 104 => cases hf; cases hr; exact hornUpper_keeps rfl
  | 105 => cases hf; cases hr; exact hornWiden_keeps rfl
  | 106 => cases hf; cases hr; exact hornClause_keeps rfl
  | 107 => cases hf; cases hr; exact hornTrue_keeps rfl
  | 108 => cases hf; cases hr; exact hornJoin_keeps rfl
  | 109 => cases hf; cases hr; exact hornRelation_keeps rfl rfl
  | _ + 110 => cases hf

end Cert.Horn
