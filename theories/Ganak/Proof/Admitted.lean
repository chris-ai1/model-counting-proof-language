import Tables.Proof.Admitted
import Diagrams.Proof.Admitted
import Cover.Proof.Admitted
import Cubes.Proof.Admitted
import ProofKit.Import
import ProofKit.Load
/-
`ganak.lib` has no function of its own: it imports `tables`, `diagrams`, `cover` and `cubes`. So its proof is made of theirs.

`tables` comes first and keeps the numbers of its 84 functions, 62 of which are those of `arjun`. `diagrams` has the 42 functions of
`components` at their old places and its own 16 behind `tables`. `cover` has the 62 of `arjun` at their old places, and its own two
behind `diagrams`. `cubes` has the 64 of `cover` at these places, and its own one at the end. `ProofKit/Import.lean` carries each
proof over to the new numbers.
-/

load_library ganak

namespace Cert.Ganak
open Cert

/-- Where function `i` of `diagrams.lib` is in `ganak.lib`. -/
def atDiagrams (i : Nat) : Nat := if i < 42 then i else i + 42

/-- Where function `i` of `cover.lib` is in `ganak.lib`. -/
def atCover (i : Nat) : Nat := if i < 62 then i else i + 38

theorem has_tables : Imports tables.lib ganak.lib id := Library.imports_ok (by decide +kernel)

theorem has_diagrams : Imports diagrams.lib ganak.lib atDiagrams := Library.imports_ok (by decide +kernel)

theorem has_cover : Imports cover.lib ganak.lib atCover := Library.imports_ok (by decide +kernel)

/-- `cubes.lib` has the functions of `cover.lib` first, so they are where `atCover` says, and its own one comes after them. -/
theorem has_cubes : Imports cubes.lib ganak.lib atCover := Library.imports_ok (by decide +kernel)

theorem admitted : ganak.lib.Admitted := by
  refine Library.admitted_of_all fun i hi => ?_
  have hi : i < 103 := hi
  by_cases h1 : i < 84
  · exact has_tables.admitted Tables.admitted (i := i) h1
  · by_cases h2 : i < 100
    · have := has_diagrams.admitted Diagrams.admitted (i := i - 42) (show i - 42 < 58 by omega)
      rw [show atDiagrams (i - 42) = i by unfold atDiagrams; rw [if_neg (by omega)]; omega] at this
      exact this
    · have := has_cubes.admitted Cubes.admitted (i := i - 38) (show i - 38 < 65 by omega)
      rw [show atCover (i - 38) = i by unfold atCover; rw [if_neg (by omega)]; omega] at this
      exact this

end Cert.Ganak
