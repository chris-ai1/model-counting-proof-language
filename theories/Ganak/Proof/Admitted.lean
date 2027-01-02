import Tables.Proof.Admitted
import Diagrams.Proof.Admitted
import Cubes.Proof.Admitted
import Layers.Proof.Admitted
import ProofKit.Import
import ProofKit.Load

load_library ganak

namespace Cert.Ganak

/- The order follows ganak.lib. Tables already contains Arjun and Components.
Diagrams shares Components. Cubes includes Cover, so its proof covers both imports
and shares the Arjun prefix. Layers includes Horn and shares Diagrams, which is in two places of ganak.lib:
Components at the start and the rest after Tables. Each import checks the actual function bodies. -/

private def afterTables := tables.lib.fns.length
private def afterDiagrams := afterTables + (diagrams.lib.fns.length - components.lib.fns.length)

theorem has_tables : Imports tables.lib ganak.lib id := Library.imports_ok (by decide +kernel)

theorem has_diagrams : Imports diagrams.lib ganak.lib (Imports.appendAt components.lib.fns.length afterTables) :=
  Library.imports_ok (by decide +kernel)

theorem has_cubes : Imports cubes.lib ganak.lib (Imports.appendAt arjun.lib.fns.length afterDiagrams) :=
  Library.imports_ok (by decide +kernel)

private def afterCubes := afterDiagrams + (cubes.lib.fns.length - arjun.lib.fns.length)

/-- Where the functions of layers.lib are: those of diagrams.lib where `import diagrams` put them, the rest after the cubes. -/
private def layersAt (i : Nat) : Nat :=
  if i < diagrams.lib.fns.length then Imports.appendAt components.lib.fns.length afterTables i
  else afterCubes + (i - diagrams.lib.fns.length)

theorem has_layers : Imports layers.lib ganak.lib layersAt := Library.imports_ok (by decide +kernel)

theorem admitted : ganak.lib.Admitted := by
  apply Library.admitted_of_all
  have prior := has_cubes.append Cubes.admitted
    (has_diagrams.append Diagrams.admitted fun _ hi => has_tables.admitted Tables.admitted hi)
  have hd : diagrams.lib.fns.length ≤ layers.lib.fns.length := by decide +kernel
  have hl : ganak.lib.fns.length = afterCubes + (layers.lib.fns.length - diagrams.lib.fns.length) := by decide +kernel
  intro i hi
  by_cases old : i < afterCubes
  · exact prior i old
  · have eq : layersAt (diagrams.lib.fns.length + (i - afterCubes)) = i := by
      unfold layersAt
      rw [if_neg (by omega)]
      omega
    exact eq ▸ has_layers.admitted Layers.admitted (by omega)

end Cert.Ganak
