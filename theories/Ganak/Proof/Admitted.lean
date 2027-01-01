import Tables.Proof.Admitted
import Diagrams.Proof.Admitted
import Cubes.Proof.Admitted
import ProofKit.Import
import ProofKit.Load

load_library ganak

namespace Cert.Ganak

/- The order follows ganak.lib. Tables already contains Arjun and Components.
Diagrams shares Components. Cubes includes Cover, so its proof covers both imports
and shares the Arjun prefix. Each import checks the actual function bodies. -/

private def afterTables := tables.lib.fns.length
private def afterDiagrams := afterTables + (diagrams.lib.fns.length - components.lib.fns.length)

theorem has_tables : Imports tables.lib ganak.lib id := Library.imports_ok (by decide +kernel)

theorem has_diagrams : Imports diagrams.lib ganak.lib (Imports.appendAt components.lib.fns.length afterTables) :=
  Library.imports_ok (by decide +kernel)

theorem has_cubes : Imports cubes.lib ganak.lib (Imports.appendAt arjun.lib.fns.length afterDiagrams) :=
  Library.imports_ok (by decide +kernel)

theorem admitted : ganak.lib.Admitted := by
  apply Library.admitted_of_all
  exact has_cubes.append Cubes.admitted
    (has_diagrams.append Diagrams.admitted fun _ hi => has_tables.admitted Tables.admitted hi)

end Cert.Ganak
