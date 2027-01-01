import Horn.Proof.Admitted
import Layers.Proof.Math
/-
What the helper functions of `layers.lib` compute.
-/
namespace Cert.Layers
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Diagrams Cert.Horn

set_option linter.unusedSimpArgs false

load_library layers

end Cert.Layers
