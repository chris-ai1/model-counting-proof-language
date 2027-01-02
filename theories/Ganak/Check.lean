import Ganak.Theorem
import ProofKit.Sealed
import ProofKit.Compile

compile_library ganak strict

def main : List String → IO UInt32 := Cert.sealedMain Cert.Ganak.proven ganak.ready [
  ("ganak", include_str "../Ganak/ganak.lib"),
  ("tables", include_str "../Tables/tables.lib"),
  ("diagrams", include_str "../Diagrams/diagrams.lib"),
  ("cubes", include_str "../Cubes/cubes.lib"),
  ("cover", include_str "../Cover/cover.lib"),
  ("layers", include_str "../Layers/layers.lib"),
  ("horn", include_str "../Horn/horn.lib"),
  ("arjun", include_str "../Arjun/arjun.lib"),
  ("components", include_str "../Components/components.lib"),
  ("cnf", include_str "../Cnf/cnf.lib")]
