import Layers.Theorem
import ProofKit.Sealed
import ProofKit.Compile

compile_library layers strict

def main : List String → IO UInt32 := Cert.sealedMain Cert.Layers.proven layers.ready [
  ("layers", include_str "../Layers/layers.lib"),
  ("horn", include_str "../Horn/horn.lib"),
  ("diagrams", include_str "../Diagrams/diagrams.lib"),
  ("components", include_str "../Components/components.lib"),
  ("cnf", include_str "../Cnf/cnf.lib")]
