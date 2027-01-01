import Diagrams.Theorem
import ProofKit.Sealed
import ProofKit.Compile

compile_library diagrams strict

def main : List String → IO UInt32 := Cert.sealedMain Cert.Diagrams.proven diagrams.ready [
  ("diagrams", include_str "../Diagrams/diagrams.lib"),
  ("components", include_str "../Components/components.lib"),
  ("cnf", include_str "../Cnf/cnf.lib")]
