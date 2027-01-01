import Horn.Theorem
import ProofKit.Sealed
import ProofKit.Compile

compile_library horn strict

def main : List String → IO UInt32 := Cert.sealedMain Cert.Horn.proven horn.ready [
  ("horn", include_str "../Horn/horn.lib"),
  ("diagrams", include_str "../Diagrams/diagrams.lib"),
  ("components", include_str "../Components/components.lib"),
  ("cnf", include_str "../Cnf/cnf.lib")]
