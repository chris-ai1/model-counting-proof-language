import Weights.Theorem
import ProofKit.Sealed
import ProofKit.Compile

compile_library weights strict

def main : List String → IO UInt32 := Cert.sealedMain Cert.Weights.proven weights.ready [
  ("weights", include_str "../Weights/weights.lib"),
  ("components", include_str "../Components/components.lib"),
  ("cnf", include_str "../Cnf/cnf.lib")]
