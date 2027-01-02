import Scaled.Theorem
import ProofKit.Sealed
import ProofKit.Compile

compile_library scaled

def main : List String → IO UInt32 := Cert.sealedMain Cert.Scaled.proven scaled.ready [
  ("scaled", include_str "../Scaled/scaled.lib"),
  ("warjun", include_str "../Warjun/warjun.lib"),
  ("weights", include_str "../Weights/weights.lib"),
  ("arjun", include_str "../Arjun/arjun.lib"),
  ("components", include_str "../Components/components.lib"),
  ("cnf", include_str "../Cnf/cnf.lib")]
