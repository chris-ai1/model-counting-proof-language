import Simplify.Theorem
import ProofKit.Sealed

def main : List String → IO UInt32 := Cert.sealedMain Cert.Simplify.proven [
  ("simplify", include_str "../Simplify/simplify.lib"),
  ("arjun", include_str "../Arjun/arjun.lib"),
  ("components", include_str "../Components/components.lib"),
  ("cnf", include_str "../Cnf/cnf.lib")]
