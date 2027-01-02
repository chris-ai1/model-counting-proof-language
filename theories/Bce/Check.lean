import Bce.Theorem
import ProofKit.Sealed
import ProofKit.Compile

compile_library bce strict

def main : List String → IO UInt32 := Cert.sealedMain Cert.Bce.proven bce.ready [
  ("bce", include_str "../Bce/bce.lib"),
  ("arjun", include_str "../Arjun/arjun.lib"),
  ("components", include_str "../Components/components.lib"),
  ("cnf", include_str "../Cnf/cnf.lib")]
