import Arjun.Theorem
import ProofKit.Sealed
import ProofKit.Compile

compile_library arjun strict

def main : List String → IO UInt32 := Cert.sealedMain Cert.Arjun.proven arjun.ready [
  ("arjun", include_str "../Arjun/arjun.lib"),
  ("components", include_str "../Components/components.lib"),
  ("cnf", include_str "../Cnf/cnf.lib")]
