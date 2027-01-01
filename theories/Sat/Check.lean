import Sat.Theorem
import ProofKit.Sealed
import ProofKit.Compile

compile_library sat strict

def main : List String → IO UInt32 := Cert.sealedMain Cert.Sat.proven sat.ready [
  ("sat", include_str "../Sat/sat.lib"),
  ("cnf", include_str "../Cnf/cnf.lib")]
