import Sat.Theorem
import ProofKit.Sealed

def main : List String → IO UInt32 := Cert.sealedMain Cert.Sat.proven [
  ("sat", include_str "../Sat/sat.lib"),
  ("parts", include_str "../Parts/parts.lib")]
