import Count.Theorem
import ProofKit.Sealed

def main : List String → IO UInt32 := Cert.sealedMain Cert.Count.proven [
  ("count", include_str "../Count/count.lib")]
