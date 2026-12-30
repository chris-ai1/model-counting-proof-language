import Clauses.Theorem
import ProofKit.Sealed

def main : List String → IO UInt32 := Cert.sealedMain Cert.Clauses.proven [
  ("clauses", include_str "../Clauses/clauses.lib"),
  ("count", include_str "../Count/count.lib")]
