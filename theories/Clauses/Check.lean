import Clauses.Theorem
import ProofKit.Sealed
import ProofKit.Compile

compile_library clauses strict

def main : List String → IO UInt32 := Cert.sealedMain Cert.Clauses.proven clauses.ready [
  ("clauses", include_str "../Clauses/clauses.lib"),
  ("count", include_str "../Count/count.lib")]
