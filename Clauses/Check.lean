import Clauses
import Cert.Sealed

def main : List String → IO UInt32 := Cert.sealedMain Cert.Clauses.proven [
  ("clauses", include_str "../libraries/clauses.lib"),
  ("count", include_str "../libraries/count.lib")]
