import Count
import Cert.Sealed

def main : List String → IO UInt32 := Cert.sealedMain Cert.Count.proven [
  ("count", include_str "../libraries/count.lib")]
