import Count.Theorem
import ProofKit.Sealed
import ProofKit.Compile

compile_library count strict

def main : List String → IO UInt32 := Cert.sealedMain Cert.Count.proven count.ready [
  ("count", include_str "../Count/count.lib")]
