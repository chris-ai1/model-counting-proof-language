import Components.Theorem
import ProofKit.Sealed
import ProofKit.Compile

compile_library components strict

def main : List String → IO UInt32 := Cert.sealedMain Cert.Components.proven components.ready [
  ("components", include_str "../Components/components.lib"),
  ("cnf", include_str "../Cnf/cnf.lib")]
