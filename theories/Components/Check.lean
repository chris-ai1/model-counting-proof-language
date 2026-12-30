import Components.Theorem
import ProofKit.Sealed

def main : List String → IO UInt32 := Cert.sealedMain Cert.Components.proven [
  ("components", include_str "../Components/components.lib"),
  ("cnf", include_str "../Cnf/cnf.lib")]
