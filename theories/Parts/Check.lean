import Parts.Theorem
import ProofKit.Sealed

def main : List String → IO UInt32 := Cert.sealedMain Cert.Parts.proven [
  ("parts", include_str "../Parts/parts.lib")]
