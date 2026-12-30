import Arjun.Theorem
import ProofKit.Sealed

def main : List String → IO UInt32 := Cert.sealedMain Cert.Arjun.proven [
  ("arjun", include_str "../Arjun/arjun.lib"),
  ("parts", include_str "../Parts/parts.lib")]
