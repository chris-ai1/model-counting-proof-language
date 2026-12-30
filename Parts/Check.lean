import Parts
import Cert.Sealed

def main : List String → IO UInt32 := Cert.sealedMain Cert.Parts.proven [
  ("parts", include_str "../libraries/parts.lib")]
