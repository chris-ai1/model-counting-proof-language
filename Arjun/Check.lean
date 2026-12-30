import Arjun
import Cert.Sealed

def main : List String → IO UInt32 := Cert.sealedMain Cert.Arjun.proven [
  ("arjun", include_str "../libraries/arjun.lib"),
  ("parts", include_str "../libraries/parts.lib")]
