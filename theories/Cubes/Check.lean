import Cubes.Theorem
import ProofKit.Sealed
import ProofKit.Compile

compile_library cubes strict

def main : List String → IO UInt32 := Cert.sealedMain Cert.Cubes.proven cubes.ready [
  ("cubes", include_str "../Cubes/cubes.lib"),
  ("cover", include_str "../Cover/cover.lib"),
  ("arjun", include_str "../Arjun/arjun.lib"),
  ("components", include_str "../Components/components.lib"),
  ("cnf", include_str "../Cnf/cnf.lib")]
