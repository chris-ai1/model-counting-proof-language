import Tables.Theorem
import ProofKit.Sealed
import ProofKit.Compile

compile_library tables strict

def main : List String → IO UInt32 := Cert.sealedMain Cert.Tables.proven tables.ready [
  ("tables", include_str "../Tables/tables.lib"),
  ("arjun", include_str "../Arjun/arjun.lib"),
  ("components", include_str "../Components/components.lib"),
  ("cnf", include_str "../Cnf/cnf.lib")]
