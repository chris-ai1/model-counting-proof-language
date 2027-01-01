import Tables.Proof.Admitted
import Components.Proof.Final
import Meaning.Claim
namespace Cert.Tables

theorem certified : CountsProjected _root_.tables.lib :=
  Components.countsProjected Tables.admitted rfl rfl

/-- info: 'Cert.Tables.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms certified

def proven : Proven := ⟨_, IsProjectedCount, certified⟩

end Cert.Tables
