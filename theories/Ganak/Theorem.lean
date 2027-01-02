import Ganak.Proof.Admitted
import Components.Proof.Final
import Meaning.Claim
namespace Cert.Ganak

set_option maxRecDepth 8000 in
theorem certified : CountsProjected _root_.ganak.lib :=
  Components.countsProjected Ganak.admitted rfl rfl

/-- info: 'Cert.Ganak.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms certified

def proven : Proven := ⟨_, IsProjectedCount, certified⟩

end Cert.Ganak
