import Bce.Proof.Admitted
import Components.Proof.Final
import Meaning.Claim
namespace Cert.Bce

theorem certified : CountsProjected _root_.bce.lib :=
  Components.countsProjected Bce.admitted rfl rfl

/-- info: 'Cert.Bce.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms certified

def proven : Proven := ⟨_, IsProjectedCount, certified⟩

end Cert.Bce
