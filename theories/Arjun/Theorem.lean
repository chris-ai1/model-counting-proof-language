import Arjun.Proof.Admitted
import Components.Proof.Final
import Meaning.Claim
namespace Cert.Arjun

theorem certified : CountsProjected _root_.arjun.lib :=
  Components.countsProjected Arjun.admitted rfl rfl

/-- info: 'Cert.Arjun.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms certified

def proven : Proven := ⟨_, IsProjectedCount, certified⟩

end Cert.Arjun
