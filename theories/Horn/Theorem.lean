import Horn.Proof.Admitted
import Components.Proof.Final
import Meaning.Claim
namespace Cert.Horn

theorem certified : CountsProjected _root_.horn.lib :=
  Components.countsProjected Horn.admitted rfl rfl

/-- info: 'Cert.Horn.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms certified

def proven : Proven := ⟨_, IsProjectedCount, certified⟩

end Cert.Horn
