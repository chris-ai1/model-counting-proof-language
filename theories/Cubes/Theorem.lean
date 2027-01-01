import Cubes.Proof.Admitted
import Components.Proof.Final
import Meaning.Claim
namespace Cert.Cubes

theorem certified : CountsProjected _root_.cubes.lib :=
  Components.countsProjected Cubes.admitted rfl rfl

/-- info: 'Cert.Cubes.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms certified

def proven : Proven := ⟨_, IsProjectedCount, certified⟩

end Cert.Cubes
