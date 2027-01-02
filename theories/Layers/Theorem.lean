import Layers.Proof.Admitted
import Components.Proof.Final
import Meaning.Claim
namespace Cert.Layers

theorem certified : CountsProjected _root_.layers.lib :=
  Components.countsProjected Layers.admitted rfl rfl

/-- info: 'Cert.Layers.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms certified

def proven : Proven := ⟨_, IsProjectedCount, certified⟩

end Cert.Layers
