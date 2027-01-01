import Components.Proof.Admitted
import Components.Proof.Final
import Meaning.Claim
namespace Cert.Components

theorem certified : CountsProjected _root_.components.lib :=
  Components.countsProjected Components.admitted rfl rfl

/-- info: 'Cert.Components.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms certified

def proven : Proven := ⟨_, IsProjectedCount, certified⟩

end Cert.Components
