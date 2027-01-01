import Diagrams.Proof.Admitted
import Components.Proof.Final
import Meaning.Claim
namespace Cert.Diagrams

theorem certified : CountsProjected _root_.diagrams.lib :=
  Components.countsProjected Diagrams.admitted rfl rfl

/-- info: 'Cert.Diagrams.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms certified

def proven : Proven := ⟨_, IsProjectedCount, certified⟩

end Cert.Diagrams
