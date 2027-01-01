import Cover.Proof.Admitted
import Components.Proof.Final
import Meaning.Claim
namespace Cert.Cover

theorem certified : CountsProjected _root_.cover.lib :=
  Components.countsProjected Cover.admitted rfl rfl

/-- info: 'Cert.Cover.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms certified

def proven : Proven := ⟨_, IsProjectedCount, certified⟩

end Cert.Cover
