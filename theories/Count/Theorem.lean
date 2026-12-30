import Count.Proof.Admitted
import Meaning.Claim
namespace Cert.Count

theorem certified : CountsModels _root_.count.lib Formula.value := by
  intro cmds last input answer h
  obtain ⟨F, hF, e⟩ := (Count.counted_iff rfl).mp (check_sound Count.admitted h)
  cases e
  exact ⟨F, hF, rfl, rfl⟩

/-- info: 'Cert.Count.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms certified

def proven : Proven := ⟨_, IsCount Formula.value, certified⟩

end Cert.Count
