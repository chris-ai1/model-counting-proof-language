import Clauses.Proof.Admitted
import Meaning.Claim
namespace Cert.Clauses

theorem certified : CountsModels _root_.clauses.lib Formula.value := by
  intro cmds last input answer h
  obtain ⟨F, hF, e⟩ := (Count.counted_iff rfl).mp (check_sound Clauses.admitted h)
  cases e
  exact ⟨F, hF, rfl, rfl⟩

/-- info: 'Cert.Clauses.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms certified

def proven : Proven := ⟨_, IsCount Formula.value, certified⟩

end Cert.Clauses
