import Arjun.Proof.Admitted
import Meaning.Claim
namespace Cert.Arjun

theorem certified : CountsModels _root_.arjun.lib Formula.signed := by
  intro cmds last input answer h
  obtain ⟨n, cs, hc, e⟩ := (Parts.counted_iff rfl).mp (check_sound Arjun.admitted h)
  cases e
  exact ⟨_, Parts.toFormula_scope hc, (Parts.toFormula_signed hc).symm, by rw [Parts.table_count hc]⟩

/-- info: 'Cert.Arjun.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms certified

def proven : Proven := ⟨_, IsCount Formula.signed, certified⟩

end Cert.Arjun
