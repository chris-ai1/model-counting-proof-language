import Components.Proof.Admitted
import Cnf.Proof.Final
import Meaning.Claim
namespace Cert.Components

theorem certified : CountsModels _root_.components.lib Formula.signed := by
  intro cmds last input answer h
  obtain ⟨n, cs, hc, e⟩ := (Components.counted_iff rfl).mp (check_sound Components.admitted h)
  cases e
  exact ⟨_, Cnf.toFormula_scope hc, (Cnf.toFormula_signed hc).symm, by rw [Cnf.table_count hc]⟩

/-- info: 'Cert.Components.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms certified

def proven : Proven := ⟨_, IsCount Formula.signed, certified⟩

end Cert.Components
