import Components.Proof.Admitted
import Components.Proof.Final
import Meaning.Claim
namespace Cert.Components

theorem certified : CountsProjected _root_.components.lib := by
  intro cmds input answer h
  obtain ⟨n, cs, vs, hc, hv, e⟩ := (Components.counted_iff rfl).mp (check_sound Components.admitted h)
  cases e
  exact ⟨_, toShown vs, Cnf.toFormula_scope hc, toShown_scope hv, (toFormula_problem hc hv).symm, by rw [projected_count hc hv]⟩

/-- info: 'Cert.Components.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms certified

def proven : Proven := ⟨_, IsProjectedCount, certified⟩

end Cert.Components
