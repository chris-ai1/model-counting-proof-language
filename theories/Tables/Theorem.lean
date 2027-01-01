import Tables.Proof.Admitted
import Components.Proof.Final
import Meaning.Claim
namespace Cert.Tables

theorem certified : CountsProjected _root_.tables.lib := by
  intro cmds input answer h
  obtain ⟨n, cs, vs, hc, hv, e⟩ := (Components.counted_iff rfl).mp (check_sound Tables.admitted h)
  cases e
  exact ⟨_, Components.toShown vs, Cnf.toFormula_scope hc, Components.toShown_scope hv, (Components.toFormula_problem hc hv).symm,
    by rw [Components.projected_count hc hv]⟩

/-- info: 'Cert.Tables.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms certified

def proven : Proven := ⟨_, IsProjectedCount, certified⟩

end Cert.Tables
