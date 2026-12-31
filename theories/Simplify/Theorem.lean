import Simplify.Proof.Admitted
import Components.Proof.Final
import Meaning.Claim
namespace Cert.Simplify

theorem certified : Simplifies _root_.simplify.lib := by
  intro cmds input answer h
  obtain ⟨n, cs, vs, m, ds, ws, k, hc, hv, hd, hw, hk, e⟩ := (simplified_iff rfl).mp (check_sound Simplify.admitted h)
  cases e
  exact ⟨_, Components.toShown vs, _, Components.toShown ws, k, Cnf.toFormula_scope hc, Components.toShown_scope hv, Cnf.toFormula_scope hd,
    Components.toShown_scope hw, (Components.toFormula_problem hc hv).symm, by rw [Components.toFormula_problem hd hw],
    by rw [← Components.projected_count hc hv, hk, Components.projected_count hd hw]⟩

/-- info: 'Cert.Simplify.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms certified

def proven : Proven := ⟨_, IsReduction, certified⟩

end Cert.Simplify
