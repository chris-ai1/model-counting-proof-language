import Warjun.Proof.Admitted
import Weights.Proof.Final
import Meaning.Weighted
namespace Cert.Warjun
open Cert.Weights

theorem certified : CountsWeighted _root_.warjun.lib := by
  intro cmds input answer h
  obtain ⟨n, cs, vs, wl, x, hc, hv, hw, hd, e, eq⟩ := (weighted_iff rfl).mp (check_sound admitted h)
  have eq : input = wproblemValue n cs vs wl ∧ answer = x.value := by simpa using eq
  obtain ⟨rfl, rfl⟩ := eq
  have prob := Components.toFormula_problem hc hv
  have prob : (Cnf.toFormula n cs).signed = Cnf.cnfValue n cs ∧
      Value.list ((Components.toShown vs).map fun v : Nat => Value.int (v + 1)).toArray = Cnf.ints vs := by
    simpa [Formula.problem, Components.problemValue] using prob
  refine ⟨_, Components.toShown vs, toPairs wl, x, Cnf.toFormula_scope hc, Components.toShown_scope hv, ?_, ?_, by omega, ?_, rfl, ?_⟩
  · simp [toPairs]; exact hw.1
  · intro p hp
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
    have := hw.2 l hl
    match l, this with
    | [a, b], this =>
      have ha := this.2 a (by simp)
      have hb := this.2 b (by simp)
      exact ⟨by show a.den ≠ 0; omega, by show b.den ≠ 0; omega⟩
  · rw [Formula.weightedProblem, prob.1, prob.2, pairs_value hw]; rfl
  · rw [e, weighted_count hc hv hw]

/-- info: 'Cert.Warjun.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms certified

def proven : Proven := ⟨_, IsWeightedCount, certified⟩

end Cert.Warjun
