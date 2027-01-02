import Meaning.Claim
import Components.Proof.Ok
import Cnf.Proof.Final
/-
From the counts of `components.lib` to the projected count of `Model.lean`.
-/
namespace Cert.Components
open Cert Cert.Count Cert.Cnf

def toShown (vs : List Int) : List Nat := vs.map fun v => v.natAbs - 1

theorem toShown_scope {n : Nat} {vs : List Int} (hv : Vars n vs) : ∀ v ∈ toShown vs, v < n := by
  intro v h
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
  have := hv w hw
  omega

theorem shown_bit {n : Nat} {vs : List Int} (hv : Vars n vs) (v : Nat) : (setN vs).testBit (v + 1) = true ↔ v ∈ toShown vs := by
  rw [setN_bit, toShown, List.mem_map]
  refine exists_congr fun w => and_congr_right fun hw => ?_
  have := hv w hw
  omega

theorem toFormula_problem {n : Nat} {cs : List (List Int)} {vs : List Int} (hc : InScope n cs) (hv : Vars n vs) :
    (toFormula n cs).problem (toShown vs) = problemValue n cs vs := by
  have : (toShown vs).map (fun v : Nat => Value.int (v + 1)) = vs.map Value.int := by
    rw [toShown, List.map_map]
    refine List.map_congr_left fun v h => congrArg Value.int ?_
    have := hv v h
    show ((v.natAbs - 1 : Nat) : Int) + 1 = v
    omega
  rw [Formula.problem, toFormula_signed hc, this]
  rfl

theorem projected_count {n : Nat} {cs : List (List Int)} {vs : List Int} (hc : InScope n cs) (hv : Vars n vs) :
    projected n cs (setN vs) = (toFormula n cs).projected (toShown vs) := by
  classical
  rw [projected, table, List.countP_map, Formula.projected, show (toFormula n cs).size = n from rfl, ← count_rows]
  refine List.countP_congr fun r hr => ?_
  have hr' : false :: r ∈ table n := List.mem_map.mpr ⟨r, hr, rfl⟩
  simp only [Function.comp, decide_eq_true_eq, extB, clause, List.any_nil, Bool.not_false, Bool.and_true, List.any_eq_true, Bool.and_eq_true]
  have shift (v) : ofRow (false :: r) (v + 1) = ofRow r v := congrFun (row_shift r) v
  constructor
  · rintro ⟨s, hs, h1, h2⟩
    refine ⟨fun v h => ?_, fun v => ofRow s (v + 1), fun v h => ?_, by rw [← cnf_holds _ hc, h1]⟩
    · rw [← shift, ← h2]
      by_cases hn : v + 1 ≤ n
      · have : (setN vs).testBit (v + 1) = false := Bool.eq_false_iff.mpr fun e => h ((shown_bit hv v).mp e)
        rw [cut_get hn, this]; simp
      · simp [ofRow, cut, List.getD_eq_getElem?_getD, List.getElem?_eq_none (l := List.range (n + 1)) (i := v + 1) (by simp; omega)]
    · have := toShown_scope hv v h
      rw [← shift, ← h2, cut_in ⟨by omega, by omega, (shown_bit hv v).mpr h⟩]
  · rintro ⟨h0, τ, h1, h2⟩
    obtain ⟨s, hs, e⟩ := table_all n fun v => τ (v - 1)
    refine ⟨s, hs, ?_, ?_⟩
    · rw [cnf_agree hc e, cnf_holds _ hc]
      exact h2
    · refine row_ext (n := n) (by simp [cut]) (table_length hr') fun v h => ?_
      rw [cut_get h]
      cases v with
      | zero => rw [table_zero hr']; simp
      | succ v =>
        rw [shift, e _ (by omega) h]
        cases hb : (setN vs).testBit (v + 1)
        · rw [h0 v fun hm => by rw [(shown_bit hv v).mpr hm] at hb; cases hb]; simp
        · rw [← h1 v ((shown_bit hv v).mp hb)]; simp

/-- Every library using the component answer and its invariant proves the same projected-count claim.
The two equalities check that imports preserved both the answer type and the invariant's implementation. -/
theorem countsProjected {lib : Library} (ok : lib.Admitted) (answer : lib.answer = components.Counted)
    (inv : lib.calls[components.Counted.invariant.pos]? = some components.Counted.invariant.call) : CountsProjected lib := by
  intro cmds input result h
  have valid := check_sound ok h
  rw [answer] at valid
  obtain ⟨n, cs, vs, hc, hv, e⟩ := (counted_iff inv).mp valid
  cases e
  exact ⟨_, toShown vs, Cnf.toFormula_scope hc, toShown_scope hv, (toFormula_problem hc hv).symm, by rw [projected_count hc hv]⟩

end Cert.Components
