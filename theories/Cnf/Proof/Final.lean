import Cnf.Proof.Ok
/-
From the counts of `cnf.lib` to those of `Model.lean`, where variables are 0, 1, .. and literals are pairs.
-/
namespace Cert.Cnf
open Cert Cert.Count

def toLit (l : Int) : Lit := ⟨l.natAbs - 1, decide (0 < l)⟩
def toFormula (n : Nat) (cs : List (List Int)) : Formula := ⟨n, cs.map (·.map toLit)⟩

theorem toLit_signed {l : Int} (h : l ≠ 0) : (toLit l).signed = l := by
  unfold toLit Lit.signed
  by_cases h1 : 0 < l <;> simp [h1] <;> omega

theorem signed_inj {a b : Lit} (h : a.signed = b.signed) : a = b := by
  obtain ⟨a, p⟩ := a
  obtain ⟨b, q⟩ := b
  cases p <;> cases q <;> simp [Lit.signed] at h ⊢ <;> omega

/-- No two formulas are written the same. -/
theorem formula_signed_inj {F G : Formula} (h : F.signed = G.signed) : F = G := by
  obtain ⟨n, cs⟩ := F
  obtain ⟨m, ds⟩ := G
  simp only [Formula.signed, Value.list.injEq, Array.mk.injEq, List.cons.injEq, Value.int.injEq, Int.natCast_inj] at h
  obtain ⟨rfl, h⟩ := h
  have : cs = ds := map_inj (f := signedClause)
    (fun h => map_inj (fun h => signed_inj (Value.int.inj h)) (by simpa only [signedClause, Value.list.injEq, Array.mk.injEq] using h))
    (by simpa using h)
  rw [this]

theorem toFormula_signed {n : Nat} {cs : List (List Int)} (hc : InScope n cs) : (toFormula n cs).signed = cnfValue n cs := by
  have : (cs.map (·.map toLit)).map signedClause = cs.map ints := by
    rw [List.map_map]
    refine List.map_congr_left fun c hm => ?_
    simp only [Function.comp, signedClause, ints, List.map_map]
    congr 2
    exact List.map_congr_left fun l hl => congrArg Value.int (toLit_signed (hc c hm l hl).1)
  simp only [toFormula, Formula.signed, cnfValue, cls, this]

theorem toFormula_scope {n : Nat} {cs : List (List Int)} (hc : InScope n cs) : (toFormula n cs).InScope := by
  intro c hc' l hl'
  obtain ⟨c, hm, rfl⟩ := List.mem_map.mp hc'
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
  have := hc c hm l hl
  simp only [toFormula, toLit]
  omega

theorem lit_holds (σ : Assignment) {l : Int} (h : l ≠ 0) : lit σ l = (toLit l).holds (fun v => σ (v + 1)) := by
  obtain ⟨v, hv⟩ : ∃ v, l.natAbs = v + 1 := ⟨l.natAbs - 1, by omega⟩
  unfold lit toLit Lit.holds
  rw [hv, Nat.add_sub_cancel]
  by_cases h1 : l < 0
  · rw [ite_eq_left h1, decide_eq_false (by omega)]; show _ = (σ (v + 1) == false); cases σ (v + 1) <;> rfl
  · rw [ite_eq_right h1, decide_eq_true (by omega)]; show _ = (σ (v + 1) == true); cases σ (v + 1) <;> rfl

theorem cnf_holds {n : Nat} (σ : Assignment) {cs : List (List Int)} (hc : InScope n cs) :
    cnf σ cs = (toFormula n cs).holds (fun v => σ (v + 1)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [cnf, clause, Formula.holds, toFormula, Cert.clauseHolds, List.all_map, List.all_eq_true, Function.comp, List.any_map,
    List.any_eq_true]
  refine forall_congr' fun c => forall_congr' fun hm => exists_congr fun l => and_congr_right fun hl => ?_
  rw [lit_holds σ (hc c hm l hl).1]

theorem row_shift (r : List Bool) : (fun v => ofRow (false :: r) (v + 1)) = ofRow r := funext fun v => by simp [ofRow]

theorem table_count {n : Nat} {cs : List (List Int)} (hc : InScope n cs) :
    ((table n).countP fun r => cnf (ofRow r) cs) = (toFormula n cs).count := by
  rw [table, List.countP_map, Formula.count, ← count_rows]
  exact congrArg (List.countP · (rows n)) (funext fun r => (cnf_holds _ hc).trans (by rw [row_shift]))

end Cert.Cnf
