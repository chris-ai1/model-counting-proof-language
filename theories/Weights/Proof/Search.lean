import Weights.Proof.Ok
/-
What a branch of the search does to a component and its weighted count: `factor`, and `extendBy` of `components.lib`.
-/
namespace Cert.Weights
open Cert Cert.Count Cert.Cnf Cert.Components

set_option linter.unusedSimpArgs false

variable {C : Calls}

/-! `factor` -/

def swF (wl : List (List Frac)) (S : Nat) (l : Int) : Frac := if S.testBit l.natAbs then fw wl l.natAbs (decide (0 < l)) else fone
def ssF (wl : List (List Frac)) (S : Nat) (v : Int) : Frac :=
  if S.testBit v.natAbs then fadd (fw wl v.natAbs true) (fw wl v.natAbs false) else fone
def factorF (wl : List (List Frac)) (S : Nat) (lits free : List Int) : Frac :=
  free.foldl (fun x v => fmul x (ssF wl S v)) (lits.foldl (fun x l => fmul x (swF wl S l)) fone)

theorem fw_get {n : Nat} {wl : List (List Frac)} (hw : OkW n wl) {m : Nat} (hm : m < n) :
    ∃ (h : m < wl.length) (h0 : 0 < wl[m].length) (h1 : 1 < wl[m].length), fw wl (m + 1) true = wl[m][0] ∧ fw wl (m + 1) false = wl[m][1] := by
  have hi : m < wl.length := by rw [hw.1]; exact hm
  have hl := (hw.2 _ (List.getElem_mem hi)).1
  refine ⟨hi, by omega, by omega, ?_, ?_⟩
  · simp [fw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (show 0 < wl[m].length by omega)]
  · simp [fw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (show 1 < wl[m].length by omega)]

theorem shownWeight_run {n : Nat} {wl : List (List Frac)} (hw : OkW n wl) (S : Nat) {l : Int} (h0 : l ≠ 0) (hn : l.natAbs ≤ n) :
    weights.shownWeight.call [wsValue wl, .int S, .int l] = some (swF wl S l).value := by
  have c9 : weights.shownWeight.calls[9]? = some components.has.call := rfl
  obtain ⟨m, hm⟩ : ∃ m : Nat, l.natAbs = m + 1 := ⟨l.natAbs - 1, by omega⟩
  obtain ⟨hi, i0, i1, e0, e1⟩ := fw_get hw (m := m) (by omega)
  have g0 : Op2.eval .get (pairValue wl[m]) (.int 0) = some wl[m][0].value := get_pair (l := wl[m]) (k := 0) i0
  have g1 : Op2.eval .get (pairValue wl[m]) (.int 1) = some wl[m][1].value := get_pair (l := wl[m]) (k := 1) i1
  have run := has_run S (m + 1)
  push_cast at run
  unfold weights.shownWeight.call Fn.run weights.shownWeight swF
  rw [hm]
  by_cases h : l < 0
  · obtain rfl : l = -((m : Int) + 1) := by omega
    have hp : ¬ ((m : Int) + 1 < 0) := by omega
    have a1 : (0 : Int) + -1 * -((m : Int) + 1) = m + 1 := by omega
    have a2 : (m : Int) + 1 + -1 = m := by omega
    cases hS : S.testBit (m + 1)
    · rw [hS] at run
      simp [Stmt.exec, Expr.eval, op_lt, op_add, op_mul, op_push, List.replicate, update, Value.put, c9, h, a1, run, fone, Frac.value]
    · rw [hS] at run
      simp [Stmt.exec, Expr.eval, op_lt, op_add, op_mul, op_push, List.replicate, update, Value.put, c9, h, hp, a1, a2, run, get_ws hi, g1, e1]
  · obtain rfl : l = (m : Int) + 1 := by omega
    have hp : 0 < (m : Int) + 1 := by omega
    have a2 : (m : Int) + 1 + -1 = m := by omega
    cases hS : S.testBit (m + 1)
    · rw [hS] at run
      simp [Stmt.exec, Expr.eval, op_lt, op_add, op_mul, op_push, List.replicate, update, Value.put, c9, h, run, fone, Frac.value]
    · rw [hS] at run
      simp [Stmt.exec, Expr.eval, op_lt, op_add, op_mul, op_push, List.replicate, update, Value.put, c9, h, hp, a2, run, get_ws hi, g0, e0]

theorem shownSum_run {n : Nat} {wl : List (List Frac)} (hw : OkW n wl) (S : Nat) {v : Int} (h0 : 0 < v) (hn : v ≤ n) :
    weights.shownSum.call [wsValue wl, .int S, .int v] = some (ssF wl S v).value := by
  have c9 : weights.shownSum.calls[9]? = some components.has.call := rfl
  have c42 : weights.shownSum.calls[42]? = some weights.numAdd.call := rfl
  obtain ⟨m, hm⟩ : ∃ m : Nat, v.natAbs = m + 1 := ⟨v.natAbs - 1, by omega⟩
  obtain ⟨hi, i0, i1, e0, e1⟩ := fw_get hw (m := m) (by omega)
  have g0 : Op2.eval .get (pairValue wl[m]) (.int 0) = some wl[m][0].value := get_pair (l := wl[m]) (k := 0) i0
  have g1 : Op2.eval .get (pairValue wl[m]) (.int 1) = some wl[m][1].value := get_pair (l := wl[m]) (k := 1) i1
  have run := has_run S (m + 1)
  push_cast at run
  unfold weights.shownSum.call Fn.run weights.shownSum ssF
  rw [hm]
  obtain rfl : v = (m : Int) + 1 := by omega
  have a2 : (m : Int) + 1 + -1 = m := by omega
  cases hS : S.testBit (m + 1)
  · rw [hS] at run
    simp [Stmt.exec, Expr.eval, op_add, op_mul, op_push, List.replicate, update, Value.put, c9, run, fone, Frac.value]
  · rw [hS] at run
    simp [Stmt.exec, Expr.eval, op_add, op_mul, op_push, List.replicate, update, Value.put, c9, c42, a2, run, get_ws hi, g0, g1, e0, e1,
      numAdd_run]

theorem factor_run {n : Nat} {wl : List (List Frac)} (hw : OkW n wl) (S : Nat) {lits free : List Int} (chosen hints : List Int)
    (hl : ∀ l ∈ lits, l ≠ 0 ∧ l.natAbs ≤ n) (hf : ∀ v ∈ free, 0 < v ∧ v ≤ n) :
    weights.factor.call [wsValue wl, .int S, branchValue lits chosen free hints] = some (factorF wl S lits free).value := by
  have c43 : weights.factor.calls[43]? = some weights.numMul.call := rfl
  have c60 : weights.factor.calls[60]? = some weights.shownWeight.call := rfl
  have c61 : weights.factor.calls[61]? = some weights.shownSum.call := rfl
  refine (fold_loop lits (fun x l => fmul x (swF wl S l)) Frac.value (b := fone)
    (E := fun a w => [wsValue wl, .int S, branchValue lits chosen free hints, a, w]) (w := .int 0) ?_ ?_ ?_).elim fun w1 h1 =>
    (fold_loop free (fun x v => fmul x (ssF wl S v)) Frac.value (b := lits.foldl (fun x l => fmul x (swF wl S l)) fone)
      (E := fun a w => [wsValue wl, .int S, branchValue lits chosen free hints, a, w]) (w := w1) ?_ ?_ ?_).elim fun w2 h2 =>
      call_run (seq_run rfl (seq_run h1 h2)) rfl
  · exact places
  · ev [branchValue]
  · intro k h b
    have := hl _ (List.getElem_mem h)
    simp [Expr.eval, c43, c60, op_push, op_get, get0, branchValue, get_ints h, shownWeight_run hw S this.1 this.2, numMul_run]
  · exact places
  · ev [branchValue]
  · intro k h b
    have := hf _ (List.getElem_mem h)
    simp [Expr.eval, c43, c61, op_push, op_get, get2, branchValue, get_ints h, shownSum_run hw S this.1 this.2, numMul_run]

theorem prod_num {α} (g : α → Frac) (hg : ∀ a, 0 < (g a).den) : ∀ (xs : List α) (c : Frac), 0 < c.den →
    0 < (xs.foldl (fun x a => fmul x (g a)) c).den ∧ (xs.foldl (fun x a => fmul x (g a)) c).num = xs.foldl (fun x a => x * (g a).num) c.num
  | [], c, hc => ⟨hc, rfl⟩
  | a :: xs, c, hc => by
    obtain ⟨h1, h2⟩ := prod_num g hg xs (fmul c (g a)) (fmul_den hc (hg a))
    refine ⟨h1, ?_⟩
    rw [List.foldl_cons, h2, fmul_num (by omega) (by have := hg a; omega)]
    rfl

theorem factorF_num {n : Nat} {wl : List (List Frac)} (hw : OkW n wl) (S : Nat) (lits free : List Int) :
    0 < (factorF wl S lits free).den ∧ (factorF wl S lits free).num = fac (wfun wl) S lits free := by
  have d1 (l) : 0 < (swF wl S l).den := by
    unfold swF; split
    · exact fw_den hw _ _
    · decide
  have d2 (v) : 0 < (ssF wl S v).den := by
    unfold ssF; split
    · exact fadd_den (fw_den hw _ _) (fw_den hw _ _)
    · decide
  have e1 : (fun l => (swF wl S l).num) = sw (wfun wl) S := funext fun l => by
    unfold swF sw; split
    · rfl
    · exact fone_num
  have e2 : (fun v => (ssF wl S v).num) = ss (wfun wl) S := funext fun v => by
    unfold ssF ss; split
    · exact fadd_num (by have := fw_den hw v.natAbs true; omega) (by have := fw_den hw v.natAbs false; omega)
    · exact fone_num
  obtain ⟨a1, a2⟩ := prod_num (swF wl S) d1 lits fone (by decide)
  obtain ⟨b1, b2⟩ := prod_num (ssF wl S) d2 free _ a1
  refine ⟨b1, ?_⟩
  unfold factorF fac
  rw [b2, a2, fone_num]
  show List.foldl (fun x a => x * (fun v => (ssF wl S v).num) a) (List.foldl (fun x a => x * (fun l => (swF wl S l).num) a) 1 lits) free = _
  rw [e1, e2]

end Cert.Weights
