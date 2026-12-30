import Components.Proof.Rows
import Cnf.Proof.Ok
/-
What the definitions in `components.lib` compute.
-/
namespace Cert.Components
open Cert Cert.Count Cert.Cnf

set_option linter.unusedSimpArgs false

load_library components

theorem and_bit (V i : Nat) : V &&& 2 ^ i = 0 ↔ V.testBit i = false := by
  constructor
  · intro h
    have := congrArg (·.testBit i) h
    simpa [Nat.testBit_and, Nat.testBit_two_pow] using this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases e : i = j
    · subst e; simp [Nat.testBit_and, h]
    · simp [Nat.testBit_and, Nat.testBit_two_pow, e]

theorem has_run (V i : Nat) : components.has.call [.int V, .int i] = some (.bool (V.testBit i)) := by
  refine call_run rfl ?_
  simp only [components.has, List.replicate, List.append_nil, Expr.eval, List.getElem?_cons_zero, List.getElem?_cons_succ, op_bit, op_meet,
    op_eq, op_not, Value.int.injEq]
  have : ((V &&& 2 ^ i : Nat) : Int) = 0 ↔ V.testBit i = false := by rw [← and_bit]; omega
  have : decide (((V &&& 2 ^ i : Nat) : Int) = 0) = !V.testBit i := by
    cases e : V.testBit i
    · exact decide_eq_true (this.mpr e)
    · exact decide_eq_false fun h => by rw [this.mp h] at e; cases e
  rw [this, Bool.not_not]

theorem restrict_run {r : List Bool} (hr : r ∈ table n) (V : Nat) :
    components.restrict.call [rowValue r, .int V] = some (rowValue (cut n V (ofRow r))) := by
  refine (push_loop (List.range r.length) (fun v => .bool (ofRow r v && V.testBit v)) (E := fun a w => [rowValue r, .int V, a, w])
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run rfl h) ?_
  · exact places
  · ev []
  · intro k h a
    have h : k < r.length := by simpa using h
    ev [get_row h, show components.restrict.calls[9]? = some components.has.call from rfl, has_run]
  · have : (cut n V (ofRow r)).map Value.bool = (List.range r.length).map fun v => .bool (ofRow r v && V.testBit v) := by
      rw [cut, List.map_map, table_length hr]
      apply List.map_congr_left
      intro v _
      cases v with
      | zero => simp [table_zero hr]
      | succ v => simp
    have : rowValue (cut n V (ofRow r)) = .list ((List.range r.length).map fun v => .bool (ofRow r v && V.testBit v)).toArray := by
      rw [← this]; rfl
    rw [this]; rfl

theorem fixes_run {r : List Bool} {l : Int} {V : Nat} (hr : r.length = n + 1) (hl : l.natAbs ≤ n) :
    components.fixes.call [.int l, .int V, rowValue r] = some (.bool (V.testBit l.natAbs && lit (ofRow r) l)) := by
  have c0 : components.fixes.calls[9]? = some components.has.call := rfl
  have c1 : components.fixes.calls[3]? = some cnf.litHolds.call := rfl
  have run := has_run V l.natAbs
  unfold components.fixes.call Fn.run components.fixes
  by_cases h : l < 0
  · have e : -l = (l.natAbs : Nat) := by omega
    ev [Stmt.exec, List.replicate, h, update, Value.put, c0, c1, litHolds_run hr hl, e, run]
  · have e : l = (l.natAbs : Nat) := by omega
    rw [← e] at run
    ev [Stmt.exec, List.replicate, h, update, Value.put, c0, c1, litHolds_run hr hl, run]

theorem clauseSettled_run {r : List Bool} {c : List Int} {V : Nat} (hr : r.length = n + 1) (hc : Scope n c) :
    components.clauseSettled.call [ints c, .int V, rowValue r] = some (.bool (c.any fun l => V.testBit l.natAbs && lit (ofRow r) l)) := by
  refine (any_loop c (fun l => V.testBit l.natAbs && lit (ofRow r) l) (E := fun a w => [ints c, .int V, rowValue r, a, w])
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run rfl h) rfl
  · exact places
  · ev []
  · intro k h b
    have := hc _ (List.getElem_mem h)
    ev [get_ints h, show components.clauseSettled.calls[11]? = some components.fixes.call from rfl, fixes_run hr this.2]

def settledB (cs : List (List Int)) (V K : Nat) (σ : Assignment) : Bool :=
  (List.range cs.length).all fun i => !K.testBit i || (cs.getD i []).any fun l => V.testBit l.natAbs && lit σ l

theorem settledB_iff {cs : List (List Int)} {V K : Nat} {σ : Assignment} (hc : InScope n cs) :
    settledB cs V K σ = true ↔ Settled cs n V K σ := by
  simp only [settledB, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, Bool.and_eq_true, Settled]
  constructor
  · intro h i c hi hk
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp hi
    rcases h i hl with h | ⟨l, hm, h1, h2⟩
    · rw [h] at hk; cases hk
    · simp only [List.getD_eq_getElem?_getD, hi, Option.getD_some] at hm
      have := hc _ (List.getElem_mem hl) l hm
      exact ⟨l, hm, ⟨by omega, this.2, h1⟩, h2⟩
  · intro h i hl
    cases hk : K.testBit i
    · exact .inl rfl
    · obtain ⟨l, hm, h1, h2⟩ := h i _ (List.getElem?_eq_getElem hl) hk
      exact .inr ⟨l, by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl] using hm, h1.2.2, h2⟩

theorem settled_run {r : List Bool} {cs : List (List Int)} {V K : Nat} (hr : r.length = n + 1) (hc : InScope n cs) :
    components.settled.call [cnfValue n cs, .int V, .int K, rowValue r] = some (.bool (settledB cs V K (ofRow r))) := by
  refine (all_loop (List.range cs.length) (fun i => !K.testBit i || (cs.getD i []).any fun l => V.testBit l.natAbs && lit (ofRow r) l)
    (b := true) (E := fun a w => [cnfValue n cs, .int V, .int K, rowValue r, a, w])
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run rfl h) rfl
  · exact places
  · ev []
  · intro k h b
    have h : k < cs.length := by simpa using h
    ev [get_cls h, show components.settled.calls[9]? = some components.has.call from rfl, has_run,
      show components.settled.calls[12]? = some components.clauseSettled.call from rfl, clauseSettled_run hr (hc _ (List.getElem_mem h)), h]

def extB (cs : List (List Int)) (n V : Nat) (outer : List Int) (b : List Bool) : Bool :=
  (table n).any fun r => (cnf (ofRow r) cs && !clause (ofRow r) outer) && decide (cut n V (ofRow r) = b)

theorem extendsToModel_run {b : List Bool} {cs : List (List Int)} {V : Nat} {outer : List Int} (hc : InScope n cs) (ho : Scope n outer) :
    components.extendsToModel.call [cnfValue n cs, .int V, ints outer, rowsValue (table n), rowValue b] = some (.bool (extB cs n V outer b)) := by
  refine (any_loop (table n) (fun r => (cnf (ofRow r) cs && !clause (ofRow r) outer) && decide (cut n V (ofRow r) = b))
    (E := fun a w => [cnfValue n cs, .int V, ints outer, rowsValue (table n), rowValue b, a, w])
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run rfl h) rfl
  · exact places
  · ev []
  · intro k h a
    have hm := List.getElem_mem h
    ev [get_rows h, show components.extendsToModel.calls[5]? = some cnf.holds.call from rfl, holds_run (table_length hm) hc,
      show components.extendsToModel.calls[4]? = some cnf.clauseHolds.call from rfl, clauseHolds_run (table_length hm) ho,
      show components.extendsToModel.calls[10]? = some components.restrict.call from rfl, restrict_run hm, row_inj]

theorem extendableCount_run {cs : List (List Int)} {V : Nat} {outer : List Int} (hc : InScope n cs) (ho : Scope n outer) :
    components.extendableCount.call [cnfValue n cs, .int V, ints outer] = some (.int ((table n).countP (extB cs n V outer))) := by
  refine (count_loop (table n) (extB cs n V outer) (E := fun a w => [cnfValue n cs, .int V, ints outer, rowsValue (table n), a, w])
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run (e := [cnfValue n cs, .int V, ints outer, rowsValue (table n), .int 0, .int 0]) ?_ (seq_run rfl h)) rfl
  · exact places
  · ev []
  · intro k h a
    ev [get_rows h, show components.extendableCount.calls[14]? = some components.extendsToModel.call from rfl, extendsToModel_run hc ho]
  · rw [exec_put]; ev [components.extendableCount, List.replicate, show components.extendableCount.calls[0]? = some cnf.assignments.call from rfl, assignments_run]

theorem settledCount_run {cs : List (List Int)} {V K : Nat} (hc : InScope n cs) :
    components.settledCount.call [cnfValue n cs, .int V, .int K] =
      some (.int ((table n).countP fun r => decide (cut n V (ofRow r) = r) && settledB cs V K (ofRow r))) := by
  refine (count_loop (table n) (fun r => decide (cut n V (ofRow r) = r) && settledB cs V K (ofRow r))
    (E := fun a w => [cnfValue n cs, .int V, .int K, rowsValue (table n), a, w])
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run (e := [cnfValue n cs, .int V, .int K, rowsValue (table n), .int 0, .int 0]) ?_ (seq_run rfl h)) rfl
  · exact places
  · ev []
  · intro k h a
    have hm := List.getElem_mem h
    ev [get_rows h, show components.settledCount.calls[10]? = some components.restrict.call from rfl, restrict_run hm, row_inj,
      show components.settledCount.calls[13]? = some components.settled.call from rfl, settled_run (table_length hm) hc]
  · rw [exec_put]; ev [components.settledCount, List.replicate, show components.settledCount.calls[0]? = some cnf.assignments.call from rfl, assignments_run]

end Cert.Components
