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
    ev [get_row h, show components.restrict.calls[components.has.pos]? = some components.has.call from rfl, has_run]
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
  have cHas : components.fixes.calls[components.has.pos]? = some components.has.call := rfl
  have cLitHolds : components.fixes.calls[cnf.litHolds.pos]? = some cnf.litHolds.call := rfl
  have run := has_run V l.natAbs
  unfold components.fixes.call Fn.run components.fixes
  by_cases h : l < 0
  · have e : -l = (l.natAbs : Nat) := by omega
    ev [Stmt.exec, List.replicate, h, update, Value.put, cHas, cLitHolds, litHolds_run hr hl, e, run]
  · have e : l = (l.natAbs : Nat) := by omega
    rw [← e] at run
    ev [Stmt.exec, List.replicate, h, update, Value.put, cHas, cLitHolds, litHolds_run hr hl, run]

theorem clauseSettled_run {r : List Bool} {c : List Int} {V : Nat} (hr : r.length = n + 1) (hc : Scope n c) :
    components.clauseSettled.call [ints c, .int V, rowValue r] = some (.bool (c.any fun l => V.testBit l.natAbs && lit (ofRow r) l)) := by
  refine (any_loop c (fun l => V.testBit l.natAbs && lit (ofRow r) l) (E := fun a w => [ints c, .int V, rowValue r, a, w])
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run rfl h) rfl
  · exact places
  · ev []
  · intro k h b
    have := hc _ (List.getElem_mem h)
    ev [get_ints h, show components.clauseSettled.calls[components.fixes.pos]? = some components.fixes.call from rfl, fixes_run hr this.2]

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
    ev [get_cls h, show components.settled.calls[components.has.pos]? = some components.has.call from rfl, has_run,
      show components.settled.calls[components.clauseSettled.pos]? = some components.clauseSettled.call from rfl, clauseSettled_run hr (hc _ (List.getElem_mem h)), h]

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
    ev [get_rows h, show components.extendsToModel.calls[cnf.holds.pos]? = some cnf.holds.call from rfl, holds_run (table_length hm) hc,
      show components.extendsToModel.calls[cnf.clauseHolds.pos]? = some cnf.clauseHolds.call from rfl, clauseHolds_run (table_length hm) ho,
      show components.extendsToModel.calls[components.restrict.pos]? = some components.restrict.call from rfl, restrict_run hm, row_inj]

theorem extendableCount_run {cs : List (List Int)} {V : Nat} {outer : List Int} (hc : InScope n cs) (ho : Scope n outer) :
    components.extendableCount.call [cnfValue n cs, .int V, ints outer] = some (.int ((table n).countP (extB cs n V outer))) := by
  refine (count_loop (table n) (extB cs n V outer) (E := fun a w => [cnfValue n cs, .int V, ints outer, rowsValue (table n), a, w])
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run (e := [cnfValue n cs, .int V, ints outer, rowsValue (table n), .int 0, .int 0]) ?_ (seq_run rfl h)) rfl
  · exact places
  · ev []
  · intro k h a
    ev [get_rows h, show components.extendableCount.calls[components.extendsToModel.pos]? = some components.extendsToModel.call from rfl, extendsToModel_run hc ho]
  · rw [exec_put]; ev [components.extendableCount, List.replicate, show components.extendableCount.calls[cnf.assignments.pos]? = some cnf.assignments.call from rfl, assignments_run]

/-! `setOf` -/

/-- The variables in the list, as a set. -/
def setN (vs : List Int) : Nat := vs.foldl (fun s v => s ||| 2 ^ v.natAbs) 0

theorem setN_bit {vs : List Int} {i : Nat} : (setN vs).testBit i = true ↔ ∃ v ∈ vs, v.natAbs = i := by
  have : ∀ (vs : List Int) (s : Nat), (vs.foldl (fun s v => s ||| 2 ^ v.natAbs) s).testBit i = true ↔ s.testBit i = true ∨ ∃ v ∈ vs, v.natAbs = i := by
    intro vs
    induction vs with
    | nil => simp
    | cons v vs ih => intro s; simp [ih, Nat.testBit_or, Nat.testBit_two_pow, or_assoc]
  simpa [setN] using this vs 0

theorem setN_snoc (vs : List Int) (v : Int) : setN (vs ++ [v]) = setN vs ||| 2 ^ v.natAbs := by simp [setN]

def Vars (n : Int) (vs : List Int) : Prop := ∀ v ∈ vs, 0 < v ∧ v ≤ n

theorem setOf_run {n : Int} {vs : List Int} (h : Vars n vs) : components.setOf.call [.int n, ints vs] = some (.int (setN vs)) := by
  obtain ⟨env, h1, w, rfl⟩ := loop_total (C := components.setOf.calls) (n := vs.length) (s := 3) (bound := .op1 .len (.var 1))
    (body := .seq (.require (.op2 .and (.op2 .lt (.const (.int 0)) (.op2 .get (.var 1) (.var 3))) (.op1 .not (.op2 .lt (.var 0) (.op2 .get (.var 1) (.var 3))))))
      (.set 2 noPath (.op2 .or (.var 2) (.op1 .bit (.op2 .get (.var 1) (.var 3))))))
    (env := [.int n, ints vs, .int 0, .int 0])
    (fun k e => ∃ w, e = [.int n, ints vs, .int (setN (vs.take k)), w]) (by ev []) ⟨_, rfl⟩ (by
      rintro k e hk ⟨w, rfl⟩
      obtain ⟨h1, h2⟩ := h _ (List.getElem_mem hk)
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ vs[k] by omega)
      have item (a : Value) : Expr.eval components.setOf.calls [.int n, ints vs, a, .int k] (.op2 .get (.var 1) (.var 3)) = some (.int m) := by
        ev [get_ints hk, hm]
      refine ⟨_, seq_run (e := [.int n, ints vs, .int (setN (vs.take k)), .int k]) ?_ ?_, .int k, rfl⟩
      · have : (Expr.op2 .and (.op2 .lt (.const (.int 0)) (.op2 .get (.var 1) (.var 3))) (.op1 .not (.op2 .lt (.var 0) (.op2 .get (.var 1) (.var 3))))).eval
            components.setOf.calls [.int n, ints vs, .int (setN (vs.take k)), .int k] = some (.bool true) :=
          (eval_op2 ((eval_op2 rfl (item _)).trans (op_lt _ _)) (le_eval rfl (item _) (by omega))).trans (by
            rw [op_and, decide_eq_true (by omega)]; rfl)
        exact (by simp only [Stmt.exec, List.set, this])
      · have e : setN (vs.take (k + 1)) = setN (vs.take k) ||| 2 ^ m := by
          rw [List.take_succ_eq_append_getElem hk, setN_snoc, hm]; rfl
        rw [exec_set, eval_op2 rfl ((eval_op1 (item _)).trans (op_bit m)), op_join, e]
        rfl)
  rw [List.take_length] at h1
  exact call_run (seq_run rfl h1) rfl

theorem setOf_some {n : Int} {vs : List Int} {v : Value} (h : components.setOf.call [.int n, ints vs] = some v) :
    Vars n vs ∧ v = .int (setN vs) := by
  have hv : Vars n vs := by
    obtain ⟨env, h, -⟩ := call_some h
    obtain ⟨e1, h1, h⟩ := seq_some h
    cases h1
    have := loop_inv (n := vs.length) (fun k e => (∃ x w, e = [.int n, ints vs, x, w]) ∧ ∀ j (h : j < vs.length), j < k → 0 < vs[j] ∧ vs[j] ≤ n)
      h (by ev []) ⟨⟨_, _, rfl⟩, fun j _ h => absurd h (Nat.not_lt_zero j)⟩ (by
        rintro k e e' hk ⟨⟨x, w, rfl⟩, ih⟩ h
        obtain ⟨e1, h1, h2⟩ := seq_some h
        obtain ⟨hq, rfl⟩ := require_some h1
        obtain ⟨y, -, rfl⟩ := set_some h2
        obtain ⟨h1, h2⟩ := and_true hq
        ev_at h1 [get_ints hk]
        ev_at h2 [get_ints hk]
        refine ⟨⟨_, _, rfl⟩, fun j hj hjk => ?_⟩
        by_cases e : j = k
        · subst e; exact ⟨h1, h2⟩
        · exact ih j hj (by omega))
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    exact this.2 j hj hj
  exact ⟨hv, Option.some.inj (h.symm.trans (setOf_run hv))⟩

def problemValue (n : Int) (cs : List (List Int)) (show_ : List Int) : Value := .list #[cnfValue n cs, ints show_]

/-- The number of ways to set the shown variables that are part of a model. -/
def projected (n : Nat) (cs : List (List Int)) (S : Nat) : Nat := (table n).countP (extB cs n S [])

theorem projectedCount_run {cs : List (List Int)} {vs : List Int} (hc : InScope n cs) (hv : Vars n vs) :
    components.projectedCount.call [problemValue n cs vs] = some (.int (projected n cs (setN vs))) := by
  refine call_run (e := [problemValue n cs vs, .int (setN vs)]) ?_
    ((eval_call (run := components.extendableCount.call) rfl (vs := [cnfValue n cs, .int (setN vs), ints []]) rfl).trans
      (extendableCount_run hc (by simp [Scope])))
  refine (exec_put _ _ _).trans ?_
  rw [eval_call (run := components.setOf.call) rfl (vs := [.int n, ints vs]) rfl, setOf_run hv]
  rfl

theorem projectedCount_some {cs : List (List Int)} {vs : List Int} {v} (hc : InScope n cs)
    (h : components.projectedCount.call [problemValue n cs vs] = some v) : Vars n vs ∧ v = .int (projected n cs (setN vs)) := by
  have hv : Vars n vs := by
    obtain ⟨env, h1, -⟩ := call_some h
    obtain ⟨x, hx, -⟩ := set_some h1
    exact (setOf_some ((eval_call (run := components.setOf.call) rfl (vs := [.int n, ints vs]) rfl).symm.trans hx)).1
  exact ⟨hv, Option.some.inj (h.symm.trans (projectedCount_run hc hv))⟩

/-! `settledCount` -/

def wayB (cs : List (List Int)) (n V W K : Nat) (b : List Bool) : Bool :=
  (table n).any fun r => settledB cs V K (ofRow r) && decide (cut n W (ofRow r) = b)

theorem settledWay_run {b : List Bool} {cs : List (List Int)} {V W K : Nat} (hc : InScope n cs) :
    components.settledWay.call [cnfValue n cs, .int V, .int W, .int K, rowsValue (table n), rowValue b] = some (.bool (wayB cs n V W K b)) := by
  refine (any_loop (table n) (fun r => settledB cs V K (ofRow r) && decide (cut n W (ofRow r) = b))
    (E := fun a w => [cnfValue n cs, .int V, .int W, .int K, rowsValue (table n), rowValue b, a, w])
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run rfl h) rfl
  · exact places
  · ev []
  · intro k h a
    have hm := List.getElem_mem h
    ev [get_rows h, show components.settledWay.calls[components.settled.pos]? = some components.settled.call from rfl, settled_run (table_length hm) hc,
      show components.settledWay.calls[components.restrict.pos]? = some components.restrict.call from rfl, restrict_run hm, row_inj]

theorem settledCount_run {cs : List (List Int)} {V W K : Nat} (hc : InScope n cs) :
    components.settledCount.call [cnfValue n cs, .int V, .int W, .int K] = some (.int ((table n).countP (wayB cs n V W K))) := by
  refine (count_loop (table n) (wayB cs n V W K)
    (E := fun a w => [cnfValue n cs, .int V, .int W, .int K, rowsValue (table n), a, w])
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run (e := [cnfValue n cs, .int V, .int W, .int K, rowsValue (table n), .int 0, .int 0]) ?_ (seq_run rfl h)) rfl
  · exact places
  · ev []
  · intro k h a
    ev [get_rows h, show components.settledCount.calls[components.settledWay.pos]? = some components.settledWay.call from rfl, settledWay_run hc]
  · rw [exec_put]; ev [components.settledCount, List.replicate, show components.settledCount.calls[cnf.assignments.pos]? = some cnf.assignments.call from rfl, assignments_run]

/-! `determines` -/

def agreeB (cs : List (List Int)) (n S O : Nat) (a : List Bool) : Bool :=
  (table n).all fun r => !cnf (ofRow r) cs || !decide (cut n S (ofRow r) = cut n S (ofRow a)) || decide (cut n O (ofRow r) = cut n O (ofRow a))

theorem agreeWith_run {cs : List (List Int)} {S O : Nat} {a : List Bool} (hc : InScope n cs) (ha : a ∈ table n) :
    components.agreeWith.call [cnfValue n cs, .int S, .int O, rowsValue (table n), rowValue a] = some (.bool (agreeB cs n S O a)) := by
  refine (all_loop (table n) (fun r => !cnf (ofRow r) cs || !decide (cut n S (ofRow r) = cut n S (ofRow a)) || decide (cut n O (ofRow r) = cut n O (ofRow a)))
    (E := fun x w => [cnfValue n cs, .int S, .int O, rowsValue (table n), rowValue a, x, w]) (b := true)
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run rfl h) rfl
  · exact places
  · ev []
  · intro k h b
    have hm := List.getElem_mem h
    ev [get_rows h, show components.agreeWith.calls[cnf.holds.pos]? = some cnf.holds.call from rfl, holds_run (table_length hm) hc,
      show components.agreeWith.calls[components.restrict.pos]? = some components.restrict.call from rfl, restrict_run hm, restrict_run ha, row_inj, Bool.or_assoc]

theorem determines_run {cs : List (List Int)} {S O : Nat} (hc : InScope n cs) :
    components.determines.call [cnfValue n cs, .int S, .int O] =
      some (.bool ((table n).all fun r => !cnf (ofRow r) cs || agreeB cs n S O r)) := by
  refine (all_loop (table n) (fun r => !cnf (ofRow r) cs || agreeB cs n S O r) (b := true)
    (E := fun a w => [cnfValue n cs, .int S, .int O, rowsValue (table n), a, w])
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run (e := [cnfValue n cs, .int S, .int O, rowsValue (table n), .int 0, .int 0]) ?_ (seq_run rfl h)) rfl
  · exact places
  · ev []
  · intro k h b
    have hm := List.getElem_mem h
    ev [get_rows h, show components.determines.calls[cnf.holds.pos]? = some cnf.holds.call from rfl, holds_run (table_length hm) hc,
      show components.determines.calls[components.agreeWith.pos]? = some components.agreeWith.call from rfl, agreeWith_run hc hm]
  · rw [exec_put]; ev [components.determines, List.replicate, show components.determines.calls[cnf.assignments.pos]? = some cnf.assignments.call from rfl, assignments_run]

theorem determines_iff {cs : List (List Int)} {S O : Nat} (hc : InScope n cs) :
    ((table n).all fun r => !cnf (ofRow r) cs || agreeB cs n S O r) = true ↔ Determines cs n S O := by
  simp only [agreeB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Determines]
  constructor
  · intro h σ τ hσ hτ ha
    obtain ⟨r, hr, er⟩ := table_all n σ
    obtain ⟨s, hs, es⟩ := table_all n τ
    have h1 := (h s hs).resolve_left (by rw [cnf_agree hc es, hτ]; simp) r hr
    rw [cnf_agree hc er, hσ] at h1
    have hS : cut n S (ofRow r) = cut n S (ofRow s) := cut_agree fun v hv => by rw [er v hv.1 hv.2.1, es v hv.1 hv.2.1]; exact ha v hv
    have := agree_of_cut (h1.resolve_left fun h => h.elim (by simp) fun h => h hS)
    exact fun v hv => by rw [← er v hv.1 hv.2.1, ← es v hv.1 hv.2.1]; exact this v hv
  · intro h s hs
    cases e : cnf (ofRow s) cs
    · exact .inl rfl
    refine .inr fun r hr => ?_
    cases e' : cnf (ofRow r) cs
    · exact .inl (.inl rfl)
    by_cases hS : cut n S (ofRow r) = cut n S (ofRow s)
    · exact .inr (cut_agree (h _ _ e' e (agree_of_cut hS)))
    · exact .inl (.inr hS)

end Cert.Components
