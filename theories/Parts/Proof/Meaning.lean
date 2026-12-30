import Parts.Proof.Rows
import Parts.Proof.Steps
/-
What the definitions in `parts.lib` compute.
-/
namespace Cert.Parts
open Cert Cert.Count

set_option linter.unusedSimpArgs false

load_library parts

/-! Data -/

def ints (c : List Int) : Value := .list (c.map Value.int).toArray
def cls (cs : List (List Int)) : Value := .list (cs.map ints).toArray
def cnfValue (n : Int) (cs : List (List Int)) : Value := .list #[.int n, cls cs]

def InScope (n : Nat) (cs : List (List Int)) : Prop := ∀ c ∈ cs, Scope n c

theorem ints_inj {a b : List Int} (h : ints a = ints b) : a = b :=
  map_inj (fun h => Value.int.inj h) (by simpa [ints] using h)
theorem cls_inj {a b : List (List Int)} (h : cls a = cls b) : a = b := map_inj ints_inj (by simpa [cls] using h)
theorem cnf_inj {n m cs ds} (h : cnfValue n cs = cnfValue m ds) : n = m ∧ cs = ds := by
  simp only [cnfValue, Value.list.injEq, Array.mk.injEq, List.cons.injEq, Value.int.injEq, and_true] at h
  exact ⟨h.1, cls_inj (by simpa using h.2)⟩

theorem row_inj {r s : List Bool} : rowValue r = rowValue s ↔ r = s :=
  ⟨fun h => map_inj (fun h => Value.bool.inj h) (by simpa [rowValue] using h), fun h => h ▸ rfl⟩

/-! How to read them -/

theorem len_ints (c : List Int) : Op1.eval .len (ints c) = some (.int c.length) := by simp [Op1.eval, ints]
theorem len_cls (cs : List (List Int)) : Op1.eval .len (cls cs) = some (.int cs.length) := by simp [Op1.eval, cls]
theorem len_rows (rs : List (List Bool)) : Op1.eval .len (rowsValue rs) = some (.int rs.length) := by simp [Op1.eval, rowsValue]
theorem len_row (r : List Bool) : Op1.eval .len (rowValue r) = some (.int r.length) := by simp [Op1.eval, rowValue]
theorem get_ints {c : List Int} {k : Nat} (h : k < c.length) : Op2.eval .get (ints c) (.int k) = some (.int c[k]) := get_map _ _ h
theorem get_cls {cs : List (List Int)} {k : Nat} (h : k < cs.length) : Op2.eval .get (cls cs) (.int k) = some (ints cs[k]) := get_map _ _ h
theorem get_rows {rs : List (List Bool)} {k : Nat} (h : k < rs.length) : Op2.eval .get (rowsValue rs) (.int k) = some (rowValue rs[k]) :=
  get_map _ _ h
theorem get_row {r : List Bool} {k : Nat} (h : k < r.length) : Op2.eval .get (rowValue r) (.int k) = some (.bool (ofRow r k)) := row_get h
theorem get_size (n cs) : Op2.eval .get (cnfValue n cs) (.int 0) = some (.int n) := rfl
theorem get_clauses (n cs) : Op2.eval .get (cnfValue n cs) (.int 1) = some (cls cs) := rfl

/-- Evaluates an expression on variables that are written down. -/
macro "ev" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [Expr.eval, op_not, op_len, op_bit, op_add, op_mul, op_lt, op_eq, op_and, op_or, op_meet, op_join, op_get, op_push,
    op_cat, op_fill, get0, get1, get2, get3, get4, len_ints, len_cls, len_rows, len_row, get_size, get_clauses, $ts,*])

/-! The definitions, one after the other -/

theorem assignments_run (n : Nat) : parts.assignments.call [.int n] = some (rowsValue (table n)) := by
  have hreq : (Stmt.require (.op1 .not (.op2 .lt (.var 0) (.const (.int 0))))).exec parts.assignments.calls [.int n, .int 0, .int 0, .int 0, .int 0] =
      some [.int n, .int 0, .int 0, .int 0, .int 0] := by
    simp [Stmt.exec, Expr.eval, Op1.eval, Op2.eval, show ¬ (n : Int) < 0 by omega]
  let t (k : Nat) : List (List Bool) := (rows k).map (false :: ·)
  have step (k) : (t k).flatMap (fun r => [r ++ [false], r ++ [true]]) = t (k + 1) := by
    simp only [t, rows, List.flatMap_map, List.map_flatMap]; rfl
  obtain ⟨e, h1, w1, w2, w3, h2⟩ := loop_total (C := parts.assignments.calls) (n := n)
    (s := 2) (bound := .var 0) (body := .seq (.set 3 noPath (.const (.list #[]))) (.seq
      (.loop 4 (.op1 .len (.var 1)) (.set 3 noPath (.op2 .push (.op2 .push (.var 3)
        (.op2 .push (.op2 .get (.var 1) (.var 4)) (.const (.bool false))))
        (.op2 .push (.op2 .get (.var 1) (.var 4)) (.const (.bool true))))))
      (.set 1 noPath (.var 3))))
    (env := [.int n, rowsValue (t 0), .int 0, .int 0, .int 0])
    (fun k e => ∃ w1 w2 w3, e = [.int n, rowsValue (t k), w1, w2, w3])
    rfl ⟨_, _, _, rfl⟩
    (by
      rintro k e hk ⟨w1, w2, w3, rfl⟩
      obtain ⟨w, h1⟩ := fold_loop (C := parts.assignments.calls) (t k) (fun b r => b ++ [r ++ [false], r ++ [true]]) rowsValue
        (E := fun a w => [.int n, rowsValue (t k), .int k, a, w]) (s := 3) (i := 4) (b := []) (w := w3) (bound := .op1 .len (.var 1))
        (e := .op2 .push (.op2 .push (.var 3)
          (.op2 .push (.op2 .get (.var 1) (.var 4)) (.const (.bool false))))
          (.op2 .push (.op2 .get (.var 1) (.var 4)) (.const (.bool true))))
        places (by ev [])
        (fun j hj b => by ev [get_rows hj, rowValue]; simp [rowsValue, rowValue, op_push])
      have : ∀ (rs acc : List (List Bool)), rs.foldl (fun b r => b ++ [r ++ [false], r ++ [true]]) acc =
          acc ++ rs.flatMap fun r => [r ++ [false], r ++ [true]] := by
        intro rs; induction rs with
        | nil => simp
        | cons r rs ih => intro acc; simp [ih]
      rw [this, List.nil_append, step] at h1
      exact ⟨_, seq_run rfl (seq_run h1 rfl), .int k, rowsValue (t (k + 1)), w, rfl⟩)
  subst h2
  exact call_run (seq_run hreq (seq_run rfl h1)) rfl

def scopeB (n : Int) (c : List Int) : Bool := c.all fun l => (!decide (l = 0)) && !decide (l < -n) && !decide (n < l)

theorem scopeB_iff {n : Nat} {c : List Int} : scopeB n c = true ↔ Scope n c := by
  simp only [scopeB, List.all_eq_true, Scope, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  exact forall_congr' fun l => forall_congr' fun _ => by omega

theorem inScope_run (n : Int) (c : List Int) : parts.inScope.call [.int n, ints c] = some (.bool (scopeB n c)) := by
  refine (all_loop c (fun l => (!decide (l = 0)) && !decide (l < -n) && !decide (n < l))
    (E := fun a w => [.int n, ints c, a, w]) (b := true) (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run rfl h) rfl
  · exact places
  · ev []
  · intro k h b; ev [get_ints h, Bool.and_assoc]

def properB (n : Int) (cs : List (List Int)) : Bool := !decide (n < 0) && cs.all (scopeB n)

theorem properB_iff {n : Int} {cs : List (List Int)} : properB n cs = true ↔ ∃ m : Nat, n = m ∧ InScope m cs := by
  simp only [properB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true]
  constructor
  · rintro ⟨h, h'⟩
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
    exact ⟨m, rfl, fun c hc => scopeB_iff.mp (h' c hc)⟩
  · rintro ⟨m, rfl, h⟩
    exact ⟨by omega, fun c hc => scopeB_iff.mpr (h c hc)⟩

theorem proper_run (n : Int) (cs : List (List Int)) : parts.proper.call [cnfValue n cs] = some (.bool (properB n cs)) := by
  refine (all_loop cs (scopeB n) (E := fun a w => [cnfValue n cs, a, w]) (b := !decide (n < 0)) (w := .int 0) ?_ ?_ ?_).elim
    fun w h => call_run (seq_run ?_ h) rfl
  · exact places
  · ev []
  · intro k h b; ev [get_cls h, show parts.proper.calls[1]? = some parts.inScope.call from rfl, inScope_run]
  · rw [exec_put]; ev [parts.proper, List.replicate]

variable {n : Nat}

theorem litHolds_run {r : List Bool} {l : Int} (hr : r.length = n + 1) (hl : l.natAbs ≤ n) :
    parts.litHolds.call [.int l, rowValue r] = some (.bool (lit (ofRow r) l)) := by
  have get := get_row (r := r) (k := l.natAbs) (by omega)
  unfold parts.litHolds.call Fn.run parts.litHolds lit
  by_cases h : l < 0
  · have e : -l = (l.natAbs : Nat) := by omega
    ev [Stmt.exec, List.replicate, h, update, Value.put, e, get]
  · have e : l = (l.natAbs : Nat) := by omega
    rw [← e] at get
    ev [Stmt.exec, List.replicate, h, update, Value.put, get]

theorem clauseHolds_run {r : List Bool} {c : List Int} (hr : r.length = n + 1) (hc : Scope n c) :
    parts.clauseHolds.call [ints c, rowValue r] = some (.bool (clause (ofRow r) c)) := by
  refine (any_loop c (lit (ofRow r)) (E := fun a w => [ints c, rowValue r, a, w]) (w := .int 0) ?_ ?_ ?_).elim
    fun w h => call_run (seq_run rfl h) rfl
  · exact places
  · ev []
  · intro k h b
    ev [get_ints h, show parts.clauseHolds.calls[3]? = some parts.litHolds.call from rfl, litHolds_run hr (hc _ (List.getElem_mem h)).2]

theorem holds_run {r : List Bool} {cs : List (List Int)} (hr : r.length = n + 1) (hc : InScope n cs) :
    parts.holds.call [cls cs, rowValue r] = some (.bool (cnf (ofRow r) cs)) := by
  refine (all_loop cs (clause (ofRow r)) (E := fun a w => [cls cs, rowValue r, a, w]) (b := true) (w := .int 0) ?_ ?_ ?_).elim
    fun w h => call_run (seq_run rfl h) rfl
  · exact places
  · ev []
  · intro k h b
    ev [get_cls h, show parts.holds.calls[4]? = some parts.clauseHolds.call from rfl, clauseHolds_run hr (hc _ (List.getElem_mem h))]

theorem count_run {cs : List (List Int)} (hc : InScope n cs) :
    parts.count.call [cnfValue n cs] = some (.int ((table n).countP fun r => cnf (ofRow r) cs)) := by
  refine (count_loop (table n) (fun r => cnf (ofRow r) cs) (E := fun a w => [cnfValue n cs, rowsValue (table n), a, w])
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run (e := [cnfValue n cs, rowsValue (table n), .int 0, .int 0]) ?_ (seq_run rfl h)) rfl
  · exact places
  · ev []
  · intro k h a
    ev [get_rows h, show parts.count.calls[5]? = some parts.holds.call from rfl, holds_run (table_length (List.getElem_mem h)) hc]
  · rw [exec_put]; ev [parts.count, List.replicate, show parts.count.calls[0]? = some parts.assignments.call from rfl, assignments_run]

theorem follow_run {cs ds : List (List Int)} (hc : InScope n cs) (hd : InScope n ds) :
    parts.follow.call [cnfValue n cs, cls ds] = some (.bool ((table n).all fun r => !cnf (ofRow r) cs || cnf (ofRow r) ds)) := by
  refine (all_loop (table n) (fun r => !cnf (ofRow r) cs || cnf (ofRow r) ds) (b := true)
    (E := fun a w => [cnfValue n cs, cls ds, rowsValue (table n), a, w])
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run (e := [cnfValue n cs, cls ds, rowsValue (table n), .int 0, .int 0]) ?_ (seq_run rfl h)) rfl
  · exact places
  · ev []
  · intro k h a
    ev [get_rows h, show parts.follow.calls[5]? = some parts.holds.call from rfl, holds_run (table_length (List.getElem_mem h)) hc,
      holds_run (table_length (List.getElem_mem h)) hd]
  · rw [exec_put]; ev [parts.follow, List.replicate, show parts.follow.calls[0]? = some parts.assignments.call from rfl, assignments_run]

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

theorem has_run (V i : Nat) : parts.has.call [.int V, .int i] = some (.bool (V.testBit i)) := by
  refine call_run rfl ?_
  simp only [parts.has, List.replicate, List.append_nil, Expr.eval, List.getElem?_cons_zero, List.getElem?_cons_succ, op_bit, op_meet,
    op_eq, op_not, Value.int.injEq]
  have : ((V &&& 2 ^ i : Nat) : Int) = 0 ↔ V.testBit i = false := by rw [← and_bit]; omega
  have : decide (((V &&& 2 ^ i : Nat) : Int) = 0) = !V.testBit i := by
    cases e : V.testBit i
    · exact decide_eq_true (this.mpr e)
    · exact decide_eq_false fun h => by rw [this.mp h] at e; cases e
  rw [this, Bool.not_not]

theorem only_run {r : List Bool} (hr : r ∈ table n) (V : Nat) :
    parts.only.call [rowValue r, .int V] = some (rowValue (cut n V (ofRow r))) := by
  refine (push_loop (List.range r.length) (fun v => .bool (ofRow r v && V.testBit v)) (E := fun a w => [rowValue r, .int V, a, w])
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run rfl h) ?_
  · exact places
  · ev []
  · intro k h a
    have h : k < r.length := by simpa using h
    ev [get_row h, show parts.only.calls[9]? = some parts.has.call from rfl, has_run]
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
    parts.fixes.call [.int l, .int V, rowValue r] = some (.bool (V.testBit l.natAbs && lit (ofRow r) l)) := by
  have c0 : parts.fixes.calls[9]? = some parts.has.call := rfl
  have c1 : parts.fixes.calls[3]? = some parts.litHolds.call := rfl
  have run := has_run V l.natAbs
  unfold parts.fixes.call Fn.run parts.fixes
  by_cases h : l < 0
  · have e : -l = (l.natAbs : Nat) := by omega
    ev [Stmt.exec, List.replicate, h, update, Value.put, c0, c1, litHolds_run hr hl, e, run]
  · have e : l = (l.natAbs : Nat) := by omega
    rw [← e] at run
    ev [Stmt.exec, List.replicate, h, update, Value.put, c0, c1, litHolds_run hr hl, run]

theorem fixesOne_run {r : List Bool} {c : List Int} {V : Nat} (hr : r.length = n + 1) (hc : Scope n c) :
    parts.fixesOne.call [ints c, .int V, rowValue r] = some (.bool (c.any fun l => V.testBit l.natAbs && lit (ofRow r) l)) := by
  refine (any_loop c (fun l => V.testBit l.natAbs && lit (ofRow r) l) (E := fun a w => [ints c, .int V, rowValue r, a, w])
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run rfl h) rfl
  · exact places
  · ev []
  · intro k h b
    have := hc _ (List.getElem_mem h)
    ev [get_ints h, show parts.fixesOne.calls[11]? = some parts.fixes.call from rfl, fixes_run hr this.2]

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
    parts.settled.call [cnfValue n cs, .int V, .int K, rowValue r] = some (.bool (settledB cs V K (ofRow r))) := by
  refine (all_loop (List.range cs.length) (fun i => !K.testBit i || (cs.getD i []).any fun l => V.testBit l.natAbs && lit (ofRow r) l)
    (b := true) (E := fun a w => [cnfValue n cs, .int V, .int K, rowValue r, a, w])
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run rfl h) rfl
  · exact places
  · ev []
  · intro k h b
    have h : k < cs.length := by simpa using h
    ev [get_cls h, show parts.settled.calls[9]? = some parts.has.call from rfl, has_run,
      show parts.settled.calls[12]? = some parts.fixesOne.call from rfl, fixesOne_run hr (hc _ (List.getElem_mem h)), h]

def extB (cs : List (List Int)) (n V : Nat) (outer : List Int) (b : List Bool) : Bool :=
  (table n).any fun r => (cnf (ofRow r) cs && !clause (ofRow r) outer) && decide (cut n V (ofRow r) = b)

theorem extensible_run {b : List Bool} {cs : List (List Int)} {V : Nat} {outer : List Int} (hc : InScope n cs) (ho : Scope n outer) :
    parts.extensible.call [cnfValue n cs, .int V, ints outer, rowsValue (table n), rowValue b] = some (.bool (extB cs n V outer b)) := by
  refine (any_loop (table n) (fun r => (cnf (ofRow r) cs && !clause (ofRow r) outer) && decide (cut n V (ofRow r) = b))
    (E := fun a w => [cnfValue n cs, .int V, ints outer, rowsValue (table n), rowValue b, a, w])
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run rfl h) rfl
  · exact places
  · ev []
  · intro k h a
    have hm := List.getElem_mem h
    ev [get_rows h, show parts.extensible.calls[5]? = some parts.holds.call from rfl, holds_run (table_length hm) hc,
      show parts.extensible.calls[4]? = some parts.clauseHolds.call from rfl, clauseHolds_run (table_length hm) ho,
      show parts.extensible.calls[10]? = some parts.only.call from rfl, only_run hm, row_inj]

theorem extendable_run {cs : List (List Int)} {V : Nat} {outer : List Int} (hc : InScope n cs) (ho : Scope n outer) :
    parts.extendable.call [cnfValue n cs, .int V, ints outer] = some (.int ((table n).countP (extB cs n V outer))) := by
  refine (count_loop (table n) (extB cs n V outer) (E := fun a w => [cnfValue n cs, .int V, ints outer, rowsValue (table n), a, w])
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run (e := [cnfValue n cs, .int V, ints outer, rowsValue (table n), .int 0, .int 0]) ?_ (seq_run rfl h)) rfl
  · exact places
  · ev []
  · intro k h a
    ev [get_rows h, show parts.extendable.calls[14]? = some parts.extensible.call from rfl, extensible_run hc ho]
  · rw [exec_put]; ev [parts.extendable, List.replicate, show parts.extendable.calls[0]? = some parts.assignments.call from rfl, assignments_run]

theorem settling_run {cs : List (List Int)} {V K : Nat} (hc : InScope n cs) :
    parts.settling.call [cnfValue n cs, .int V, .int K] =
      some (.int ((table n).countP fun r => decide (cut n V (ofRow r) = r) && settledB cs V K (ofRow r))) := by
  refine (count_loop (table n) (fun r => decide (cut n V (ofRow r) = r) && settledB cs V K (ofRow r))
    (E := fun a w => [cnfValue n cs, .int V, .int K, rowsValue (table n), a, w])
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run (e := [cnfValue n cs, .int V, .int K, rowsValue (table n), .int 0, .int 0]) ?_ (seq_run rfl h)) rfl
  · exact places
  · ev []
  · intro k h a
    have hm := List.getElem_mem h
    ev [get_rows h, show parts.settling.calls[10]? = some parts.only.call from rfl, only_run hm, row_inj,
      show parts.settling.calls[13]? = some parts.settled.call from rfl, settled_run (table_length hm) hc]
  · rw [exec_put]; ev [parts.settling, List.replicate, show parts.settling.calls[0]? = some parts.assignments.call from rfl, assignments_run]

end Cert.Parts
