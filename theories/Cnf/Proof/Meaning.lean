import Cnf.Proof.Rows
import ProofKit.Steps
/-
What the definitions in `cnf.lib` compute.
-/
namespace Cert.Cnf
open Cert Cert.Count

set_option linter.unusedSimpArgs false

load_library cnf

/-! Data -/

def ints (c : List Int) : Value := .list (c.map Value.int).toArray
def cls (cs : List (List Int)) : Value := .list (cs.map ints).toArray
def cnfValue (n : Int) (cs : List (List Int)) : Value := .list #[.int n, cls cs]

theorem push_ints (xs : List Int) (x : Int) : Op2.eval .push (ints xs) (.int x) = some (ints (xs ++ [x])) := by
  simp [ints, op_push]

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

theorem get_cls_some {ds : List (List Int)} {i v} (h : Op2.eval .get (cls ds) i = some v) : ∃ d ∈ ds, v = ints d := by
  obtain ⟨xs, m, e, rfl, h⟩ := get_some h
  cases e
  obtain ⟨d, hd, e⟩ := List.mem_map.mp (List.mem_of_getElem? (by simpa using h))
  exact ⟨d, hd, e.symm⟩

theorem cls_get {cs : List (List Int)} {i v} (h : Op2.eval .get (cls cs) i = some v) :
    ∃ m : Nat, i = .int m ∧ ∃ c, cs[m]? = some c ∧ v = ints c := by
  obtain ⟨xs, m, e, rfl, h⟩ := get_some h
  cases e
  rw [List.getElem?_toArray, List.getElem?_map] at h
  cases hb : cs[m]? with
  | none => rw [hb] at h; cases h
  | some b => rw [hb] at h; cases h; exact ⟨m, rfl, b, hb, rfl⟩

theorem ints_get {c : List Int} {i v} (h : Op2.eval .get (ints c) i = some v) :
    ∃ m : Nat, i = .int m ∧ ∃ l, c[m]? = some l ∧ v = .int l := by
  obtain ⟨xs, m, e, rfl, h⟩ := get_some h
  cases e
  rw [List.getElem?_toArray, List.getElem?_map] at h
  cases hb : c[m]? with
  | none => rw [hb] at h; cases h
  | some b => rw [hb] at h; cases h; exact ⟨m, rfl, b, hb, rfl⟩

/-- Evaluates an expression on variables that are written down. -/
macro "ev" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [Expr.eval, op_not, op_len, op_bit, op_add, op_mul, op_lt, op_eq, op_and, op_or, op_meet, op_join, op_get, op_push,
    op_cat, op_fill, get0, get1, get2, get3, get4, len_ints, len_cls, len_rows, len_row, get_size, get_clauses, $ts,*])

/-- As `ev`, at a hypothesis. -/
macro "ev_at" h:ident "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [Expr.eval, op_not, op_len, op_bit, op_add, op_mul, op_lt, op_eq, op_and, op_or, op_meet, op_join, op_get, op_push,
    op_cat, op_fill, get0, get1, get2, get3, get4, len_ints, len_cls, len_rows, len_row, get_size, get_clauses, $ts,*] at $h:ident)

/-! The definitions, one after the other -/

theorem assignments_run (n : Nat) : cnf.assignments.call [.int n] = some (rowsValue (table n)) := by
  have hreq : (Stmt.require (.op1 .not (.op2 .lt (.var 0) (.const (.int 0))))).exec cnf.assignments.calls [.int n, .int 0, .int 0, .int 0, .int 0] =
      some [.int n, .int 0, .int 0, .int 0, .int 0] := by
    simp [Stmt.exec, Expr.eval, Op1.eval, Op2.eval, show ¬ (n : Int) < 0 by omega]
  let t (k : Nat) : List (List Bool) := (rows k).map (false :: ·)
  have step (k) : (t k).flatMap (fun r => [r ++ [false], r ++ [true]]) = t (k + 1) := by
    simp only [t, rows, List.flatMap_map, List.map_flatMap]; rfl
  obtain ⟨e, h1, w1, w2, w3, h2⟩ := loop_total (C := cnf.assignments.calls) (n := n)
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
      obtain ⟨w, h1⟩ := fold_loop (C := cnf.assignments.calls) (t k) (fun b r => b ++ [r ++ [false], r ++ [true]]) rowsValue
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

theorem inScope_run (n : Int) (c : List Int) : cnf.inScope.call [.int n, ints c] = some (.bool (scopeB n c)) := by
  refine (all_loop c (fun l => (!decide (l = 0)) && !decide (l < -n) && !decide (n < l))
    (E := fun a w => [.int n, ints c, a, w]) (b := true) (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run rfl h) rfl
  · exact places
  · ev []
  · intro k h b; ev [get_ints h, Bool.and_assoc]

def wellFormedB (n : Int) (cs : List (List Int)) : Bool := !decide (n < 0) && cs.all (scopeB n)

theorem wellFormedB_iff {n : Int} {cs : List (List Int)} : wellFormedB n cs = true ↔ ∃ m : Nat, n = m ∧ InScope m cs := by
  simp only [wellFormedB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true]
  constructor
  · rintro ⟨h, h'⟩
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
    exact ⟨m, rfl, fun c hc => scopeB_iff.mp (h' c hc)⟩
  · rintro ⟨m, rfl, h⟩
    exact ⟨by omega, fun c hc => scopeB_iff.mpr (h c hc)⟩

theorem wellFormed_run (n : Int) (cs : List (List Int)) : cnf.wellFormed.call [cnfValue n cs] = some (.bool (wellFormedB n cs)) := by
  refine (all_loop cs (scopeB n) (E := fun a w => [cnfValue n cs, a, w]) (b := !decide (n < 0)) (w := .int 0) ?_ ?_ ?_).elim
    fun w h => call_run (seq_run ?_ h) rfl
  · exact places
  · ev []
  · intro k h b; ev [get_cls h, show cnf.wellFormed.calls[cnf.inScope.pos]? = some cnf.inScope.call from rfl, inScope_run]
  · rw [exec_put]; ev [cnf.wellFormed, List.replicate]

variable {n : Nat}

theorem litHolds_run {r : List Bool} {l : Int} (hr : r.length = n + 1) (hl : l.natAbs ≤ n) :
    cnf.litHolds.call [.int l, rowValue r] = some (.bool (lit (ofRow r) l)) := by
  have get := get_row (r := r) (k := l.natAbs) (by omega)
  unfold cnf.litHolds.call Fn.run cnf.litHolds lit
  by_cases h : l < 0
  · have e : -l = (l.natAbs : Nat) := by omega
    ev [Stmt.exec, List.replicate, h, update, Value.put, e, get]
  · have e : l = (l.natAbs : Nat) := by omega
    rw [← e] at get
    ev [Stmt.exec, List.replicate, h, update, Value.put, get]

theorem clauseHolds_run {r : List Bool} {c : List Int} (hr : r.length = n + 1) (hc : Scope n c) :
    cnf.clauseHolds.call [ints c, rowValue r] = some (.bool (clause (ofRow r) c)) := by
  refine (any_loop c (lit (ofRow r)) (E := fun a w => [ints c, rowValue r, a, w]) (w := .int 0) ?_ ?_ ?_).elim
    fun w h => call_run (seq_run rfl h) rfl
  · exact places
  · ev []
  · intro k h b
    ev [get_ints h, show cnf.clauseHolds.calls[cnf.litHolds.pos]? = some cnf.litHolds.call from rfl, litHolds_run hr (hc _ (List.getElem_mem h)).2]

theorem holds_run {r : List Bool} {cs : List (List Int)} (hr : r.length = n + 1) (hc : InScope n cs) :
    cnf.holds.call [cls cs, rowValue r] = some (.bool (cnf (ofRow r) cs)) := by
  refine (all_loop cs (clause (ofRow r)) (E := fun a w => [cls cs, rowValue r, a, w]) (b := true) (w := .int 0) ?_ ?_ ?_).elim
    fun w h => call_run (seq_run rfl h) rfl
  · exact places
  · ev []
  · intro k h b
    ev [get_cls h, show cnf.holds.calls[cnf.clauseHolds.pos]? = some cnf.clauseHolds.call from rfl, clauseHolds_run hr (hc _ (List.getElem_mem h))]

theorem count_run {cs : List (List Int)} (hc : InScope n cs) :
    cnf.count.call [cnfValue n cs] = some (.int ((table n).countP fun r => cnf (ofRow r) cs)) := by
  refine (count_loop (table n) (fun r => cnf (ofRow r) cs) (E := fun a w => [cnfValue n cs, rowsValue (table n), a, w])
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run (e := [cnfValue n cs, rowsValue (table n), .int 0, .int 0]) ?_ (seq_run rfl h)) rfl
  · exact places
  · ev []
  · intro k h a
    ev [get_rows h, show cnf.count.calls[cnf.holds.pos]? = some cnf.holds.call from rfl, holds_run (table_length (List.getElem_mem h)) hc]
  · rw [exec_put]; ev [cnf.count, List.replicate, show cnf.count.calls[cnf.assignments.pos]? = some cnf.assignments.call from rfl, assignments_run]

theorem entails_run {cs ds : List (List Int)} (hc : InScope n cs) (hd : InScope n ds) :
    cnf.entails.call [cnfValue n cs, cls ds] = some (.bool ((table n).all fun r => !cnf (ofRow r) cs || cnf (ofRow r) ds)) := by
  refine (all_loop (table n) (fun r => !cnf (ofRow r) cs || cnf (ofRow r) ds) (b := true)
    (E := fun a w => [cnfValue n cs, cls ds, rowsValue (table n), a, w])
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run (e := [cnfValue n cs, cls ds, rowsValue (table n), .int 0, .int 0]) ?_ (seq_run rfl h)) rfl
  · exact places
  · ev []
  · intro k h a
    ev [get_rows h, show cnf.entails.calls[cnf.holds.pos]? = some cnf.holds.call from rfl, holds_run (table_length (List.getElem_mem h)) hc,
      holds_run (table_length (List.getElem_mem h)) hd]
  · rw [exec_put]; ev [cnf.entails, List.replicate, show cnf.entails.calls[cnf.assignments.pos]? = some cnf.assignments.call from rfl, assignments_run]

end Cert.Cnf
