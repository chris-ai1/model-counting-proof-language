import Cert.Load
import Cert.Loops
import Cert.Count.Math
import Cert.Count.Data
/-
What the definitions in `count.lib` compute: `count` gives the count of a CNF, and refuses if a
clause has a variable that is not in the formula. So data has the type `Counted` exactly if it is a CNF with its count.
-/
namespace Cert.Count
open Cert

set_option linter.unusedSimpArgs false

load_library count

/-! Assignments as data: the values of the variables 0, 1, .. -/

def rowValue (r : List Bool) : Value := .list (r.map Value.bool).toArray
def rowsValue (rs : List (List Bool)) : Value := .list (rs.map rowValue).toArray
def ofRow (r : List Bool) : Assignment := fun i => r.getD i false

def rows : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (rows n).flatMap fun r => [r ++ [false], r ++ [true]]

theorem rows_length {n : Nat} : ∀ {r}, r ∈ rows n → r.length = n := by
  induction n with
  | zero => intro r h; simp [rows] at h; simp [h]
  | succ n ih =>
    intro r h
    obtain ⟨r', h', h⟩ := List.mem_flatMap.mp h
    have := ih h'
    simp at h
    rcases h with rfl | rfl <;> simp [this]

theorem rows_pos (n : Nat) : 0 < (rows n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨r, h⟩ := List.exists_mem_of_length_pos ih
    exact List.length_pos_of_mem (List.mem_flatMap.mpr ⟨r, h, List.mem_cons_self⟩)

theorem ofRow_append (r : List Bool) (b : Bool) : ofRow (r ++ [b]) = upd (ofRow r) r.length b := by
  funext i
  simp only [ofRow, upd, List.getD_eq_getElem?_getD]
  by_cases h : i < r.length
  · rw [List.getElem?_append_left h, ite_eq_right (by omega)]
  · rw [List.getElem?_append_right (by omega)]
    by_cases e : i = r.length
    · simp [e]
    · rw [ite_eq_right e, List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem count_rows (n : Nat) : ∀ f : Assignment → Bool,
    (rows n).countP (fun r => f (ofRow r)) = Cert.count n f (fun _ => false) := by
  induction n with
  | zero =>
    intro f
    have : ofRow [] = fun _ => false := rfl
    simp [rows, Cert.count, this, List.countP_cons]
  | succ n ih =>
    intro f
    rw [count_succ, ← ih, ← ih]
    have : ∀ rs : List (List Bool), (∀ r ∈ rs, r.length = n) →
        (rs.flatMap fun r => [r ++ [false], r ++ [true]]).countP (fun r => f (ofRow r)) =
        rs.countP (fun r => f (upd (ofRow r) n false)) + rs.countP (fun r => f (upd (ofRow r) n true)) := by
      intro rs
      induction rs with
      | nil => intro _; rfl
      | cons r rs ih =>
        intro h
        have h1 := h r List.mem_cons_self
        have h2 := ih fun r' hr => h r' (List.mem_cons_of_mem _ hr)
        simp only [List.flatMap_cons, List.countP_append, List.countP_cons, List.countP_nil, ofRow_append, h1, h2]
        omega
    exact this _ fun r h => rows_length h

variable {C : Calls}

/-! Data of the types `Lit`, `list(Lit)`, .. before it is known that the variables are in scope -/

abbrev RawLit := Int × Bool
def rawLit (l : RawLit) : Value := .list #[.int l.1, .bool l.2]
def rawClause (c : List RawLit) : Value := .list (c.map rawLit).toArray
def rawClauses (cs : List (List RawLit)) : Value := .list (cs.map rawClause).toArray

theorem lit_ok {v : Value} : count.Lit.Ok C v ↔ ∃ l, v = rawLit l := by
  constructor
  · rintro ⟨x, _, rfl, ⟨i, rfl⟩, y, _, e, ⟨b, rfl⟩, e'⟩
    cases e; cases e'
    exact ⟨(i, b), rfl⟩
  · rintro ⟨⟨i, b⟩, rfl⟩
    exact ⟨_, _, rfl, ⟨i, rfl⟩, _, _, rfl, ⟨b, rfl⟩, rfl⟩

theorem list_ok {α} {t : Ty} {f : α → Value} (h : ∀ v, t.Ok C v ↔ ∃ a, v = f a) (v : Value) :
    (Ty.list t).Ok C v ↔ ∃ as : List α, v = .list (as.map f).toArray := by
  constructor
  · rintro ⟨xs, rfl, hx⟩
    obtain ⟨as, e⟩ := exists_map (f := f) (xs := xs.toList) fun x hm => (h x).mp (hx x (Array.mem_toList_iff.mp hm))
    exact ⟨as, by rw [← e]⟩
  · rintro ⟨as, rfl⟩
    refine ⟨_, rfl, fun x hx => (h x).mpr ?_⟩
    obtain ⟨a, _, e⟩ := List.mem_map.mp (List.mem_toArray.mp hx)
    exact ⟨a, e.symm⟩

theorem clause_ok (v : Value) : (Ty.list count.Lit).Ok C v ↔ ∃ c, v = rawClause c := list_ok (fun _ => lit_ok) v
theorem clauses_ok (v : Value) : (Ty.list (.list count.Lit)).Ok C v ↔ ∃ cs, v = rawClauses cs := list_ok clause_ok v

theorem formula_ok {v : Value} : count.Formula.Ok C v ↔ ∃ n cs, v = .list #[.int n, rawClauses cs] := by
  constructor
  · rintro ⟨x, _, rfl, ⟨n, rfl⟩, y, _, e, hy, e'⟩
    cases e; cases e'
    obtain ⟨cs, rfl⟩ := (clauses_ok _).mp hy
    exact ⟨n, cs, rfl⟩
  · rintro ⟨n, cs, rfl⟩
    exact ⟨_, _, rfl, ⟨n, rfl⟩, _, _, rfl, (clauses_ok _).mpr ⟨cs, rfl⟩, rfl⟩

def rawOf (l : Lit) : RawLit := (l.var, l.positive)
theorem raw_clause (c : List Lit) : clauseValue c = rawClause (c.map rawOf) := by simp [clauseValue, rawClause]; intro l _; rfl
theorem raw_clauses (cs : List (List Lit)) : clausesValue cs = rawClauses (cs.map (·.map rawOf)) := by
  simp only [clausesValue, rawClauses, List.map_map]
  congr 3
  funext c
  exact raw_clause c

theorem formula_value_ok (F : Formula) : count.Formula.Ok C F.value :=
  formula_ok.mpr ⟨_, _, by rw [Formula.value, raw_clauses]⟩

def RawIn (n : Nat) (l : RawLit) : Prop := 0 ≤ l.1 ∧ l.1 < n

theorem raw_in {n : Nat} {c : List RawLit} (h : ∀ l ∈ c, RawIn n l) :
    ∃ c' : List Lit, rawClause c = clauseValue c' ∧ ∀ l ∈ c', l.var < n := by
  refine ⟨c.map fun l => ⟨l.1.toNat, l.2⟩, ?_, ?_⟩
  · simp only [rawClause, clauseValue, List.map_map]
    congr 2
    apply List.map_congr_left
    intro l hl
    have := (h l hl).1
    simp only [Function.comp_apply, rawLit, Lit.value, Int.toNat_of_nonneg this]
  · intro l hl
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
    have := h l' hl'
    simp only [RawIn] at this
    show l'.1.toNat < n
    omega

theorem raws_in {n : Nat} : ∀ {cs : List (List RawLit)}, (∀ c ∈ cs, ∀ l ∈ c, RawIn n l) →
    ∃ cs' : List (List Lit), rawClauses cs = clausesValue cs' ∧ ∀ c ∈ cs', ∀ l ∈ c, l.var < n
  | [], _ => ⟨[], rfl, by simp⟩
  | c :: cs, h => by
    obtain ⟨c', e, h1⟩ := raw_in (h c List.mem_cons_self)
    obtain ⟨cs', e', h2⟩ := raws_in fun d hd => h d (List.mem_cons_of_mem _ hd)
    refine ⟨c' :: cs', ?_, ?_⟩
    · simp only [rawClauses, clausesValue, Value.list.injEq, Array.mk.injEq] at e' ⊢
      simp only [List.map_cons, e, e']
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact h1
      · exact h2 d hd

/-! `clauseHolds` -/

theorem row_get {r : List Bool} {i : Nat} (h : i < r.length) :
    Value.get (r.map Value.bool).toArray (i : Int) = some (.bool (ofRow r i)) := by
  rw [get_map _ _ h]; simp [ofRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem clauseHolds_run {c : List Lit} {r : List Bool} (h : ∀ l ∈ c, l.var < r.length) :
    count.clauseHolds.call [clauseValue c, rowValue r] = some (.bool (Cert.clauseHolds (ofRow r) c)) := by
  obtain ⟨e, h1, w, h2⟩ := loop_total (C := count.clauseHolds.calls) (n := c.length)
    (s := 3) (bound := .op1 .len (.var 0)) (body := .set 2 noPath (.op2 .or (.var 2)
      (.op2 .eq (.op2 .get (.var 1) (.op2 .get (.op2 .get (.var 0) (.var 3)) (.const (.int 0))))
        (.op2 .get (.op2 .get (.var 0) (.var 3)) (.const (.int 1))))))
    (env := [clauseValue c, rowValue r, .bool false, .int 0])
    (fun k e => ∃ w, e = [clauseValue c, rowValue r, .bool ((c.take k).any (·.holds (ofRow r))), w])
    (by simp [Expr.eval, Op1.eval, clauseValue]) ⟨_, rfl⟩
    (by
      rintro k e hk ⟨w, rfl⟩
      refine ⟨_, ?_, .int k, rfl⟩
      have hl := h _ (List.getElem_mem hk)
      simp only [Stmt.exec, noPath, update, Value.put, Expr.eval, clauseValue, rowValue, List.set_cons_succ, List.set_cons_zero,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Op2.eval, get_map _ _ hk, Lit.value, get0, get1,
        List.getElem?_toArray, row_get hl]
      rw [List.take_succ_eq_append_getElem hk]
      simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false, Lit.holds, Value.bool.injEq]
      congr)
  subst h2
  refine call_run (seq_run rfl h1) ?_
  rw [List.take_length]; rfl

theorem clauseHolds_scope {c : List RawLit} {r : List Bool} {v}
    (h : count.clauseHolds.call [rawClause c, rowValue r] = some v) : ∀ l ∈ c, RawIn r.length l := by
  obtain ⟨env, h, -⟩ := call_some h
  obtain ⟨e1, h1, h2⟩ := seq_some h
  cases h1
  have := loop_inv (n := c.length)
    (fun k e => (∃ s w, e = [rawClause c, rowValue r, s, w]) ∧ ∀ i, (h : i < k) → ∀ l, c[i]? = some l → RawIn r.length l)
    h2 (by simp [Expr.eval, Op1.eval, rawClause, List.replicate, count.clauseHolds])
    ⟨⟨_, _, rfl⟩, fun i h => absurd h (Nat.not_lt_zero i)⟩
    (by
      rintro k e e' hk ⟨⟨s, w, rfl⟩, ih⟩ he
      obtain ⟨v, hv, rfl⟩ := set_some he
      refine ⟨⟨_, _, rfl⟩, fun i hi l hl => ?_⟩
      by_cases e : i = k
      · subst e
        rw [List.getElem?_eq_getElem hk] at hl
        cases hl
        obtain ⟨_, _, -, hv, -⟩ := op2_some hv
        obtain ⟨_, _, hv, -, -⟩ := op2_some hv
        obtain ⟨x, y, hx, hy, hv⟩ := op2_some hv
        cases hx
        simp only [Expr.eval, rawClause, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Op2.eval, get_map _ _ hk, rawLit, get0, List.getElem?_toArray, Option.some.injEq] at hy
        subst hy
        obtain ⟨xs, n, e, e', hv⟩ := get_some hv
        cases e
        have h1 : c[i].1 = n := Value.int.inj e'
        have h2 : n < r.length := by simpa using (Array.getElem?_eq_some_iff.mp hv).1
        simp only [RawIn, h1]
        omega
      · exact ih i (by omega) l hl)
  intro l hl
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
  exact this.2 i hi _ (List.getElem?_eq_getElem hi)

/-! `holds` -/

theorem holds_run {cs : List (List Lit)} {r : List Bool} (h : ∀ c ∈ cs, ∀ l ∈ c, l.var < r.length) :
    count.holds.call [clausesValue cs, rowValue r] = some (.bool (cs.all (Cert.clauseHolds (ofRow r)))) := by
  obtain ⟨e, h1, w, h2⟩ := loop_total (C := count.holds.calls) (n := cs.length)
    (s := 3) (bound := .op1 .len (.var 0)) (body := .set 2 noPath (.op2 .and (.var 2)
      (.call 1
        (.op2 .push (.op2 .push (.const (.list #[])) (.op2 .get (.var 0) (.var 3))) (.var 1)))))
    (env := [clausesValue cs, rowValue r, .bool true, .int 0])
    (fun k e => ∃ w, e = [clausesValue cs, rowValue r, .bool ((cs.take k).all (Cert.clauseHolds (ofRow r))), w])
    (by simp [Expr.eval, Op1.eval, clausesValue]) ⟨_, rfl⟩
    (by
      rintro k e hk ⟨w, rfl⟩
      refine ⟨_, ?_, .int k, rfl⟩
      have hc := clauseHolds_run (h _ (List.getElem_mem hk))
      have ha : (Expr.op2 .push (.op2 .push (.const (.list #[])) (.op2 .get (.var 0) (.var 3))) (.var 1)).eval count.holds.calls
          [clausesValue cs, rowValue r, .bool ((cs.take k).all (Cert.clauseHolds (ofRow r))), .int k] =
          some (.list ⟨[clauseValue cs[k], rowValue r]⟩) := by
        simp [Expr.eval, Op2.eval, clausesValue, get_map _ _ hk]
      simp only [Stmt.exec, noPath, update, Value.put, List.set_cons_succ, List.set_cons_zero]
      rw [eval_op2 (eval_var _ _) (by rw [eval_call (C := count.holds.calls) (run := count.clauseHolds.call) rfl ha, hc])]
      simp only [Op2.eval, List.set_cons_succ, List.set_cons_zero]
      rw [List.take_succ_eq_append_getElem hk]
      simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true]
      rfl)
  subst h2
  refine call_run (seq_run rfl h1) ?_
  rw [List.take_length]; rfl

theorem holds_scope {cs : List (List RawLit)} {r : List Bool} {v}
    (h : count.holds.call [rawClauses cs, rowValue r] = some v) : ∀ c ∈ cs, ∀ l ∈ c, RawIn r.length l := by
  obtain ⟨env, h, -⟩ := call_some h
  obtain ⟨e1, h1, h2⟩ := seq_some h
  cases h1
  have := loop_inv (n := cs.length)
    (fun k e => (∃ s w, e = [rawClauses cs, rowValue r, s, w]) ∧
      ∀ i, (h : i < k) → ∀ c, cs[i]? = some c → ∀ l ∈ c, RawIn r.length l)
    h2 (by simp [Expr.eval, Op1.eval, rawClauses, List.replicate, count.holds])
    ⟨⟨_, _, rfl⟩, fun i h => absurd h (Nat.not_lt_zero i)⟩
    (by
      rintro k e e' hk ⟨⟨s, w, rfl⟩, ih⟩ he
      obtain ⟨v, hv, rfl⟩ := set_some he
      refine ⟨⟨_, _, rfl⟩, fun i hi c hc => ?_⟩
      by_cases e : i = k
      · subst e
        rw [List.getElem?_eq_getElem hk] at hc
        cases hc
        obtain ⟨_, _, -, hv, -⟩ := op2_some hv
        rw [eval_call (C := count.holds.calls) (run := count.clauseHolds.call) rfl (vs := [rawClause cs[i], rowValue r])
          (by simp [Expr.eval, Op2.eval, rawClauses, get_map _ _ hk])] at hv
        exact clauseHolds_scope hv
      · exact ih i (by omega) c hc)
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  exact this.2 i hi _ (List.getElem?_eq_getElem hi)

/-! `assignments` -/

theorem rows_step {rs : List (List Bool)} {j : Nat} (hj : j < rs.length) :
    ((rs.take j).flatMap fun r => [r ++ [false], r ++ [true]]) ++ [rs[j] ++ [false], rs[j] ++ [true]] =
      (rs.take (j + 1)).flatMap fun r => [r ++ [false], r ++ [true]] := by
  rw [List.take_succ_eq_append_getElem hj, List.flatMap_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem assignments_run (n : Nat) : count.assignments.call [.int n] = some (rowsValue (rows n)) := by
  have hreq : (Stmt.require (.op1 .not (.op2 .lt (.var 0) (.const (.int 0))))).exec count.assignments.calls [.int n, .int 0, .int 0, .int 0, .int 0] =
      some [.int n, .int 0, .int 0, .int 0, .int 0] := by
    simp [Stmt.exec, Expr.eval, Op1.eval, Op2.eval, show ¬ (n : Int) < 0 by omega]
  obtain ⟨e, h1, w1, w2, w3, h2⟩ := loop_total (C := count.assignments.calls) (n := n)
    (s := 2) (bound := .var 0) (body := .seq (.set 3 noPath (.const (.list #[]))) (.seq
      (.loop 4 (.op1 .len (.var 1)) (.set 3 noPath (.op2 .push (.op2 .push (.var 3)
        (.op2 .push (.op2 .get (.var 1) (.var 4)) (.const (.bool false))))
        (.op2 .push (.op2 .get (.var 1) (.var 4)) (.const (.bool true))))))
      (.set 1 noPath (.var 3))))
    (env := [.int n, rowsValue (rows 0), .int 0, .int 0, .int 0])
    (fun k e => ∃ w1 w2 w3, e = [.int n, rowsValue (rows k), w1, w2, w3])
    rfl ⟨_, _, _, rfl⟩
    (by
      rintro k e hk ⟨w1, w2, w3, rfl⟩
      obtain ⟨e, h1, w, h2⟩ := loop_total (C := count.assignments.calls) (n := (rows k).length)
        (s := 4) (bound := .op1 .len (.var 1)) (body := (.set 3 noPath (.op2 .push (.op2 .push (.var 3)
          (.op2 .push (.op2 .get (.var 1) (.var 4)) (.const (.bool false))))
          (.op2 .push (.op2 .get (.var 1) (.var 4)) (.const (.bool true))))))
        (env := [.int n, rowsValue (rows k), .int k, .list #[], w3])
        (fun j e => ∃ w, e = [.int n, rowsValue (rows k), .int k,
          rowsValue (((rows k).take j).flatMap fun r => [r ++ [false], r ++ [true]]), w])
        (by simp [Expr.eval, Op1.eval, rowsValue]) ⟨_, rfl⟩
        (by
          rintro j e hj ⟨w, rfl⟩
          refine ⟨_, ?_, .int j, rfl⟩
          simp only [Stmt.exec, noPath, update, Value.put, Expr.eval, rowsValue, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_succ,
            List.getElem?_cons_zero, Op2.eval, get_map _ _ hj, rowValue]
          rw [← rows_step hj]
          simp [rowValue])
      subst h2
      rw [List.take_length] at h1
      exact ⟨_, seq_run rfl (seq_run h1 rfl), .int k, rowsValue (rows (k + 1)), w, rfl⟩)
  subst h2
  exact call_run (seq_run hreq (seq_run rfl h1)) rfl

theorem assignments_some {n : Int} {v} (h : count.assignments.call [.int n] = some v) :
    ∃ m : Nat, n = m ∧ v = rowsValue (rows m) := by
  obtain ⟨env, h', -⟩ := call_some h
  obtain ⟨e1, h1, -⟩ := seq_some h'
  have : 0 ≤ n := not_lt_some (require_some h1).1
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le this
  have := assignments_run m
  exact ⟨m, rfl, Option.some.inj (h.symm.trans this)⟩

/-! `count` -/

/-- What a loop over the assignments has as arguments of `holds`. -/
theorem holds_args {cs v : Value} {rs : List (List Bool)} {j : Nat} (hj : j < rs.length) {w : Value} :
    (Expr.op2 .push (.op2 .push (.const (.list #[])) (.op2 .get (.var 0) (.const (.int 1)))) (.op2 .get (.var 1) (.var 3))).eval count.count.calls
      [.list #[v, cs], rowsValue rs, w, .int j] = some (.list ⟨[cs, rowValue rs[j]]⟩) := by
  simp [Expr.eval, Op2.eval, rowsValue, get_map _ _ hj, get1]

theorem count_run {F : Formula} (hF : F.InScope) : count.count.call [F.value] = some (.int F.count) := by
  have hrows : (Stmt.set 1 noPath (.call 0
      (.op2 .push (.const (.list #[])) (.op2 .get (.var 0) (.const (.int 0)))))).exec count.count.calls [F.value, .int 0, .int 0, .int 0] =
      some [F.value, rowsValue (rows F.size), .int 0, .int 0] := by
    rw [exec_set, eval_call (C := count.count.calls) (run := count.assignments.call) rfl (vs := [.int F.size]) (by simp [Expr.eval, Op2.eval, Formula.value, get0]),
      assignments_run]
    rfl
  obtain ⟨e, h1, w, h2⟩ := loop_total (C := count.count.calls) (n := (rows F.size).length)
    (s := 3) (bound := .op1 .len (.var 1)) (body := .ite
      (.call 2
        (.op2 .push (.op2 .push (.const (.list #[])) (.op2 .get (.var 0) (.const (.int 1)))) (.op2 .get (.var 1) (.var 3))))
      (.set 2 noPath (.op2 .add (.var 2) (.const (.int 1)))) .skip)
    (env := [F.value, rowsValue (rows F.size), .int 0, .int 0])
    (fun k e => ∃ w, e = [F.value, rowsValue (rows F.size), .int (((rows F.size).take k).countP fun r => F.holds (ofRow r)), w])
    (by simp [Expr.eval, Op1.eval, rowsValue]) ⟨_, rfl⟩
    (by
      rintro k e hk ⟨w, rfl⟩
      have hr := rows_length (List.getElem_mem hk)
      have hh := holds_run (cs := F.clauses) (r := (rows F.size)[k]) (by rw [hr]; exact hF)
      have ha := holds_args (cs := clausesValue F.clauses) (v := .int F.size) hk
        (w := .int (((rows F.size).take k).countP fun r => F.holds (ofRow r)))
      refine ⟨_, ?_, .int k, rfl⟩
      simp only [Stmt.exec, noPath, update, Value.put, List.set_cons_succ, List.set_cons_zero]
      rw [Formula.value, eval_call (C := count.count.calls) (run := count.holds.call) rfl ha, hh, List.take_succ_eq_append_getElem hk, List.countP_append]
      cases hv : F.clauses.all (Cert.clauseHolds (ofRow (rows F.size)[k])) <;>
        simp [Expr.eval, Op2.eval, Formula.holds, hv] <;> rfl)
  subst h2
  refine call_run (seq_run hrows (seq_run rfl h1)) ?_
  rw [List.take_length, count_rows]
  rfl

theorem count_scope {n : Int} {cs : List (List RawLit)} {v}
    (h : count.count.call [.list #[.int n, rawClauses cs]] = some v) :
    ∃ F : Formula, F.InScope ∧ .list #[.int n, rawClauses cs] = F.value := by
  obtain ⟨env, h, -⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h3⟩ := seq_some h
  obtain ⟨rs, hv, rfl⟩ := set_some h1
  rw [eval_call (C := count.count.calls) (run := count.assignments.call) rfl (vs := [.int n]) (by simp [Expr.eval, Op2.eval, get0])] at hv
  obtain ⟨m, rfl, rfl⟩ := assignments_some hv
  cases h2
  have := loop_inv (n := (rows m).length)
    (fun k e => (∃ s w, e = [.list #[.int m, rawClauses cs], rowsValue (rows m), s, w]) ∧
      (0 < k → ∀ c ∈ cs, ∀ l ∈ c, RawIn m l))
    h3 (by simp [Expr.eval, Op1.eval, rowsValue, List.replicate, count.count])
    ⟨⟨_, _, rfl⟩, fun h => absurd h (Nat.lt_irrefl 0)⟩
    (by
      rintro k e e' hk ⟨⟨s, w, rfl⟩, -⟩ he
      have hc : ∃ v, count.holds.call [rawClauses cs, rowValue (rows m)[k]] = some v := by
        rcases ite_some he with ⟨h, -⟩ | ⟨h, -⟩ <;>
          exact ⟨_, (eval_call (C := count.count.calls) (run := count.holds.call) rfl (holds_args hk)).symm.trans h⟩
      obtain ⟨v, hh⟩ := hc
      refine ⟨?_, fun _ => by have := holds_scope hh; rwa [rows_length (List.getElem_mem hk)] at this⟩
      rcases ite_some he with ⟨-, h⟩ | ⟨-, h⟩
      · obtain ⟨_, _, rfl⟩ := set_some h
        exact ⟨_, _, rfl⟩
      · cases h
        exact ⟨_, _, rfl⟩)
  obtain ⟨cs', e, h⟩ := raws_in (this.2 (rows_pos m))
  exact ⟨⟨m, cs'⟩, h, by rw [e]; rfl⟩

/-! `Counted` -/

/-- A CNF and its count. -/
def IsCounted (v : Value) : Prop :=
  ∃ F : Formula, F.InScope ∧ v = .list #[F.value, .int F.count]

theorem counted_iff (hC : C[4]? = some count.Counted.invariant.call) {v : Value} : count.Counted.Ok C v ↔ IsCounted v := by
  constructor
  · rintro ⟨⟨x, _, rfl, hF, y, _, e, ⟨n, rfl⟩, e'⟩, _, _, hr, e'', h⟩
    cases e; cases e'; cases e''
    cases hC.symm.trans hr
    obtain ⟨_, h1, h⟩ := call_some h
    cases h1
    obtain ⟨s, cs, rfl⟩ := formula_ok.mp hF
    obtain ⟨_, y, hx, hy, h⟩ := op2_some h
    cases hx
    have h : Value.int n = y := of_decide_eq_true (Value.bool.inj (Option.some.inj h))
    subst h
    rw [eval_call (C := count.Counted.invariant.calls) (run := count.count.call) rfl (vs := [.list #[.int s, rawClauses cs]]) rfl] at hy
    obtain ⟨F, hF, e⟩ := count_scope hy
    rw [e, count_run hF] at hy
    cases hy
    exact ⟨F, hF, by rw [e]⟩
  · rintro ⟨F, hF, rfl⟩
    refine ⟨⟨_, _, rfl, formula_value_ok F, _, _, rfl, ⟨_, rfl⟩, rfl⟩, _, _, hC, rfl, ?_⟩
    have h := eval_call (C := count.Counted.invariant.calls) (i := 3) (run := count.count.call) (vs := [F.value])
      (args := .op2 .push (.const (.list #[])) (.var 0)) (env := [F.value, .int F.count]) rfl rfl
    refine call_run rfl ((eval_op2 rfl (h.trans (count_run hF))).trans ?_)
    simp [Op2.eval]

end Cert.Count
