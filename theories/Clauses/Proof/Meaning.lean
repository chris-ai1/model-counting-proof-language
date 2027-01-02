import Count.Proof.Meaning
/-
What the definitions in `clauses.lib` compute: data has the type `Follows` exactly if it is a CNF
and a clause that is true in all its models.
-/
namespace Cert.Clauses
open Cert Cert.Count

set_option linter.unusedSimpArgs false

load_library clauses

theorem mem_rows : ∀ {n : Nat} {r : List Bool}, r.length = n → r ∈ rows n
  | 0, r, h => by simp [rows, List.length_eq_zero_iff.mp h]
  | n + 1, r, h => by
    have hr : r ≠ [] := by intro e; simp [e] at h
    refine List.mem_flatMap.mpr ⟨r.dropLast, mem_rows (by simp [h]), ?_⟩
    have := List.dropLast_concat_getLast hr
    cases hb : r.getLast hr <;> rw [hb] at this <;> simp [this]

/-- Something that depends only on the variables of a formula is true for all rows only if it is for all assignments. -/
theorem all_rows {F : Formula} {c : List Lit} (hF : F.InScope) (hc : ∀ l ∈ c, l.var < F.size)
    (h : (rows F.size).all (fun r => !F.holds (ofRow r) || Cert.clauseHolds (ofRow r) c) = true)
    (σ : Assignment) (hσ : F.holds σ = true) : Cert.clauseHolds σ c = true := by
  let r := (List.range F.size).map σ
  have e : ∀ i, i < F.size → ofRow r i = σ i := fun i hi => by
    simp [ofRow, r, List.getD_eq_getElem?_getD, List.getElem?_range hi]
  have := List.all_eq_true.mp h r (mem_rows (by simp [r]))
  rw [show F.holds (ofRow r) = F.holds σ from all_agree fun d hd l hl => e _ (hF d hd l hl), hσ,
    clauseHolds_agree fun l hl => e _ (hc l hl)] at this
  simpa using this

/-! `follows` -/

/-- The arguments of the two calls in the loop. -/
theorem follows_args {cs c v w : Value} {rs : List (List Bool)} {j : Nat} (hj : j < rs.length) :
    (Expr.op2 .push (.op2 .push (.const (.list #[])) (.op2 .get (.var 0) (.const (.int 1)))) (.op2 .get (.var 2) (.var 4))).eval
      clauses.follows.calls [.list #[v, cs], c, rowsValue rs, w, .int j] = some (.list ⟨[cs, rowValue rs[j]]⟩) ∧
    (Expr.op2 .push (.op2 .push (.const (.list #[])) (.var 1)) (.op2 .get (.var 2) (.var 4))).eval
      clauses.follows.calls [.list #[v, cs], c, rowsValue rs, w, .int j] = some (.list ⟨[c, rowValue rs[j]]⟩) := by
  constructor <;> simp [Expr.eval, Op2.eval, rowsValue, get_map _ _ hj, get1]

theorem follows_run {F : Formula} {c : List Lit} (hF : F.InScope) (hc : ∀ l ∈ c, l.var < F.size) :
    clauses.follows.call [F.value, clauseValue c] =
      some (.bool ((rows F.size).all fun r => !F.holds (ofRow r) || Cert.clauseHolds (ofRow r) c)) := by
  have hrows : (Stmt.set 2 noPath (.call clauses.assignments.pos
      (.op2 .push (.const (.list #[])) (.op2 .get (.var 0) (.const (.int 0)))))).exec clauses.follows.calls
        [F.value, clauseValue c, .int 0, .int 0, .int 0] =
      some [F.value, clauseValue c, rowsValue (rows F.size), .int 0, .int 0] := by
    rw [exec_set, eval_call (C := clauses.follows.calls) (run := count.assignments.call) rfl (vs := [.int F.size])
      (by simp [Expr.eval, Op2.eval, Formula.value, get0]), assignments_run]
    rfl
  let ok := fun r => !F.holds (ofRow r) || Cert.clauseHolds (ofRow r) c
  obtain ⟨e, h1, w, h2⟩ := loop_total (C := clauses.follows.calls) (n := (rows F.size).length)
    (s := 4) (bound := .op1 .len (.var 2)) (body := .set 3 noPath (.op2 .and (.var 3) (.op2 .or
      (.op1 .not (.call clauses.holds.pos (.op2 .push (.op2 .push (.const (.list #[])) (.op2 .get (.var 0) (.const (.int 1))))
        (.op2 .get (.var 2) (.var 4)))))
      (.call clauses.clauseHolds.pos (.op2 .push (.op2 .push (.const (.list #[])) (.var 1)) (.op2 .get (.var 2) (.var 4)))))))
    (env := [F.value, clauseValue c, rowsValue (rows F.size), .bool true, .int 0])
    (fun k e => ∃ w, e = [F.value, clauseValue c, rowsValue (rows F.size), .bool (((rows F.size).take k).all ok), w])
    (by simp [Expr.eval, Op1.eval, rowsValue]) ⟨_, rfl⟩
    (by
      rintro k e hk ⟨w, rfl⟩
      have hr := rows_length (List.getElem_mem hk)
      have h1 := holds_run (cs := F.clauses) (r := (rows F.size)[k]) (by rw [hr]; exact hF)
      have h2 := clauseHolds_run (c := c) (r := (rows F.size)[k]) (by rw [hr]; exact hc)
      obtain ⟨a1, a2⟩ := follows_args (cs := clausesValue F.clauses) (v := .int F.size) (c := clauseValue c) hk
        (w := .bool (((rows F.size).take k).all ok))
      refine ⟨_, ?_, .int k, rfl⟩
      have e1 := (eval_call (C := clauses.follows.calls) (i := 2) (run := count.holds.call) rfl a1).trans h1
      have e2 := (eval_call (C := clauses.follows.calls) (i := 1) (run := count.clauseHolds.call) rfl a2).trans h2
      have e3 : _ = some (Value.bool !_) := eval_op1 (o := .not) e1
      have e4 : _ = some (Value.bool (_ || _)) := eval_op2 (o := .or) e3 e2
      simp only [exec_set, List.set_cons_succ, List.set_cons_zero]
      rw [Formula.value, eval_op2 (eval_var _ _) e4, List.take_succ_eq_append_getElem hk]
      simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true]
      rfl)
  subst h2
  refine call_run (seq_run hrows (seq_run rfl h1)) ?_
  rw [List.take_length]
  rfl

theorem follows_scope {n : Int} {cs : List (List RawLit)} {c : List RawLit} {v}
    (h : clauses.follows.call [.list #[.int n, rawClauses cs], rawClause c] = some v) :
    ∃ (F : Formula) (d : List Lit), F.InScope ∧ (∀ l ∈ d, l.var < F.size) ∧
      .list #[.int n, rawClauses cs] = F.value ∧ rawClause c = clauseValue d := by
  obtain ⟨env, h, -⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h3⟩ := seq_some h
  obtain ⟨rs, hv, rfl⟩ := set_some h1
  rw [eval_call (C := clauses.follows.calls) (run := count.assignments.call) rfl (vs := [.int n])
    (by simp [Expr.eval, Op2.eval, get0])] at hv
  obtain ⟨m, rfl, rfl⟩ := assignments_some hv
  cases h2
  have := loop_inv (n := (rows m).length)
    (fun k e => (∃ s w, e = [.list #[.int m, rawClauses cs], rawClause c, rowsValue (rows m), s, w]) ∧
      (0 < k → (∀ c ∈ cs, ∀ l ∈ c, RawIn m l) ∧ ∀ l ∈ c, RawIn m l))
    h3 (by simp [Expr.eval, Op1.eval, rowsValue, List.replicate, clauses.follows])
    ⟨⟨_, _, rfl⟩, fun h => absurd h (Nat.lt_irrefl 0)⟩
    (by
      rintro k e e' hk ⟨⟨s, w, rfl⟩, -⟩ he
      obtain ⟨_, hv, rfl⟩ := set_some he
      refine ⟨⟨_, _, rfl⟩, fun _ => ?_⟩
      obtain ⟨_, _, -, hv, -⟩ := op2_some hv
      obtain ⟨_, _, h1, h2, -⟩ := op2_some hv
      obtain ⟨_, h1, -⟩ := op1_some h1
      obtain ⟨a1, a2⟩ := follows_args (cs := rawClauses cs) (v := .int m) (c := rawClause c) hk (w := s)
      have h1 := holds_scope ((eval_call (C := clauses.follows.calls) (run := count.holds.call) rfl a1).symm.trans h1)
      have h2 := clauseHolds_scope ((eval_call (C := clauses.follows.calls) (run := count.clauseHolds.call) rfl a2).symm.trans h2)
      rw [rows_length (List.getElem_mem hk)] at h1 h2
      exact ⟨h1, h2⟩)
  obtain ⟨h1, h2⟩ := this.2 (rows_pos m)
  obtain ⟨cs', e, h⟩ := raws_in h1
  obtain ⟨c', e', h'⟩ := raw_in h2
  exact ⟨⟨m, cs'⟩, c', h, h', by rw [e]; rfl, e'⟩

/-! `Follows` -/

/-- A CNF and a clause that is true in all its models. -/
def IsFollows (v : Value) : Prop :=
  ∃ (F : Formula) (c : List Lit), F.InScope ∧ (∀ l ∈ c, l.var < F.size) ∧ v = .list #[F.value, clauseValue c] ∧
    ∀ σ, F.holds σ → Cert.clauseHolds σ c

variable {C : Calls}

theorem follows_iff (hC : C[clauses.Follows.invariant.pos]? = some clauses.Follows.invariant.call) {v : Value} : clauses.Follows.Ok C v ↔ IsFollows v := by
  have arg (F c : Value) := eval_call (C := clauses.Follows.invariant.calls) (i := 10) (run := clauses.follows.call) (vs := [F, c])
    (args := .op2 .push (.op2 .push (.const (.list #[])) (.var 0)) (.var 1)) (env := [F, c]) rfl rfl
  constructor
  · rintro ⟨⟨x, _, rfl, hF, y, _, e, hc, e'⟩, _, _, hr, e'', h⟩
    cases e; cases e'; cases e''
    cases hC.symm.trans hr
    obtain ⟨_, h1, h⟩ := call_some h
    cases h1
    obtain ⟨s, cs, rfl⟩ := formula_ok.mp hF
    obtain ⟨c, rfl⟩ := (clause_ok _).mp hc
    have h := (arg _ _).symm.trans h
    obtain ⟨F, d, hF, hd, e, e'⟩ := follows_scope h
    rw [e, e', follows_run hF hd] at h
    exact ⟨F, d, hF, hd, by rw [e, e'], all_rows hF hd (Value.bool.inj (Option.some.inj h))⟩
  · rintro ⟨F, c, hF, hc, rfl, h⟩
    refine ⟨⟨_, _, rfl, formula_value_ok F, _, _, rfl, (clause_ok _).mpr ⟨_, raw_clause c⟩, rfl⟩, _, _, hC, rfl, ?_⟩
    refine call_run rfl ((arg _ _).trans ((follows_run hF hc).trans ?_))
    congr 2
    refine List.all_eq_true.mpr fun r _ => ?_
    have := h (ofRow r)
    cases hh : F.holds (ofRow r) <;> simp_all

/-! `inScope` -/

theorem inScope_true {n : Int} {c : List RawLit} (h : clauses.inScope.call [.int n, rawClause c] = some (.bool true)) :
    ∀ l ∈ c, 0 ≤ l.1 ∧ l.1 < n := by
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h2⟩ := seq_some h
  cases h1
  have := loop_inv (n := c.length)
    (fun k e => ∃ s w, e = [.int n, rawClause c, .bool s, w] ∧
      (s = true → ∀ i, (h : i < k) → ∀ l, c[i]? = some l → 0 ≤ l.1 ∧ l.1 < n))
    h2 (by simp [Expr.eval, Op1.eval, rawClause, List.replicate, clauses.inScope])
    ⟨_, _, rfl, fun _ i h => absurd h (Nat.not_lt_zero i)⟩
    (by
      rintro k e e' hk ⟨s, w, rfl, ih⟩ he
      obtain ⟨v, hv, rfl⟩ := set_some he
      simp only [Expr.eval, rawClause, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Op1.eval, Op2.eval, get_map _ _ hk, rawLit, get0, List.getElem?_toArray] at hv
      cases hv
      refine ⟨_, _, rfl, fun hs i hi l hl => ?_⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hs
      by_cases e : i = k
      · subst e
        rw [List.getElem?_eq_getElem hk] at hl
        cases hl
        exact ⟨by omega, hs.2⟩
      · exact ih hs.1.1 i (by omega) l hl)
  obtain ⟨s, w, rfl, h'⟩ := this
  cases hr
  intro l hl
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
  exact h' rfl i hi _ (List.getElem?_eq_getElem hi)

end Cert.Clauses
