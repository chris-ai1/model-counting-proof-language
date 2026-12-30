import Clauses.Proof.Meaning
import Count.Proof.Admitted
/-
The proof of `clauses.lib`: every function keeps the invariants. Those of `count.lib` are not proven again.
-/
namespace Cert.Clauses
open Cert Cert.Count

set_option linter.unusedSimpArgs false

variable {C : Calls}

/-! Both `pick` and `resolve` check that the elements of one list, some excepted, are in another one. -/

def search (item list : Expr) : Stmt :=
  .loop 6 (.op1 .len list) (.set 5 noPath (.op2 .or (.var 5) (.op2 .eq item (.op2 .get list (.var 6)))))

/-- A loop over data that is no list refuses. -/
theorem len_some {s e b env env'} (h : (Stmt.loop s (.op1 .len e) b).exec C env = some env') :
    ∃ xs, e.eval C env = some (.list xs) := by
  unfold Stmt.exec Expr.eval at h
  cases he : e.eval C env with
  | none => simp [he] at h
  | some v => match v with
    | .list xs => exact ⟨xs, rfl⟩
    | .int _ => simp [he, Op1.eval] at h
    | .bool _ => simp [he, Op1.eval] at h

def In (x y : Value) : Prop := ∃ ys, y = .list ys ∧ x ∈ ys

theorem search_ok {item list : Expr} {a b c d j w x y : Value} {f : Bool} {env' : Env}
    (h : (search item list).exec C [a, b, c, d, j, .bool f, w] = some env')
    (hi : ∀ f w, item.eval C [a, b, c, d, j, f, w] = some x)
    (hl : ∀ f w, list.eval C [a, b, c, d, j, f, w] = some y) :
    ∃ g w, env' = [a, b, c, d, j, .bool g, w] ∧ (g = true → f = true ∨ In x y) := by
  obtain ⟨ys, hy⟩ := len_some h
  rw [hl] at hy
  cases hy
  exact loop_inv (n := ys.size) (fun _ e => ∃ g w, e = [a, b, c, d, j, .bool g, w] ∧ (g = true → f = true ∨ In x (.list ys)))
    h (by simp [Expr.eval, hl, Op1.eval]) ⟨f, w, rfl, .inl⟩
    (by
      rintro k e e' hk ⟨g, w, rfl, hg⟩ he
      simp only [exec_set, Expr.eval, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_succ,
        List.getElem?_cons_zero, hi, hl, Op2.eval, get_nat, Array.getElem?_eq_getElem hk] at he
      cases he
      refine ⟨_, _, rfl, fun h => ?_⟩
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact hg h
      · exact .inr ⟨ys, rfl, of_decide_eq_true h ▸ Array.getElem_mem hk⟩)

def covered (list exception into : Expr) : Stmt :=
  .loop 4 (.op1 .len list) (.seq (.set 5 noPath exception) (.seq (search (.op2 .get list (.var 4)) into) (.require (.var 5))))

theorem covered_ok {list exception into : Expr} {a b c d j f w y : Value} {xs : Array Value} {P : Value → Prop}
    {env' : Env} (h : (covered list exception into).exec C [a, b, c, d, j, f, w] = some env')
    (hx : ∀ j f w, list.eval C [a, b, c, d, j, f, w] = some (.list xs))
    (hy : ∀ j f w, into.eval C [a, b, c, d, j, f, w] = some y)
    (he : ∀ i f w x, xs[i]? = some x → ∃ g, exception.eval C [a, b, c, d, .int (i : Nat), f, w] = some (.bool g) ∧ (g = true → P x)) :
    (∃ j f w, env' = [a, b, c, d, j, f, w]) ∧ ∀ x ∈ xs, P x ∨ In x y := by
  have := loop_inv (n := xs.size)
    (fun k e => (∃ j f w, e = [a, b, c, d, j, f, w]) ∧ ∀ i, (h : i < k) → ∀ x, xs[i]? = some x → P x ∨ In x y)
    h (by simp [Expr.eval, hx, Op1.eval]) ⟨⟨_, _, _, rfl⟩, fun i h => absurd h (Nat.not_lt_zero i)⟩
    (by
      rintro k e e' hk ⟨⟨j, f, w, rfl⟩, ih⟩ hs
      obtain ⟨e1, h1, h⟩ := seq_some hs
      obtain ⟨e2, h2, h3⟩ := seq_some h
      obtain ⟨g, hg, hP⟩ := he k f w xs[k] (Array.getElem?_eq_getElem hk)
      simp only [exec_set, List.set_cons_succ, List.set_cons_zero, hg] at h1
      cases h1
      obtain ⟨g', w', rfl, hg'⟩ := search_ok (x := xs[k]) h2
        (by intro f w; simp [Expr.eval, hx, Op2.eval, get_nat, Array.getElem?_eq_getElem hk]) (hy _)
      obtain ⟨hr, rfl⟩ := require_some h3
      have hr : g' = true := Value.bool.inj (Option.some.inj hr)
      refine ⟨⟨_, _, _, rfl⟩, fun i hi x hx => ?_⟩
      by_cases e : i = k
      · subst e
        rw [Array.getElem?_eq_getElem hk] at hx
        cases hx
        exact (hg' (Value.bool.inj (Option.some.inj hr))).imp hP id
      · exact ih i (by omega) x hx)
  refine ⟨this.1, fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hx
  exact this.2 i hi _ (Array.getElem?_eq_getElem hi)

/-! `C`: any library that starts with the functions of `clauses.lib`. -/

theorem follows_arg (hF : C[11]? = some clauses.Follows.invariant.call) {ks v vs}
    (h : Promised C (clauses.Follows :: ks) (v :: vs)) : IsFollows v ∧ Promised C ks vs :=
  ⟨(follows_iff hF).mp h.1, h.2⟩

theorem mem_clauseValue {c : List Lit} {x : Value} (h : x ∈ (c.map Lit.value).toArray) : ∃ l ∈ c, x = l.value := by
  obtain ⟨l, hl, e⟩ := List.mem_map.mp (List.mem_toArray.mp h); exact ⟨l, hl, e.symm⟩

theorem holds_of_mem {σ : Assignment} {c : List Lit} {l : Lit} (h : l ∈ c) (hl : l.holds σ = true) : Cert.clauseHolds σ c = true :=
  List.any_eq_true.mpr ⟨l, h, hl⟩

theorem In.lit {c : List Lit} {x : Value} (h : In x (clauseValue c)) : ∃ l ∈ c, x = l.value := by
  obtain ⟨_, e, h⟩ := h; cases e; exact mem_clauseValue h

theorem and_some {a b : Expr} {env} (h : (Expr.op2 .and a b).eval C env = some (.bool true)) :
    a.eval C env = some (.bool true) ∧ b.eval C env = some (.bool true) := by
  obtain ⟨x, y, hx, hy, h⟩ := op2_some h
  match x, y with
  | .bool x, .bool y =>
    have h : (x && y) = true := Value.bool.inj (Option.some.inj h)
    obtain ⟨rfl, rfl⟩ := (Bool.and_eq_true _ _).mp h
    exact ⟨hx, hy⟩
  | .bool _, .int _ => cases h
  | .bool _, .list _ => cases h
  | .int a, .int b =>
    have h : (if a < 0 ∨ b < 0 then none else some (Value.int (a.toNat &&& b.toNat : Nat))) = some (.bool true) := h
    split at h <;> cases h
  | .int _, .bool _ => cases h
  | .int _, .list _ => cases h
  | .list _, _ => cases h

theorem pick_ok (hC : C[11]? = some clauses.Follows.invariant.call) : Keeps C clauses.pick clauses.pick.call := by
  intro args v ha h
  refine (follows_iff hC).mpr ?_
  match args, ha with
  | [x, i, y], ha =>
    obtain ⟨s, cs, rfl⟩ := formula_ok.mp ha.1
    obtain ⟨c, rfl⟩ := (clause_ok _).mp ha.2.2.1
    obtain ⟨env, h, hr⟩ := call_some h
    obtain ⟨e1, h1, h⟩ := seq_some h
    obtain ⟨e2, h2, h⟩ := seq_some h
    obtain ⟨e3, h3, h4⟩ := seq_some h
    obtain ⟨d, hd, rfl⟩ := set_some h1
    obtain ⟨xs, hx⟩ := len_some h2
    cases hx
    obtain ⟨⟨j, f, w, rfl⟩, hall⟩ := covered_ok (list := .var 3) (exception := .const (.bool false)) (into := .var 2)
      (P := fun _ => False) (xs := xs) (y := rawClause c) h2
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ => ⟨false, rfl, fun h => by cases h⟩)
    obtain ⟨hs, rfl⟩ := require_some h3
    obtain ⟨hs, hc⟩ := and_some hs
    have hs : 0 ≤ s := not_lt_some hs
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hs
    have hc := inScope_true ((eval_call (C := clauses.pick.calls) (i := 12) (run := clauses.inScope.call) rfl rfl).symm.trans hc)
    have inv := loop_inv (n := cs.length)
      (fun k e => (∃ j, e = [.list #[.int n, rawClauses cs], i, rawClause c, .list xs, j, f, w]) ∧
        ∀ i, (h : i < k) → ∀ d, cs[i]? = some d → ∀ l ∈ d, RawIn n l)
      h4 (by simp [Expr.eval, Op1.eval, Op2.eval, get1, rawClauses])
      ⟨⟨j, rfl⟩, fun i h => absurd h (Nat.not_lt_zero i)⟩
      (by
        rintro k e e' hk ⟨⟨j, rfl⟩, ih⟩ h
        obtain ⟨hq, rfl⟩ := require_some h
        refine ⟨⟨.int k, rfl⟩, fun i hi d hd => ?_⟩
        by_cases e : i = k
        · subst e
          rw [List.getElem?_eq_getElem hk] at hd
          cases hd
          exact inScope_true ((eval_call (C := clauses.pick.calls) (i := 12) (run := clauses.inScope.call) rfl
            (by simp [Expr.eval, Op2.eval, get0, get1, rawClauses, get_map _ _ hk])).symm.trans hq)
        · exact ih i (by omega) d hd)
    obtain ⟨⟨j, rfl⟩, hcs⟩ := inv
    obtain ⟨cs, e, hF⟩ := raws_in fun d hd => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
      exact hcs i hi _ (List.getElem?_eq_getElem hi)
    obtain ⟨c, e', hc⟩ := raw_in hc
    rw [e] at hd
    rw [e'] at hall
    refine ⟨⟨n, cs⟩, c, hF, hc, ?_, fun σ hσ => ?_⟩
    · rw [← e']
      refine (Option.some.inj hr).symm.trans ?_
      simp [Formula.value, e]
    obtain ⟨_, m, hcs, -, hm⟩ := get_some (a := clausesValue cs) (i := i) (v := .list xs) hd
    cases hcs
    obtain ⟨e, he, e'⟩ := List.mem_map.mp (List.mem_of_getElem? (by simpa using hm))
    cases e'
    obtain ⟨l, hl, hs⟩ := List.any_eq_true.mp (List.all_eq_true.mp hσ e he)
    rcases hall l.value (by simp; exact ⟨l, hl, rfl⟩) with h | h
    · exact h.elim
    · obtain ⟨l', hl', e⟩ := h.lit
      cases Lit.value_inj e
      exact holds_of_mem hl' hs

/-- One half of `resolve`. -/
theorem half {F : Formula} {a c : List Lit} {l : Lit} (h : ∀ σ, F.holds σ → Cert.clauseHolds σ a)
    (hall : ∀ x ∈ (a.map Lit.value).toArray, x = l.value ∨ In x (clauseValue c)) {σ} (hσ : F.holds σ = true)
    (hl : l.holds σ = false) : Cert.clauseHolds σ c = true := by
  obtain ⟨m, hm, hs⟩ := List.any_eq_true.mp (h σ hσ)
  rcases hall m.value (by simp; exact ⟨m, hm, rfl⟩) with h | h
  · rw [Lit.value_inj h, hl] at hs; cases hs
  · obtain ⟨l', hl', e⟩ := h.lit
    cases Lit.value_inj e
    exact holds_of_mem hl' hs

theorem resolve_ok (hC : C[11]? = some clauses.Follows.invariant.call) :
    Keeps C clauses.resolve clauses.resolve.call := by
  intro args v ha h
  refine (follows_iff hC).mpr ?_
  match args, ha with
  | [a, b, x, y], ha =>
    obtain ⟨⟨Fa, ca, hF, -, rfl, hA⟩, hb⟩ := follows_arg hC ha
    obtain ⟨⟨Fb, cb, -, -, rfl, hB⟩, hx, hy, -⟩ := follows_arg hC hb
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨c, rfl⟩ := (clause_ok _).mp hy
    obtain ⟨env, h, hr⟩ := call_some h
    obtain ⟨e1, h1, h⟩ := seq_some h
    obtain ⟨e2, h2, h⟩ := seq_some h
    obtain ⟨e3, h3, h⟩ := seq_some h
    obtain ⟨e4, h4, h5⟩ := seq_some h
    obtain ⟨hab, rfl⟩ := require_some h1
    obtain ⟨hv, rfl⟩ := require_some h2
    have hab : Fa.value = Fb.value := of_decide_eq_true (Value.bool.inj (Option.some.inj hab))
    cases Formula.value_inj hab
    have hv : 0 ≤ x := not_lt_some hv
    obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le hv
    obtain ⟨⟨j, f, w, rfl⟩, alla⟩ := covered_ok
      (list := .op2 .get (.var 0) (.const (.int 1))) (into := .var 3)
      (exception := .op2 .eq (.op2 .get (.op2 .get (.var 0) (.const (.int 1))) (.var 4))
        (.op2 .push (.op2 .push (.const (.list #[])) (.var 2)) (.const (.bool true))))
      (P := fun v => v = Lit.value ⟨x, true⟩) (xs := (ca.map Lit.value).toArray) (y := rawClause c) h3
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun i f w v hv => ⟨decide (v = Lit.value ⟨x, true⟩),
        by
          simp only [Expr.eval, List.getElem?_cons_succ, List.getElem?_cons_zero, Op2.eval, get1, clauseValue,
            List.getElem?_toArray, get_nat, hv] at hv ⊢
          rfl, of_decide_eq_true⟩)
    obtain ⟨⟨j, f, w, rfl⟩, allb⟩ := covered_ok
      (list := .op2 .get (.var 1) (.const (.int 1))) (into := .var 3)
      (exception := .op2 .eq (.op2 .get (.op2 .get (.var 1) (.const (.int 1))) (.var 4))
        (.op2 .push (.op2 .push (.const (.list #[])) (.var 2)) (.const (.bool false))))
      (P := fun v => v = Lit.value ⟨x, false⟩) (xs := (cb.map Lit.value).toArray) (y := rawClause c) h4
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun i f w v hv => ⟨decide (v = Lit.value ⟨x, false⟩),
        by
          simp only [Expr.eval, List.getElem?_cons_succ, List.getElem?_cons_zero, Op2.eval, get1, clauseValue,
            List.getElem?_toArray, get_nat, hv] at hv ⊢
          rfl, of_decide_eq_true⟩)
    obtain ⟨hc, rfl⟩ := require_some h5
    have hc := inScope_true ((eval_call (C := clauses.resolve.calls) (i := 12) (run := clauses.inScope.call) rfl
      (vs := [.int Fa.size, rawClause c]) rfl).symm.trans hc)
    obtain ⟨c, e, hc⟩ := raw_in hc
    rw [e] at alla allb hr
    refine ⟨Fa, c, hF, hc, (Option.some.inj hr).symm, fun σ hσ => ?_⟩
    cases hs : σ x with
    | false => exact half (l := ⟨x, true⟩) hA alla hσ (by simp [Lit.holds, hs])
    | true => exact half (l := ⟨x, false⟩) hB allb hσ (by simp [Lit.holds, hs])

theorem same_count {F G : Formula} (hs : F.size = G.size) (h : ∀ σ, F.holds σ = G.holds σ) : F.count = G.count := by
  simp only [Formula.count, hs, funext h]

theorem and_absorb {a b : Bool} (h : a = true → b = true) : (a && b) = a := by cases a <;> simp_all

theorem add_ok (k4 : C[4]? = some count.Counted.invariant.call) (hC : C[11]? = some clauses.Follows.invariant.call) :
    Keeps C clauses.add clauses.add.call := by
  intro args v ha h
  refine (counted_iff k4).mpr ?_
  match args, ha with
  | [x, y], ha =>
    obtain ⟨⟨F, hF, rfl⟩, hy⟩ := counted_arg k4 ha
    obtain ⟨⟨P, c, -, hc, rfl, hP⟩, -⟩ := follows_arg hC hy
    obtain ⟨env, h, hr⟩ := call_some h
    obtain ⟨e1, h1, h2⟩ := seq_some h
    cases h1
    obtain ⟨hp, rfl⟩ := require_some h2
    have hp : P.value = F.value := of_decide_eq_true (Value.bool.inj (Option.some.inj hp))
    cases Formula.value_inj hp
    let G : Formula := ⟨F.size, F.clauses ++ [c]⟩
    refine ⟨G, ?_, ?_⟩
    · intro d hd l hl
      rcases List.mem_append.mp hd with hd | hd
      · exact hF d hd l hl
      · cases List.mem_singleton.mp hd
        exact hc l hl
    · have : F.count = G.count := same_count rfl fun σ => by
        simp only [Formula.holds, G, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
        exact (and_absorb (hP σ)).symm
      rw [← this]
      refine (Option.some.inj hr).symm.trans ?_
      simp [Formula.value, clausesValue, clauseValue, G]

theorem drop_ok (k4 : C[4]? = some count.Counted.invariant.call) (hC : C[11]? = some clauses.Follows.invariant.call) :
    Keeps C clauses.drop clauses.drop.call := by
  intro args v ha h
  refine (counted_iff k4).mpr ?_
  match args, ha with
  | [x, y, i], ha =>
    obtain ⟨⟨F, hF, rfl⟩, hy⟩ := counted_arg k4 ha
    obtain ⟨⟨G, c, hG, -, rfl, hP⟩, -⟩ := follows_arg hC hy
    obtain ⟨env, h, hr⟩ := call_some h
    obtain ⟨e1, h1, h⟩ := seq_some h
    obtain ⟨e2, h2, h⟩ := seq_some h
    obtain ⟨e3, h3, h⟩ := seq_some h
    obtain ⟨e4, h4, h⟩ := seq_some h
    obtain ⟨e5, h5, h⟩ := seq_some h
    obtain ⟨e6, h6, h7⟩ := seq_some h
    cases h1
    cases h2
    cases h3
    let g := (G.clauses.map clauseValue).toArray
    let c' := clauseValue c
    obtain ⟨m, hm, rfl⟩ := set_some h4
    obtain ⟨xs, n, e, rfl, hm⟩ := get_some (a := .list (g.push c')) (i := i) (v := m) hm
    cases e
    have hn : n < (g.push c').size := (Array.getElem?_eq_some_iff.mp hm).1
    have hl : g.size < (g.push c').size := by simp
    let cs := (g.push c').swap n g.size hn hl
    let X : Value := .list #[F.value, .int F.count]
    let Y : Value := .list #[G.value, c']
    have hc : Value.get (g.push c') (g.size : Int) = some c' := by rw [get_nat]; simp
    have h5 : some e5 = some [X, Y, .int n, G.value, .list ((g.push c').setIfInBounds n c'), .int g.size, m] := by
      rw [← h5]
      refine (put_run (C := clauses.drop.calls) (s := 4) (e := .op2 .get (.var 4) (.var 5))
        (path := .op2 .push (.const (.list #[])) (.var 2))
        (env := [X, Y, .int n, G.value, .list (g.push c'), .int g.size, m]) (is := [.int n]) (v := c') hc rfl).trans ?_
      have hn0 : ¬ (n : Int) < 0 := by omega
      have hn1 : n ≠ (g.push c').size := Nat.ne_of_lt hn
      simp only [update, hn1, and_false, Expr.eval, List.getElem?_cons_succ, List.getElem?_cons_zero, Op2.eval, hc, Value.put,
        hn0, ite_false, Int.toNat_natCast, hm, List.set_cons_succ, List.set_cons_zero]
    cases h5
    have h6 : some e6 = some [X, Y, .int n, G.value, .list cs, .int g.size, m] := by
      rw [← h6]
      have hn0 : ¬ (g.size : Int) < 0 := by omega
      have hn1 : g.size ≠ ((g.push c').setIfInBounds n c').size := by simp
      have hl' : ((g.push c').setIfInBounds n c')[g.size]? = some ((g.push c').setIfInBounds n c')[g.size] :=
        Array.getElem?_eq_getElem (by simp)
      have hm' : (g.push c')[n] = m := by rw [Array.getElem?_eq_getElem hn] at hm; exact Option.some.inj hm
      change update [X, Y, .int n, G.value, .list ((g.push c').setIfInBounds n c'), .int g.size, m] 4 [.int g.size] m = _
      simp only [update, List.getElem?_cons_succ, List.getElem?_cons_zero, Value.put,
        hn0, hn1, and_false, ite_false, Int.toNat_natCast, hl', List.set_cons_succ, List.set_cons_zero]
      have : ((g.push c').setIfInBounds n c').setIfInBounds g.size m = cs := by
        simp only [cs, Array.swap_def, hm', Array.getElem_push_eq, Array.setIfInBounds, hn, dite_true]
        simp
      rw [this]
    cases h6
    obtain ⟨he, rfl⟩ := require_some h7
    have hv : F.value = .list #[.int G.size, .list cs] := of_decide_eq_true (Value.bool.inj (Option.some.inj he))
    simp only [Formula.value, clausesValue, Value.list.injEq, Array.mk.injEq, List.cons.injEq, and_true, Value.int.injEq] at hv
    obtain ⟨hs, hv⟩ := hv
    have mem {d : List Lit} : d ∈ F.clauses ↔ d ∈ G.clauses ∨ d = c := by
      have back {ds : List (List Lit)} : clauseValue d ∈ (ds.map clauseValue).toArray ↔ d ∈ ds := by
        rw [List.mem_toArray, List.mem_map]
        exact ⟨fun ⟨_, h, e⟩ => clauseValue_inj e ▸ h, fun h => ⟨d, h, rfl⟩⟩
      rw [← back, hv, (Array.swap_perm hn hl).mem_iff, Array.mem_push, back]
      exact or_congr_right ⟨clauseValue_inj, congrArg _⟩
    refine ⟨G, hG, ?_⟩
    have : F.count = G.count := same_count (Int.ofNat.inj hs) fun σ => by
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro h
        exact List.all_eq_true.mpr fun d hd => List.all_eq_true.mp h d (mem.mpr (.inl hd))
      · intro hσ
        refine List.all_eq_true.mpr fun d hd => ?_
        rcases mem.mp hd with hd | e
        · exact List.all_eq_true.mp hσ d hd
        · exact e ▸ hP σ hσ
    rw [← this]
    exact (Option.some.inj hr).symm

theorem admitted : clauses.lib.Admitted := by
  intro i f run hf hr hc
  match i with
  | 0 | 1 | 2 | 3 | 4 | 10 | 11 | 12 => cases hf; cases hc
  | 5 => cases hf; cases hr; exact empty_ok rfl
  | 6 => cases hf; cases hr; exact free_ok rfl
  | 7 => cases hf; cases hr; exact forced_ok rfl
  | 8 => cases hf; cases hr; exact merge_ok rfl
  | 9 => cases hf; cases hr; exact permute_ok rfl
  | 13 => cases hf; cases hr; exact pick_ok rfl
  | 14 => cases hf; cases hr; exact resolve_ok rfl
  | 15 => cases hf; cases hr; exact add_ok rfl rfl
  | 16 => cases hf; cases hr; exact drop_ok rfl rfl
  | _ + 17 => cases hf

end Cert.Clauses
