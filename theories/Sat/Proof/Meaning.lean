import Cnf.Proof.Final
import Cnf.Proof.Unit
import ProofKit.Frame
/-
What the definitions and types of `sat.lib` say, and why a RAT step keeps a model.
-/
namespace Cert.Sat
open Cert Cert.Count Cert.Cnf

set_option linter.unusedSimpArgs false

load_library sat

variable {C : Calls} {n : Nat}

/-- Is there a model? -/
def Model (cs : List (List Int)) : Prop := ∃ σ, cnf σ cs = true

theorem count_pos {cs : List (List Int)} (hc : InScope n cs) : 0 < (table n).countP (fun r => cnf (ofRow r) cs) ↔ Model cs := by
  rw [List.countP_pos_iff]
  constructor
  · rintro ⟨r, -, h⟩; exact ⟨_, h⟩
  · rintro ⟨σ, h⟩
    obtain ⟨r, hr, e⟩ := table_all n σ
    exact ⟨r, hr, (cnf_agree hc e).trans h⟩

theorem cnf_iff {σ : Assignment} {cs : List (List Int)} : cnf σ cs = true ↔ ∀ c ∈ cs, clause σ c = true := List.all_eq_true
theorem clause_iff {σ : Assignment} {c : List Int} : clause σ c = true ↔ ∃ l ∈ c, lit σ l = true := List.any_eq_true

theorem cnf_push {σ : Assignment} {cs : List (List Int)} {c : List Int} (h1 : cnf σ cs = true) (h2 : clause σ c = true) :
    cnf σ (cs ++ [c]) = true := by
  rw [cnf_iff] at h1 ⊢
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · exact h1 d hd
  · cases List.mem_singleton.mp hd; exact h2

/-- If all resolvents of `c` on `p` are true, then so is `c`, or it is once `p` is made true, which breaks no clause. -/
theorem rat {σ : Assignment} {cs : List (List Int)} {c : List Int} {p : Int} (hp : p ∈ c) (h0 : p ≠ 0)
    (h : cnf σ cs = true) (hr : ∀ d ∈ cs, -p ∈ d → p ∉ d → clause σ c = true ∨ ∃ l ∈ d, l ≠ -p ∧ lit σ l = true) : Model (cs ++ [c]) := by
  cases hc : clause σ c with
  | true => exact ⟨σ, cnf_push h hc⟩
  | false =>
    have keep (l : Int) (h1 : l ≠ -p) (h2 : lit σ l = true) : lit (fix σ p) l = true := by
      by_cases e : l = p
      · subst e; exact fix_same σ h0
      · rw [lit_agree (fix_other (by omega))]; exact h2
    refine ⟨fix σ p, cnf_push (cnf_iff.mpr fun d hd => clause_iff.mpr ?_) (clause_iff.mpr ⟨p, hp, fix_same σ h0⟩)⟩
    by_cases h1 : p ∈ d
    · exact ⟨p, h1, fix_same σ h0⟩
    by_cases h2 : -p ∈ d
    · obtain ⟨l, hl, a, b⟩ := (hr d hd h2 h1).resolve_left (by rw [hc]; simp)
      exact ⟨l, hl, keep l a b⟩
    · obtain ⟨l, hl, e⟩ := clause_iff.mp (cnf_iff.mp h d hd)
      exact ⟨l, hl, keep l (fun e => h2 (e ▸ hl)) e⟩

/-! `Solved` -/

def units (m : List Int) : List (List Int) := m.map fun l => [l]

theorem cnf_units {σ : Assignment} {m : List Int} : cnf σ (units m) = true ↔ ∀ l ∈ m, lit σ l = true := by
  simp [cnf, units, clause]

def answerValue (b : Bool) (m : List Int) : Value := .list #[.bool b, ints m]

theorem unitClauses_run (n : Int) (m : List Int) : sat.unitClauses.call [.int n, ints m] = some (cnfValue n (units m)) := by
  refine (push_loop m (fun l => ints [l]) (E := fun a w => [.int n, ints m, a, w]) (w := .int 0) ?_ ?_ ?_).elim
    fun w h => call_run (seq_run rfl h) ?_
  · exact places
  · ev []
  · intro k h a; ev [get_ints h]; rfl
  · have : (units m).map ints = m.map fun l => ints [l] := by simp [units]
    simp only [cnfValue, cls, this]; rfl

/-- The answer is right. -/
def Correct (n : Nat) (cs : List (List Int)) (b : Bool) (m : List Int) : Prop :=
  if b then (Scope n m ∧ ∃ σ, ∀ l ∈ m, lit σ l = true) ∧ ∀ σ, (∀ l ∈ m, lit σ l = true) → cnf σ cs = true
  else m = [] ∧ ¬ Model cs

theorem units_scope {m : List Int} : InScope n (units m) ↔ Scope n m := by simp [InScope, units, Scope]

theorem unitClauses_eval {C : Calls} (hC : C[sat.unitClauses.pos]? = some sat.unitClauses.call) {n cs b m} {u v : Value} :
    (Expr.call sat.unitClauses.pos (.op2 .push (.op2 .push (.const (.list #[])) (.op2 .get (.var 0) (.const (.int 0)))) (.op2 .get (.var 1) (.const (.int 1))))).eval C
      [cnfValue n cs, answerValue b m, u, v] = some (cnfValue n (units m)) :=
  (eval_call hC (vs := [.int n, ints m]) rfl).trans (unitClauses_run n m)

theorem ite_run {C : Calls} {c : Expr} {a b : Stmt} {env e} {r : Bool} (h : c.eval C env = some (.bool r))
    (h1 : (if r then a else b).exec C env = some e) : (Stmt.ite c a b).exec C env = some e := by
  cases r <;> (simp only [Stmt.exec, h]; exact h1)

theorem correct_iff {cs : List (List Int)} {b : Bool} {m : List Int} (hc : InScope n cs) :
    sat.correct.call [cnfValue n cs, answerValue b m] = some (.bool true) ↔ Correct n cs b m := by
  have cWellFormed : sat.correct.calls[cnf.wellFormed.pos]? = some cnf.wellFormed.call := rfl
  have cCount : sat.correct.calls[cnf.count.pos]? = some cnf.count.call := rfl
  have cEntails : sat.correct.calls[cnf.entails.pos]? = some cnf.entails.call := rfl
  have cUnitClauses : sat.correct.calls[sat.unitClauses.pos]? = some sat.unitClauses.call := rfl
  unfold Correct
  constructor
  · intro h
    obtain ⟨e, h, hr⟩ := call_some h
    obtain ⟨e1, h1, h2⟩ := seq_some h
    obtain ⟨v, hv, rfl⟩ := set_some h1
    cases (unitClauses_eval cUnitClauses).symm.trans hv
    cases b with
    | true =>
      obtain ⟨-, h⟩ := (ite_some h2).resolve_right fun h => by cases h.1
      obtain ⟨v, hx, rfl⟩ := set_some h
      cases hr
      obtain ⟨hx, h3⟩ := and_true hx
      obtain ⟨h1, h2⟩ := and_true hx
      rw [eval_call cWellFormed (vs := [cnfValue n (units m)]) rfl, wellFormed_run] at h1
      obtain ⟨k, e, hu⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj h1))
      cases Int.ofNat.inj e
      obtain ⟨x, y, hx, hy, hlt⟩ := lt_eval h2
      cases hx
      rw [eval_call cCount (vs := [cnfValue n (units m)]) rfl, count_run hu] at hy
      cases hy
      rw [eval_call cEntails (vs := [cnfValue n (units m), cls cs]) rfl, entails_run hu hc] at h3
      obtain ⟨σ, hσ⟩ := (count_pos hu).mp (by have := hlt.mp rfl; omega)
      exact ⟨⟨units_scope.mp hu, σ, cnf_units.mp hσ⟩, fun τ hτ =>
        (entails_all hu hc).mp (Value.bool.inj (Option.some.inj h3)) τ (cnf_units.mpr hτ)⟩
    | false =>
      obtain ⟨-, h⟩ := (ite_some h2).resolve_left fun h => by cases h.1
      obtain ⟨v, hx, rfl⟩ := set_some h
      cases hr
      obtain ⟨h1, h2⟩ := and_true hx
      obtain ⟨x, hx, hy⟩ := eq_true h1
      cases hy
      obtain ⟨x, hx', hy⟩ := eq_true h2
      cases hy
      rw [eval_call cCount (vs := [cnfValue n cs]) rfl, count_run hc] at hx'
      have h0 := Value.int.inj (Option.some.inj hx')
      ev_at hx [answerValue]
      exact ⟨hx, fun h => by have := (count_pos hc).mpr h; omega⟩
  · intro h
    refine call_run (seq_run (e := [cnfValue n cs, answerValue b m, cnfValue n (units m), .int 0])
      (e' := [cnfValue n cs, answerValue b m, cnfValue n (units m), .bool true]) ?_ (ite_run (r := b) rfl ?_)) rfl
    · refine (exec_set [cnfValue n cs, answerValue b m, .int 0, .int 0] 2 _).trans ?_
      rw [unitClauses_eval cUnitClauses]; rfl
    · cases b with
      | true =>
        obtain ⟨⟨hu, σ, hσ⟩, hall⟩ := h
        have hu := units_scope.mpr hu
        have hpos := (count_pos hu).mpr ⟨σ, cnf_units.mpr hσ⟩
        refine (exec_set _ _ _).trans ?_
        have e := eval_op2 (C := sat.correct.calls) (o := .and) (x := .bool true) (y := .bool true) (eval_op2 (o := .and) (x := .bool true) (y := .bool true)
          (a := .call sat.wellFormed.pos (.op2 .push (.const (.list #[])) (.var 2)))
          (b := .op2 .lt (.const (.int 0)) (.call sat.count.pos (.op2 .push (.const (.list #[])) (.var 2)))) ?_ ?_)
          (b := .call sat.entails.pos (.op2 .push (.op2 .push (.const (.list #[])) (.var 2)) (.op2 .get (.var 0) (.const (.int 1)))))
          (env := [cnfValue n cs, answerValue true m, cnfValue n (units m), .int 0]) ?_
        · rw [e]; rfl
        · rw [eval_call cWellFormed (vs := [cnfValue n (units m)]) rfl, wellFormed_run, wellFormedB_iff.mpr ⟨n, rfl, hu⟩]
        · rw [eval_op2 (eval_const _ _) ((eval_call cCount (vs := [cnfValue n (units m)]) rfl).trans (count_run hu)), op_lt,
            decide_eq_true (by omega)]
        · rw [eval_call cEntails (vs := [cnfValue n (units m), cls cs]) rfl, entails_run hu hc,
            (entails_all hu hc).mpr fun τ hτ => hall τ (cnf_units.mp hτ)]
      | false =>
        obtain ⟨rfl, hn⟩ := h
        have h0 := mt (count_pos hc).mp hn
        refine (exec_set _ _ _).trans ?_
        rw [eval_op2 (x := .bool true) (y := .bool true) rfl ?_]
        · rfl
        · rw [eval_op2 ((eval_call cCount (vs := [cnfValue n cs]) rfl).trans (count_run hc)) (eval_const _ _), op_eq]
          rw [decide_eq_true (congrArg Value.int (by omega))]

def IsSolved (v : Value) : Prop :=
  ∃ (n : Nat) (cs : List (List Int)) (b : Bool) (m : List Int), InScope n cs ∧ Correct n cs b m ∧ v = .list #[cnfValue n cs, answerValue b m]

theorem solved_iff (hC : C[sat.Solved.invariant.pos]? = some sat.Solved.invariant.call) {v : Value} : sat.Solved.Ok C v ↔ IsSolved v := by
  have cWellFormed : sat.Solved.invariant.calls[cnf.wellFormed.pos]? = some cnf.wellFormed.call := rfl
  have cCorrect : sat.Solved.invariant.calls[sat.correct.pos]? = some sat.correct.call := rfl
  constructor
  · rintro ⟨⟨x, _, rfl, hF, y, _, e, ⟨z, _, rfl, ⟨b, rfl⟩, w, _, e1, hm, e2⟩, e'⟩, _, _, hr, e'', h⟩
    cases e; cases e'; cases e''; cases e1; cases e2
    cases hC.symm.trans hr
    obtain ⟨_, h1, h⟩ := call_some h
    cases h1
    obtain ⟨n, cs, rfl⟩ := cnf_ok.mp hF
    obtain ⟨m, rfl⟩ := (ints_ok _).mp hm
    obtain ⟨h1, h2⟩ := and_true h
    rw [eval_call cWellFormed (vs := [cnfValue n cs]) rfl, wellFormed_run] at h1
    obtain ⟨n, rfl, hc⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj h1))
    rw [eval_call cCorrect (vs := [cnfValue n cs, answerValue b m]) rfl] at h2
    exact ⟨n, cs, b, m, hc, (correct_iff hc).mp h2, rfl⟩
  · rintro ⟨n, cs, b, m, hc, hr, rfl⟩
    refine ⟨⟨_, _, rfl, cnf_ok.mpr ⟨_, _, rfl⟩, _, _, rfl, ⟨_, _, rfl, ⟨b, rfl⟩, _, _, rfl, (ints_ok _).mpr ⟨m, rfl⟩, rfl⟩, rfl⟩,
      _, _, hC, rfl, call_run rfl ?_⟩
    refine (eval_op2 (x := .bool true) (y := .bool true) ?_ ?_).trans rfl
    · rw [eval_call cWellFormed (vs := [cnfValue n cs]) rfl, wellFormed_run, wellFormedB_iff.mpr ⟨n, rfl, hc⟩]
    · exact (eval_call cCorrect (vs := [cnfValue n cs, answerValue b m]) rfl).trans ((correct_iff hc).mpr hr)

/-! `Derivation` -/

def IsDerivation (v : Value) : Prop :=
  ∃ (n : Nat) (cs : List (List Int)) (m : Nat) (ds : List (List Int)), InScope n cs ∧ InScope m ds ∧ (Model cs → Model ds) ∧
    v = .list #[cnfValue n cs, cnfValue m ds]

theorem derivation_iff (hC : C[sat.Derivation.invariant.pos]? = some sat.Derivation.invariant.call) {v : Value} : sat.Derivation.Ok C v ↔ IsDerivation v := by
  have cWellFormed : sat.Derivation.invariant.calls[cnf.wellFormed.pos]? = some cnf.wellFormed.call := rfl
  have cCount : sat.Derivation.invariant.calls[cnf.count.pos]? = some cnf.count.call := rfl
  constructor
  · rintro ⟨⟨x, _, rfl, hF, y, _, e, hG, e'⟩, _, _, hr, e3, h⟩
    cases e; cases e'; cases e3
    cases hC.symm.trans hr
    obtain ⟨_, h1, h⟩ := call_some h
    cases h1
    obtain ⟨n, cs, rfl⟩ := cnf_ok.mp hF
    obtain ⟨m, ds, rfl⟩ := cnf_ok.mp hG
    obtain ⟨h, h3⟩ := and_true h
    obtain ⟨h1, h2⟩ := and_true h
    rw [eval_call cWellFormed (vs := [cnfValue n cs]) rfl, wellFormed_run] at h1
    rw [eval_call cWellFormed (vs := [cnfValue m ds]) rfl, wellFormed_run] at h2
    obtain ⟨n, rfl, hc⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj h1))
    obtain ⟨m, rfl, hd⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj h2))
    refine ⟨n, cs, m, ds, hc, hd, fun hm => ?_, rfl⟩
    have hm := (count_pos hc).mpr hm
    refine (count_pos hd).mp ?_
    rcases or_true h3 with h | h
    · obtain ⟨z, h4, h5⟩ := eq_true h
      cases h5
      rw [eval_call cCount (vs := [cnfValue n cs]) rfl, count_run hc] at h4
      have := Value.int.inj (Option.some.inj h4)
      omega
    · obtain ⟨a, b, ha, hb, hlt⟩ := lt_eval h
      cases ha
      rw [eval_call cCount (vs := [cnfValue m ds]) rfl, count_run hd] at hb
      cases hb
      have := hlt.mp rfl
      omega
  · rintro ⟨n, cs, m, ds, hc, hd, hk, rfl⟩
    refine ⟨⟨_, _, rfl, cnf_ok.mpr ⟨_, _, rfl⟩, _, _, rfl, cnf_ok.mpr ⟨_, _, rfl⟩, rfl⟩, _, _, hC, rfl, call_run rfl ?_⟩
    refine (eval_op2 (eval_op2 ((eval_call cWellFormed (vs := [cnfValue n cs]) rfl).trans (wellFormed_run _ _))
      ((eval_call cWellFormed (vs := [cnfValue m ds]) rfl).trans (wellFormed_run _ _)))
      (eval_op2 ((eval_op2 ((eval_call cCount (vs := [cnfValue n cs]) rfl).trans (count_run hc)) (eval_const _ _)).trans (op_eq _ _))
        ((eval_op2 (eval_const _ _) ((eval_call cCount (vs := [cnfValue m ds]) rfl).trans (count_run hd))).trans (op_lt _ _)))).trans ?_
    rw [wellFormedB_iff.mpr ⟨n, rfl, hc⟩, wellFormedB_iff.mpr ⟨m, rfl, hd⟩, op_and]
    have : (decide (Value.int ((table n).countP fun r => cnf (ofRow r) cs) = .int 0) ||
        decide ((0 : Int) < ((table m).countP fun r => cnf (ofRow r) ds : Nat))) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, Value.int.injEq]
      by_cases h : Model cs
      · have := (count_pos hd).mpr (hk h); exact .inr (by omega)
      · have := mt (count_pos hc).mp h; exact .inl (by omega)
    rw [this]; rfl

end Cert.Sat
