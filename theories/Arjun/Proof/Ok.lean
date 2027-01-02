import Arjun.Proof.Math
/-
What the types of `arjun.lib` promise about data.
-/
namespace Cert.Arjun
open Cert Cert.Count Cert.Cnf Cert.Components

set_option linter.unusedSimpArgs false

load_library arjun

variable {C : Calls}

def IsAtMost (v : Value) : Prop :=
  ∃ (n : Nat) (cs : List (List Int)) (vs : List Int) (m : Nat) (ds : List (List Int)) (ws : List Int),
    InScope n cs ∧ Components.Vars n vs ∧ InScope m ds ∧ Components.Vars m ws ∧ projected n cs (setN vs) ≤ projected m ds (setN ws) ∧
      v = .list #[problemValue n cs vs, problemValue m ds ws]

def IsReduced (v : Value) : Prop :=
  ∃ (n : Nat) (cs : List (List Int)) (vs : List Int) (m : Nat) (ds : List (List Int)) (ws : List Int) (k : Nat),
    InScope n cs ∧ Components.Vars n vs ∧ InScope m ds ∧ Components.Vars m ws ∧ projected n cs (setN vs) = 2 ^ k * projected m ds (setN ws) ∧
      v = .list #[problemValue n cs vs, problemValue m ds ws, .int k]

theorem problem_inj {n m : Int} {cs ds : List (List Int)} {vs ws : List Int} (h : problemValue n cs vs = problemValue m ds ws) :
    n = m ∧ cs = ds ∧ vs = ws := by
  simp only [problemValue, Value.list.injEq, Array.mk.injEq, List.cons.injEq, and_true] at h
  obtain ⟨h1, h2⟩ := cnf_inj h.1
  exact ⟨h1, h2, ints_inj h.2.1⟩

theorem same_problem {C : Calls} {a b : Expr} {env} {n m cs ds vs ws} (h : (Expr.op2 .eq a b).eval C env = some (.bool true))
    (ha : a.eval C env = some (problemValue n cs vs)) (hb : b.eval C env = some (problemValue m ds ws)) : m = n ∧ ds = cs ∧ ws = vs := by
  obtain ⟨x, h1, h2⟩ := eq_true h
  rw [ha] at h1
  rw [hb, ← h1] at h2
  exact problem_inj (Option.some.inj h2)

theorem atMost_iff (hC : C[arjun.AtMost.invariant.pos]? = some arjun.AtMost.invariant.call) {v : Value} : arjun.AtMost.Ok C v ↔ IsAtMost v := by
  have cWellFormed : arjun.AtMost.invariant.calls[cnf.wellFormed.pos]? = some cnf.wellFormed.call := rfl
  have cProjectedCount : arjun.AtMost.invariant.calls[components.projectedCount.pos]? = some components.projectedCount.call := rfl
  constructor
  · rintro ⟨⟨x, _, rfl, hx, y, _, e, hy, e'⟩, _, _, hr, e'', h⟩
    cases e; cases e'; cases e''
    cases hC.symm.trans hr
    obtain ⟨_, h1, h⟩ := call_some h
    cases h1
    obtain ⟨n, cs, vs, rfl⟩ := problem_ok.mp hx
    obtain ⟨m, ds, ws, rfl⟩ := problem_ok.mp hy
    obtain ⟨h, h3⟩ := and_true h
    obtain ⟨h1, h2⟩ := and_true h
    rw [eval_call cWellFormed (vs := [cnfValue n cs]) rfl, wellFormed_run] at h1
    rw [eval_call cWellFormed (vs := [cnfValue m ds]) rfl, wellFormed_run] at h2
    obtain ⟨n, rfl, hc⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj h1))
    obtain ⟨m, rfl, hd⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj h2))
    obtain ⟨z, h4, h5⟩ := op1_some h3
    obtain ⟨a, b, ha, hb, h4⟩ := op2_some h4
    have ha' := (eval_call cProjectedCount (vs := [problemValue m ds ws]) rfl).symm.trans ha
    have hb' := (eval_call cProjectedCount (vs := [problemValue n cs vs]) rfl).symm.trans hb
    obtain ⟨hw, rfl⟩ := projectedCount_some hd ha'
    obtain ⟨hv, rfl⟩ := projectedCount_some hc hb'
    exact ⟨n, cs, vs, m, ds, ws, hc, hv, hd, hw, Int.ofNat_le.mp (not_lt_some h3 ha hb), rfl⟩
  · rintro ⟨n, cs, vs, m, ds, ws, hc, hv, hd, hw, h, rfl⟩
    refine ⟨⟨_, _, rfl, problem_ok.mpr ⟨_, _, _, rfl⟩, _, _, rfl, problem_ok.mpr ⟨_, _, _, rfl⟩, rfl⟩, _, _, hC, rfl, call_run rfl ?_⟩
    refine and_eval (and_eval ?_ ?_) ?_
    · rw [eval_call cWellFormed (vs := [cnfValue n cs]) rfl, wellFormed_run, wellFormedB_iff.mpr ⟨n, rfl, hc⟩]
    · rw [eval_call cWellFormed (vs := [cnfValue m ds]) rfl, wellFormed_run, wellFormedB_iff.mpr ⟨m, rfl, hd⟩]
    · exact le_eval ((eval_call cProjectedCount (vs := [problemValue m ds ws]) rfl).trans (projectedCount_run hd hw))
        ((eval_call cProjectedCount (vs := [problemValue n cs vs]) rfl).trans (projectedCount_run hc hv)) (Int.ofNat_le.mpr h)

theorem bit_some {a v : Value} (h : Op1.eval .bit a = some v) : ∃ k : Nat, a = .int k ∧ v = .int (2 ^ k : Nat) := by
  match a with
  | .int i =>
    by_cases hi : i < 0
    · simp [Op1.eval, hi] at h
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.not_lt.mp hi)
      exact ⟨k, rfl, (Option.some.inj ((op_bit k).symm.trans h)).symm⟩
  | .bool _ => cases h
  | .list _ => cases h

theorem reduced_iff (hC : C[arjun.Reduced.invariant.pos]? = some arjun.Reduced.invariant.call) {v : Value} : arjun.Reduced.Ok C v ↔ IsReduced v := by
  have cWellFormed : arjun.Reduced.invariant.calls[cnf.wellFormed.pos]? = some cnf.wellFormed.call := rfl
  have cProjectedCount : arjun.Reduced.invariant.calls[components.projectedCount.pos]? = some components.projectedCount.call := rfl
  constructor
  · rintro ⟨⟨x, _, rfl, hx, y, _, e, hy, z, _, e1, ⟨k, rfl⟩, e'⟩, _, _, hr, e'', h⟩
    cases e; cases e1; cases e'; cases e''
    cases hC.symm.trans hr
    obtain ⟨_, h1, h⟩ := call_some h
    cases h1
    obtain ⟨n, cs, vs, rfl⟩ := problem_ok.mp hx
    obtain ⟨m, ds, ws, rfl⟩ := problem_ok.mp hy
    obtain ⟨h, h3⟩ := and_true h
    obtain ⟨h1, h2⟩ := and_true h
    rw [eval_call cWellFormed (vs := [cnfValue n cs]) rfl, wellFormed_run] at h1
    rw [eval_call cWellFormed (vs := [cnfValue m ds]) rfl, wellFormed_run] at h2
    obtain ⟨n, rfl, hc⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj h1))
    obtain ⟨m, rfl, hd⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj h2))
    obtain ⟨z, h4, h5⟩ := eq_true h3
    obtain ⟨hv, rfl⟩ := projectedCount_some hc ((eval_call cProjectedCount (vs := [problemValue n cs vs]) rfl).symm.trans h4)
    obtain ⟨a, b, ha, hb, h6⟩ := op2_some h5
    obtain ⟨hw, rfl⟩ := projectedCount_some hd ((eval_call cProjectedCount (vs := [problemValue m ds ws]) rfl).symm.trans hb)
    obtain ⟨x, hx, ha⟩ := op1_some ha
    obtain ⟨k', rfl, rfl⟩ := bit_some ha
    cases hx
    rw [op_mul] at h6
    refine ⟨n, cs, vs, m, ds, ws, k', hc, hv, hd, hw, ?_, rfl⟩
    have := Value.int.inj (Option.some.inj h6)
    exact Int.ofNat.inj (this.symm.trans (Int.natCast_mul _ _).symm)
  · rintro ⟨n, cs, vs, m, ds, ws, k, hc, hv, hd, hw, h, rfl⟩
    refine ⟨⟨_, _, rfl, problem_ok.mpr ⟨_, _, _, rfl⟩, _, _, rfl, problem_ok.mpr ⟨_, _, _, rfl⟩, _, _, rfl, ⟨_, rfl⟩, rfl⟩, _, _, hC, rfl, call_run rfl ?_⟩
    refine and_eval (and_eval ?_ ?_) ?_
    · rw [eval_call cWellFormed (vs := [cnfValue n cs]) rfl, wellFormed_run, wellFormedB_iff.mpr ⟨n, rfl, hc⟩]
    · rw [eval_call cWellFormed (vs := [cnfValue m ds]) rfl, wellFormed_run, wellFormedB_iff.mpr ⟨m, rfl, hd⟩]
    · rw [eval_op2 ((eval_call cProjectedCount (vs := [problemValue n cs vs]) rfl).trans (projectedCount_run hc hv))
        ((eval_op2 ((eval_op1 rfl).trans (op_bit k)) ((eval_call cProjectedCount (vs := [problemValue m ds ws]) rfl).trans (projectedCount_run hd hw))).trans (op_mul _ _)),
        op_eq, h, Int.natCast_mul, decide_eq_true rfl]

end Cert.Arjun
