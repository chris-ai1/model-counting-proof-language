import Arjun.Proof.Admitted
/-
The proof of `simplify.lib`. All but the last function are those of `arjun.lib`.
-/
namespace Cert.Simplify
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Arjun

set_option linter.unusedSimpArgs false

load_library simplify

variable {C : Calls}

def IsSimplified (v : Value) : Prop :=
  ∃ (n : Nat) (cs : List (List Int)) (vs : List Int) (m : Nat) (ds : List (List Int)) (ws : List Int) (k : Nat),
    InScope n cs ∧ Components.Vars n vs ∧ InScope m ds ∧ Components.Vars m ws ∧ projected n cs (setN vs) = 2 ^ k * projected m ds (setN ws) ∧
      v = .list #[problemValue n cs vs, .list #[problemValue m ds ws, .int k]]

theorem simplified_iff (hC : C[67]? = some simplify.Simplified.invariant.call) {v : Value} : simplify.Simplified.Ok C v ↔ IsSimplified v := by
  have c2 : simplify.Simplified.invariant.calls[2]? = some cnf.wellFormed.call := rfl
  have c17 : simplify.Simplified.invariant.calls[17]? = some components.projectedCount.call := rfl
  constructor
  · rintro ⟨⟨x, _, rfl, hx, u, _, e, ⟨y, _, rfl, hy, z, _, e1, ⟨k, rfl⟩, e'⟩, e2⟩, _, _, hr, e'', h⟩
    cases e; cases e1; cases e'; cases e2; cases e''
    cases hC.symm.trans hr
    obtain ⟨_, h1, h⟩ := call_some h
    cases h1
    obtain ⟨n, cs, vs, rfl⟩ := problem_ok.mp hx
    obtain ⟨m, ds, ws, rfl⟩ := problem_ok.mp hy
    obtain ⟨h, h3⟩ := and_true h
    obtain ⟨h1, h2⟩ := and_true h
    rw [eval_call c2 (vs := [cnfValue n cs]) rfl, wellFormed_run] at h1
    rw [eval_call c2 (vs := [cnfValue m ds]) rfl, wellFormed_run] at h2
    obtain ⟨n, rfl, hc⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj h1))
    obtain ⟨m, rfl, hd⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj h2))
    obtain ⟨z, h4, h5⟩ := eq_true h3
    obtain ⟨hv, rfl⟩ := projectedCount_some hc ((eval_call c17 (vs := [problemValue n cs vs]) rfl).symm.trans h4)
    obtain ⟨a, b, ha, hb, h6⟩ := op2_some h5
    obtain ⟨hw, rfl⟩ := projectedCount_some hd ((eval_call c17 (vs := [problemValue m ds ws]) rfl).symm.trans hb)
    obtain ⟨x, hx, ha⟩ := op1_some ha
    obtain ⟨k', rfl, rfl⟩ := bit_some ha
    cases hx
    rw [op_mul] at h6
    refine ⟨n, cs, vs, m, ds, ws, k', hc, hv, hd, hw, ?_, rfl⟩
    have := Value.int.inj (Option.some.inj h6)
    exact Int.ofNat.inj (this.symm.trans (Int.natCast_mul _ _).symm)
  · rintro ⟨n, cs, vs, m, ds, ws, k, hc, hv, hd, hw, h, rfl⟩
    refine ⟨⟨_, _, rfl, problem_ok.mpr ⟨_, _, _, rfl⟩, _, _, rfl, ⟨_, _, rfl, problem_ok.mpr ⟨_, _, _, rfl⟩, _, _, rfl, ⟨_, rfl⟩, rfl⟩, rfl⟩, _, _, hC, rfl, call_run rfl ?_⟩
    refine and_eval (and_eval ?_ ?_) ?_
    · rw [eval_call c2 (vs := [cnfValue n cs]) rfl, wellFormed_run, wellFormedB_iff.mpr ⟨n, rfl, hc⟩]
    · rw [eval_call c2 (vs := [cnfValue m ds]) rfl, wellFormed_run, wellFormedB_iff.mpr ⟨m, rfl, hd⟩]
    · rw [eval_op2 ((eval_call c17 (vs := [problemValue n cs vs]) rfl).trans (projectedCount_run hc hv))
        ((eval_op2 ((eval_op1 rfl).trans (op_bit k)) ((eval_call c17 (vs := [problemValue m ds ws]) rfl).trans (projectedCount_run hd hw))).trans (op_mul _ _)),
        op_eq, h, Int.natCast_mul, decide_eq_true rfl]

theorem simplified_ok (hR : C[48]? = some arjun.Reduced.invariant.call) (hS : C[67]? = some simplify.Simplified.invariant.call) :
    Keeps C simplify.simplified simplify.simplified.call := by
  intro args v ha h
  match args, ha with
  | [x], ha =>
    obtain ⟨n, cs, vs, m, ds, ws, k, h1, h2, h3, h4, h5, rfl⟩ := (reduced_iff hR).mp ha.1
    cases h
    exact (simplified_iff hS).mpr ⟨n, cs, vs, m, ds, ws, k, h1, h2, h3, h4, h5, rfl⟩

theorem admitted : simplify.lib.Admitted := by
  intro i f run hf hr hc
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 27 | 28 | 29 | 30
  | 31 | 35 | 36 | 37 | 38 | 39 | 44 | 47 | 48 | 49 | 55 | 57 | 60 | 61 | 62 | 67 => cases hf; cases hc
  | 25 => cases hf; cases hr; exact start_ok rfl
  | 26 => cases hf; cases hr; exact learn_ok rfl
  | 32 => cases hf; cases hr; exact index_ok rfl rfl
  | 33 => cases hf; cases hr; exact empty_ok rfl rfl
  | 34 => cases hf; cases hr; exact product_ok rfl
  | 40 => cases hf; cases hr; exact imply_ok rfl rfl rfl
  | 41 => cases hf; cases hr; exact split_ok rfl rfl rfl
  | 42 => cases hf; cases hr; exact unsat_ok rfl rfl
  | 43 => cases hf; cases hr; exact same_ok rfl
  | 45 => cases hf; cases hr; exact whole_ok rfl rfl rfl
  | 46 => cases hf; cases hr; exact formula_ok
  | 50 => cases hf; cases hr; exact pick_ok
  | 51 => cases hf; cases hr; exact follows_ok rfl rfl
  | 52 => cases hf; cases hr; exact define_ok rfl
  | 53 => cases hf; cases hr; exact big_ok rfl
  | 54 => cases hf; cases hr; exact reduce_ok rfl rfl
  | 56 => cases hf; cases hr; exact twice_ok
  | 58 => cases hf; cases hr; exact determined_ok rfl rfl
  | 59 => cases hf; cases hr; exact reproject_ok rfl rfl
  | 63 => cases hf; cases hr; exact flips_ok rfl rfl
  | 64 => cases hf; cases hr; exact left_ok rfl
  | 65 => cases hf; cases hr; exact chain_ok rfl
  | 66 => cases hf; cases hr; exact back_ok rfl rfl
  | 68 => cases hf; cases hr; exact simplified_ok rfl rfl
  | _ + 69 => cases hf

end Cert.Simplify
