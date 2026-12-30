import Arjun.Proof.Reduce
/-
The proof of `arjun.lib`: every function keeps the invariants. Those of `components.lib` are the same functions, with the same proofs.
-/
namespace Cert.Arjun
open Cert Cert.Count Cert.Cnf Cert.Components

set_option linter.unusedSimpArgs false

variable {C : Calls}

def IsReduced (v : Value) : Prop :=
  ∃ (n : Nat) (cs : List (List Int)) (m : Nat) (ds : List (List Int)) (k : Int), InScope n cs ∧ InScope m ds ∧
    (number n cs : Int) = k * number m ds ∧ v = .list #[cnfValue n cs, cnfValue m ds, .int k]

theorem reduced_iff (hC : C[34]? = some arjun.Reduced.invariant.call) {v : Value} : arjun.Reduced.Ok C v ↔ IsReduced v := by
  have c2 : arjun.Reduced.invariant.calls[2]? = some cnf.wellFormed.call := rfl
  have c6 : arjun.Reduced.invariant.calls[6]? = some cnf.count.call := rfl
  constructor
  · rintro ⟨⟨x, _, rfl, hF, y, _, e, hG, z, _, e', ⟨k, rfl⟩, e''⟩, _, _, hr, e3, h⟩
    cases e; cases e'; cases e''; cases e3
    cases hC.symm.trans hr
    obtain ⟨_, h1, h⟩ := call_some h
    cases h1
    obtain ⟨n, cs, rfl⟩ := cnf_ok.mp hF
    obtain ⟨m, ds, rfl⟩ := cnf_ok.mp hG
    obtain ⟨h, h3⟩ := and_true h
    obtain ⟨h1, h2⟩ := and_true h
    rw [eval_call c2 (vs := [cnfValue n cs]) rfl, wellFormed_run] at h1
    rw [eval_call c2 (vs := [cnfValue m ds]) rfl, wellFormed_run] at h2
    obtain ⟨n, rfl, hc⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj h1))
    obtain ⟨m, rfl, hd⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj h2))
    obtain ⟨z, h4, h5⟩ := eq_true h3
    rw [eval_call c6 (vs := [cnfValue n cs]) rfl, count_run hc] at h4
    cases h4
    rw [eval_op2 (x := .int k) rfl ((eval_call c6 (vs := [cnfValue m ds]) rfl).trans (count_run hd)), op_mul] at h5
    exact ⟨n, cs, m, ds, k, hc, hd, (Value.int.inj (Option.some.inj h5)).symm, rfl⟩
  · rintro ⟨n, cs, m, ds, k, hc, hd, hk, rfl⟩
    refine ⟨⟨_, _, rfl, cnf_ok.mpr ⟨_, _, rfl⟩, _, _, rfl, cnf_ok.mpr ⟨_, _, rfl⟩, _, _, rfl, ⟨_, rfl⟩, rfl⟩, _, _, hC, rfl, call_run rfl ?_⟩
    refine (eval_op2 (eval_op2 ((eval_call c2 (vs := [cnfValue n cs]) rfl).trans (wellFormed_run _ _))
      ((eval_call c2 (vs := [cnfValue m ds]) rfl).trans (wellFormed_run _ _)))
      (eval_op2 ((eval_call c6 (vs := [cnfValue n cs]) rfl).trans (count_run hc))
        ((eval_op2 (x := .int k) rfl ((eval_call c6 (vs := [cnfValue m ds]) rfl).trans (count_run hd))).trans (op_mul _ _)))).trans ?_
    unfold number at hk
    rw [wellFormedB_iff.mpr ⟨n, rfl, hc⟩, wellFormedB_iff.mpr ⟨m, rfl, hd⟩, decide_eq_true (congrArg Value.int hk)]
    rfl

variable (hR : C[34]? = some arjun.Reduced.invariant.call) (hN : C[18]? = some components.Counted.invariant.call)

include hR in
theorem reduce_ok : Keeps C arjun.reduce arjun.reduce.call := by
  intro args v ha h
  refine (reduced_iff hR).mpr ?_
  match args, ha with
  | [x, y, z, w], ha =>
    obtain ⟨hx, ⟨top, rfl⟩, hz, hw, -⟩ := ha
    obtain ⟨m, cs, rfl⟩ := cnf_ok.mp hx
    obtain ⟨rs, rfl⟩ := (list_ok round_ok _).mp hz
    obtain ⟨names, rfl⟩ := (ints_ok _).mp hw
    obtain ⟨e', h, hr⟩ := call_some h
    obtain ⟨e1, h1, h⟩ := seq_some h
    obtain ⟨hq, rfl⟩ := require_some h1
    obtain ⟨hq, hm⟩ := and_true hq
    rw [eval_call (run := cnf.wellFormed.call) rfl (vs := [cnfValue m cs]) rfl, wellFormed_run] at hq
    obtain ⟨m, rfl, hc⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj hq))
    have hm := not_lt_some hm rfl rfl
    refine start_some rfl rfl rfl hc hm rfl rfl (fun e2 h n _ hd p0 p2 p3 => ?_) h
    obtain ⟨e3, h1, h2⟩ := seq_some h
    have hd := rounds_some hd p2 h1
    obtain ⟨m', ds, k, hds, hn, hv⟩ := finish_some hd (((exec_keeps h1).2 0 rfl).trans p0) (((exec_keeps h1).2 3 rfl).trans p3) h2
    exact ⟨m, cs, m', ds, k, hc, hds, by rw [hn, Int.natCast_mul], Option.some.inj (hr.symm.trans hv)⟩

include hR in
theorem chain_ok : Keeps C arjun.chain arjun.chain.call := by
  intro args v ha h
  refine (reduced_iff hR).mpr ?_
  match args, ha with
  | [x, y], ha =>
    obtain ⟨n, cs, m, ds, k, hc, -, hk, rfl⟩ := (reduced_iff hR).mp ha.1
    obtain ⟨m', ds', p, fs, j, -, hf, hj, rfl⟩ := (reduced_iff hR).mp ha.2.1
    obtain ⟨env, h, hr⟩ := call_some h
    obtain ⟨hq, rfl⟩ := require_some h
    obtain ⟨e, rfl⟩ := same_cnf (n := m) (m := m') (cs := ds) (ds := ds') hq rfl rfl
    cases Int.ofNat.inj e
    exact ⟨n, cs, p, fs, k * j, hc, hf, by rw [hk, hj, Int.mul_assoc], (Option.some.inj hr).symm⟩

include hR in
theorem result_ok : Keeps C arjun.result arjun.result.call := by
  intro args v ha h
  match args, ha with
  | [x], ha =>
    obtain ⟨n, cs, m, ds, k, -, -, -, rfl⟩ := (reduced_iff hR).mp ha.1
    obtain ⟨env, h, hr⟩ := call_some h
    cases h
    exact cnf_ok.mpr ⟨m, ds, (Option.some.inj hr).symm⟩

include hR hN in
theorem back_ok : Keeps C arjun.back arjun.back.call := by
  intro args v ha h
  refine (counted_iff hN).mpr ?_
  match args, ha with
  | [x, y], ha =>
    obtain ⟨n, cs, m, ds, k, hc, -, hk, rfl⟩ := (reduced_iff hR).mp ha.1
    obtain ⟨m', ds', -, rfl⟩ := (counted_iff hN).mp ha.2.1
    obtain ⟨env, h, hr⟩ := call_some h
    obtain ⟨hq, rfl⟩ := require_some h
    obtain ⟨e, rfl⟩ := same_cnf (n := m) (m := m') (cs := ds) (ds := ds') hq rfl rfl
    cases Int.ofNat.inj e
    refine ⟨n, cs, hc, (Option.some.inj hr).symm.trans ?_⟩
    show Value.list #[cnfValue n cs, .int (k * number m ds')] = .list #[cnfValue n cs, .int (number n cs)]
    rw [hk]

theorem admitted : arjun.lib.Admitted := by
  intro i f run hf hr hc
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 21 | 22 | 26 | 27 | 28 | 32 | 34 => cases hf; cases hc
  | 19 => cases hf; cases hr; exact start_ok rfl
  | 20 => cases hf; cases hr; exact learn_ok rfl
  | 23 => cases hf; cases hr; exact index_ok rfl rfl
  | 24 => cases hf; cases hr; exact empty_ok rfl rfl
  | 25 => cases hf; cases hr; exact product_ok rfl
  | 29 => cases hf; cases hr; exact imply_ok rfl rfl rfl
  | 30 => cases hf; cases hr; exact split_ok rfl rfl rfl
  | 31 => cases hf; cases hr; exact unsat_ok rfl rfl
  | 33 => cases hf; cases hr; exact whole_ok rfl rfl
  | 35 => cases hf; cases hr; exact reduce_ok rfl
  | 36 => cases hf; cases hr; exact chain_ok rfl
  | 37 => cases hf; cases hr; exact result_ok rfl
  | 38 => cases hf; cases hr; exact back_ok rfl rfl
  | _ + 39 => cases hf

end Cert.Arjun
