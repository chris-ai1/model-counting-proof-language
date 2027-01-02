import Weights.Proof.Meaning
import Weights.Proof.Table
/-
What the types of `weights.lib` promise about data, in terms of `Math.lean`.
-/
namespace Cert.Weights
open Cert Cert.Count Cert.Cnf Cert.Components

set_option linter.unusedSimpArgs false

def wcomponentValue (n : Int) (cs : List (List Int)) (S : Int) (wl : List (List Frac)) (V : Int) (outer : List Int) (K : Int) (x : Frac) :
    Value := .list #[cnfValue n cs, .int S, wsValue wl, .int V, ints outer, .int K, x.value]

/-- A set of ways between the bounds, and `x` is the sum of their weights. -/
def IsWComponent (v : Value) : Prop :=
  ∃ (n : Nat) (cs : List (List Int)) (S V : Nat) (wl : List (List Frac)) (outer : List Int) (K : Nat) (x : Frac) (W : Assignment → Bool),
    InScope n cs ∧ OkW n wl ∧ Scope n outer ∧ 0 < x.den ∧
    Ways cs n S V (fun σ => cnf σ cs = true ∧ clause σ outer = false) K [] W ∧ x.num = total n (V &&& S) (wfun wl) W ∧
    v = wcomponentValue n cs S wl V outer K x

def IsWeighted (v : Value) : Prop :=
  ∃ (n : Nat) (cs : List (List Int)) (vs : List Int) (wl : List (List Frac)) (x : Frac), InScope n cs ∧ Components.Vars n vs ∧ OkW n wl ∧
    0 < x.den ∧ x.num = (countF n cs (setN vs) wl).num ∧ v = .list #[wproblemValue n cs vs wl, x.value]

variable {C : Calls}

/-! Types without an invariant -/

theorem num_ok (v : Value) : weights.Num.Ok C v ↔ ∃ q : Frac, v = q.value := by
  constructor
  · rintro ⟨x, _, rfl, ⟨a, rfl⟩, y, _, e, ⟨b, rfl⟩, z, _, e', ⟨c, rfl⟩, e''⟩
    cases e; cases e'; cases e''
    exact ⟨⟨a, b, c⟩, rfl⟩
  · rintro ⟨q, rfl⟩
    exact ⟨_, _, rfl, ⟨_, rfl⟩, _, _, rfl, ⟨_, rfl⟩, _, _, rfl, ⟨_, rfl⟩, rfl⟩

theorem pair_ok (v : Value) : (Ty.list weights.Num).Ok C v ↔ ∃ l, v = pairValue l := list_ok num_ok v
theorem ws_ok (v : Value) : (Ty.list (.list weights.Num)).Ok C v ↔ ∃ wl, v = wsValue wl := list_ok pair_ok v

theorem wproblem_ok {v : Value} : weights.WProblem.Ok C v ↔ ∃ n cs vs wl, v = wproblemValue n cs vs wl := by
  constructor
  · rintro ⟨x, _, rfl, hx, y, _, e, hy, z, _, e', hz, e''⟩
    cases e; cases e'; cases e''
    obtain ⟨n, cs, rfl⟩ := cnf_ok.mp hx
    obtain ⟨vs, rfl⟩ := (ints_ok _).mp hy
    obtain ⟨wl, rfl⟩ := (ws_ok _).mp hz
    exact ⟨n, cs, vs, wl, rfl⟩
  · rintro ⟨n, cs, vs, wl, rfl⟩
    exact ⟨_, _, rfl, cnf_ok.mpr ⟨_, _, rfl⟩, _, _, rfl, (ints_ok _).mpr ⟨_, rfl⟩, _, _, rfl, (ws_ok _).mpr ⟨_, rfl⟩, rfl⟩

/-! The sums as mathematics -/

theorem ext_iff {cs : List (List Int)} {n P : Nat} {outer : List Int} {b : List Bool} : extB cs n P outer b = true ↔
    ∃ r ∈ table n, (cnf (ofRow r) cs = true ∧ clause (ofRow r) outer = false) ∧ cut n P (ofRow r) = b := by
  simp [extB, and_assoc]

theorem way_iff {cs : List (List Int)} {n V P K : Nat} {b : List Bool} (hc : InScope n cs) : wayB cs n V P K b = true ↔
    ∃ r ∈ table n, Settled cs n V K (ofRow r) ∧ cut n P (ofRow r) = b := by
  simp [wayB, settledB_iff hc]

theorem cut_cut (n P : Nat) (σ : Assignment) : cut n P (ofRow (cut n P σ)) = cut n P σ := cut_agree fun _ hv => cut_in hv

theorem countF_num {n : Nat} {wl : List (List Frac)} (hw : OkW n wl) (cs : List (List Int)) (S : Nat) :
    0 < (countF n cs S wl).den ∧ (countF n cs S wl).num = total n S (wfun wl) (fun σ => extB cs n S [] (cut n S σ)) := by
  obtain ⟨h1, h2⟩ := fsum_num (fun r => if extB cs n S [] r then weightF wl S (ofRow r) n else fzero) (table n) fzero (by decide)
    fun r _ => by
      split
      · exact (weightF_num hw S _ n).1
      · decide
  refine ⟨h1, h2.trans ?_⟩
  rw [fzero_num, zero_add]
  have : ∀ r ∈ table n, (if extB cs n S [] r = true then weightF wl S (ofRow r) n else fzero).num =
      if extB cs n S [] r = true then wt (wfun wl) S n (ofRow r) else 0 := fun r _ => by
    split
    · exact (weightF_num hw S _ n).2
    · exact fzero_num
  rw [lsum_congr this]
  exact table_sum (fun r _ h => by
    obtain ⟨s, -, -, rfl⟩ := ext_iff.mp h
    exact cut_cut n S _) _

theorem waysSum_num {n : Nat} {wl : List (List Frac)} (hw : OkW n wl) (P m : Nat) : 0 < (waysSumF wl n P m).den ∧
    (waysSumF wl n P m).num = lsum (table n) (fun r => if m.testBit ((table n).idxOf r) = true then wt (wfun wl) P n (ofRow r) else 0) := by
  obtain ⟨h1, h2⟩ := fsum_num (fun j => if m.testBit j then weightF wl P (ofRow ((table n).getD j [])) n else fzero)
    (List.range (table n).length) fzero (by decide) fun r _ => by
      split
      · exact (weightF_num hw P _ n).1
      · decide
  refine ⟨h1, h2.trans ?_⟩
  rw [fzero_num, zero_add]
  have : ∀ j ∈ List.range (table n).length, (if m.testBit j = true then weightF wl P (ofRow ((table n).getD j [])) n else fzero).num =
      if m.testBit j = true then wt (wfun wl) P n (ofRow ((table n).getD j [])) else 0 := fun r _ => by
    split
    · exact (weightF_num hw P _ n).2
    · exact fzero_num
  rw [lsum_congr this]
  exact range_sum (table_nodup n) [] (fun j => m.testBit j) (fun r => wt (wfun wl) P n (ofRow r))

/-- The set with the numbers below `k` for which `f` holds. -/
def mask (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => mask f k ||| (if f k then 2 ^ k else 0)

theorem mask_bit (f : Nat → Bool) (j : Nat) : ∀ k, (mask f k).testBit j = (decide (j < k) && f j)
  | 0 => by simp [mask]
  | k + 1 => by
    rw [mask, Nat.testBit_or, mask_bit f j k]
    by_cases e : j = k
    · subst e; cases f j <;> simp
    · have : decide (j < k + 1) = decide (j < k) := by
        by_cases h : j < k
        · rw [decide_eq_true h, decide_eq_true (by omega)]
        · rw [decide_eq_false h, decide_eq_false (by omega)]
      rw [this]
      cases f k <;> simp [Nat.testBit_two_pow, show ¬ k = j from fun h => e h.symm]

theorem mask_lt (f : Nat → Bool) (k : Nat) : mask f k < 2 ^ k :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by rw [mask_bit, decide_eq_false (by omega)]; rfl

theorem waysOkB_iff {cs : List (List Int)} {n P V K m : Nat} {outer : List Int} : waysOkB cs n P V outer K m = true ↔
    ∀ r ∈ table n, (m.testBit ((table n).idxOf r) = true → wayB cs n V P K r = true) ∧
      (m.testBit ((table n).idxOf r) = false → extB cs n P outer r = false) := by
  simp only [waysOkB, List.all_eq_true, List.mem_range]
  constructor
  · intro h r hr
    have hj := List.idxOf_lt_length_of_mem hr
    have := h _ hj
    rw [getD_table hj, List.getElem_idxOf hj] at this
    cases e : m.testBit ((table n).idxOf r) <;> simp [e] at this ⊢ <;> exact this
  · intro h j hj
    have := h _ (List.getElem_mem hj)
    rw [(table_nodup n).idxOf_getElem j hj] at this
    rw [getD_table hj]
    cases e : m.testBit j <;> simp [e] at this ⊢ <;> exact this

theorem between_iff {n : Nat} {cs : List (List Int)} {outer : List Int} {wl : List (List Frac)} (hc : InScope n cs) (ho : Scope n outer)
    (hw : OkW n wl) {S V K : Nat} {x : Frac} (hx : 0 < x.den) : betweenB cs n S wl V outer K x = true ↔
    ∃ W, Ways cs n S V (fun σ => cnf σ cs = true ∧ clause σ outer = false) K [] W ∧ x.num = total n (V &&& S) (wfun wl) W := by
  have at_ {r} (hr : r ∈ table n) := List.idxOf_lt_length_of_mem hr
  constructor
  · intro h
    obtain ⟨m, -, h⟩ := List.any_eq_true.mp h
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    have h1 := waysOkB_iff.mp h1
    obtain ⟨hd, hs⟩ := waysSum_num hw (V &&& S) m
    refine ⟨fun σ => m.testBit ((table n).idxOf (cut n (V &&& S) σ)), ⟨fun σ τ ha => by rw [cut_agree ha], fun σ hσ => ?_, fun σ hσ => ?_⟩, ?_⟩
    · cases e : m.testBit ((table n).idxOf (cut n (V &&& S) σ))
      · have := (h1 _ (cut_mem n _ σ)).2 e
        obtain ⟨s, hs, es⟩ := table_all n σ
        rw [ext_iff.mpr ⟨s, hs, by rwa [cnf_agree hc es, clause_agree ho es], cut_agree fun v hv => es v hv.1 hv.2.1⟩] at this
        cases this
      · rfl
    · obtain ⟨s, -, h3, h4⟩ := (way_iff hc).mp ((h1 _ (cut_mem n _ σ)).1 hσ)
      exact ⟨ofRow s, agree_of_cut h4.symm, h3, by simp⟩
    · rw [← (feq_iff (by omega) (by omega)).mp h2, hs]
      exact table_sum (fun r hr h => by
        obtain ⟨s, -, -, rfl⟩ := (way_iff hc).mp ((h1 r hr).1 h)
        exact cut_cut n _ _) _
  · rintro ⟨W, hW, e⟩
    let f : Nat → Bool := fun j => W (ofRow ((table n).getD j [])) && low (V &&& S) n (ofRow ((table n).getD j []))
    have bit {r} (hr : r ∈ table n) : (mask f (table n).length).testBit ((table n).idxOf r) = (W (ofRow r) && low (V &&& S) n (ofRow r)) := by
      rw [mask_bit, decide_eq_true (at_ hr), Bool.true_and]
      show (W (ofRow ((table n).getD _ [])) && low (V &&& S) n (ofRow ((table n).getD _ []))) = _
      rw [getD_table (at_ hr), List.getElem_idxOf (at_ hr)]
    refine List.any_eq_true.mpr ⟨mask f (table n).length, List.mem_range.mpr (mask_lt _ _), (Bool.and_eq_true _ _).mpr ⟨?_, ?_⟩⟩
    · refine waysOkB_iff.mpr fun r hr => ⟨fun h => ?_, fun h => ?_⟩
      · rw [bit hr] at h
        obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
        obtain ⟨τ, ha, hs, -⟩ := hW.settled _ h1
        obtain ⟨s, hs', es⟩ := table_all n τ
        refine (way_iff hc).mpr ⟨s, hs', hs.keep fun v hv => ⟨hv, es v hv.1 hv.2.1⟩, ?_⟩
        rw [← cut_of_low hr h2]
        exact cut_agree fun v hv => (es v hv.1 hv.2.1).trans (ha v hv).symm
      · cases e' : extB cs n (V &&& S) outer r
        · rfl
        · obtain ⟨s, -, hq, rfl⟩ := ext_iff.mp e'
          rw [bit hr, low_of_cut (cut_cut n _ _), Bool.and_true, hW.dep _ (ofRow s) fun v hv => cut_in hv, hW.cover _ hq] at h
          cases h
    · obtain ⟨hd, hs⟩ := waysSum_num hw (V &&& S) (mask f (table n).length)
      refine (feq_iff (by omega) (by omega)).mpr ?_
      rw [hs, e]
      have : ∀ r ∈ table n, (if (mask f (table n).length).testBit ((table n).idxOf r) = true then wt (wfun wl) (V &&& S) n (ofRow r) else 0) =
          if (W (ofRow r) && low (V &&& S) n (ofRow r)) = true then wt (wfun wl) (V &&& S) n (ofRow r) else 0 := fun r hr => by rw [bit hr]
      rw [lsum_congr this, table_sum (p := fun r => W (ofRow r) && low (V &&& S) n (ofRow r))
        (fun r hr h => cut_of_low hr ((Bool.and_eq_true _ _).mp h).2)]
      refine sumOn_congr (fun σ => ?_) _
      rw [low_of_cut (cut_cut n _ _), Bool.and_true, hW.dep _ σ fun v hv => cut_in hv]

/-! `Weighted` -/

theorem den_some {e : Expr} {env : Env} {q : Frac} (h : (Expr.op2 .lt (.const (.int 0)) (.op2 .get e (.const (.int 2)))).eval C env = some (.bool true))
    (he : e.eval C env = some q.value) : 0 < q.den := by
  simpa [Expr.eval, he, Frac.value, op_get, get2, op_lt] using h

theorem den_eval {e : Expr} {env : Env} {q : Frac} (he : e.eval C env = some q.value) (h : 0 < q.den) :
    (Expr.op2 .lt (.const (.int 0)) (.op2 .get e (.const (.int 2)))).eval C env = some (.bool true) := by
  simp [Expr.eval, he, Frac.value, op_get, get2, op_lt, h]

theorem weighted_iff (hC : C[weights.Weighted.invariant.pos]? = some weights.Weighted.invariant.call) {v : Value} : weights.Weighted.Ok C v ↔ IsWeighted v := by
  have cWellFormed : weights.Weighted.invariant.calls[cnf.wellFormed.pos]? = some cnf.wellFormed.call := rfl
  have cOkWeights : weights.Weighted.invariant.calls[weights.okWeights.pos]? = some weights.okWeights.call := rfl
  have cNumEqual : weights.Weighted.invariant.calls[weights.numEqual.pos]? = some weights.numEqual.call := rfl
  have cWeightedCount : weights.Weighted.invariant.calls[weights.weightedCount.pos]? = some weights.weightedCount.call := rfl
  constructor
  · rintro ⟨⟨x, _, rfl, hP, y, _, e, hy, e'⟩, _, _, hr, e'', h⟩
    cases e; cases e'; cases e''
    cases hC.symm.trans hr
    obtain ⟨_, h1, h⟩ := call_some h
    cases h1
    obtain ⟨n, cs, vs, wl, rfl⟩ := wproblem_ok.mp hP
    obtain ⟨q, rfl⟩ := (num_ok _).mp hy
    obtain ⟨h, h4⟩ := and_true h
    obtain ⟨h, h3⟩ := and_true h
    obtain ⟨h1, h2⟩ := and_true h
    rw [eval_call cWellFormed (vs := [cnfValue n cs]) rfl, wellFormed_run] at h1
    obtain ⟨n, rfl, hc⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj h1))
    rw [eval_call cOkWeights (vs := [.int n, wsValue wl]) rfl, okWeights_run] at h2
    have hw := okB_iff.mp (Value.bool.inj (Option.some.inj h2))
    have hd := den_some h3 rfl
    cases e : weights.weightedCount.call [wproblemValue n cs vs wl] with
    | none => simp [Expr.eval, cNumEqual, cWeightedCount, op_push, e] at h4
    | some a =>
      obtain ⟨hv, rfl⟩ := weightedCount_some hc hw e
      simp [Expr.eval, cNumEqual, cWeightedCount, op_push, e, numEqual_run] at h4
      exact ⟨n, cs, vs, wl, q, hc, hv, hw, hd, (feq_iff (by omega) (by have := (countF_num hw cs (setN vs)).1; omega)).mp h4, rfl⟩
  · rintro ⟨n, cs, vs, wl, q, hc, hv, hw, hd, hx, rfl⟩
    refine ⟨⟨_, _, rfl, wproblem_ok.mpr ⟨_, _, _, _, rfl⟩, _, _, rfl, (num_ok _).mpr ⟨_, rfl⟩, rfl⟩, _, _, hC, rfl, call_run rfl ?_⟩
    refine and_eval (and_eval (and_eval ?_ ?_) (den_eval rfl hd)) ?_
    · rw [eval_call cWellFormed (vs := [cnfValue n cs]) rfl, wellFormed_run, wellFormedB_iff.mpr ⟨n, rfl, hc⟩]
    · rw [eval_call cOkWeights (vs := [.int n, wsValue wl]) rfl, okWeights_run, okB_iff.mpr hw]
    · simp [Expr.eval, cNumEqual, cWeightedCount, op_push, weightedCount_run hc hv hw, numEqual_run,
        (feq_iff (by omega) (by have := (countF_num hw cs (setN vs)).1; omega)).mpr hx]

/-! `WComponent` -/

theorem wcomponent_iff (hC : C[weights.WComponent.invariant.pos]? = some weights.WComponent.invariant.call) {v : Value} : weights.WComponent.Ok C v ↔ IsWComponent v := by
  have cInScope : weights.WComponent.invariant.calls[cnf.inScope.pos]? = some cnf.inScope.call := rfl
  have cWellFormed : weights.WComponent.invariant.calls[cnf.wellFormed.pos]? = some cnf.wellFormed.call := rfl
  have cOkWeights : weights.WComponent.invariant.calls[weights.okWeights.pos]? = some weights.okWeights.call := rfl
  have cBetween : weights.WComponent.invariant.calls[weights.between.pos]? = some weights.between.call := rfl
  constructor
  · rintro ⟨⟨x1, _, rfl, hF, x2, _, e1, ⟨S, rfl⟩, x3, _, e2, hW, x4, _, e3, ⟨V, rfl⟩, x5, _, e4, ho, x6, _, e5, ⟨K, rfl⟩,
      x7, _, e6, hx, e7⟩, _, _, hr, e8, h⟩
    cases e1; cases e2; cases e3; cases e4; cases e5; cases e6; cases e7; cases e8
    cases hC.symm.trans hr
    obtain ⟨_, h1, h⟩ := call_some h
    cases h1
    obtain ⟨n, cs, rfl⟩ := cnf_ok.mp hF
    obtain ⟨wl, rfl⟩ := (ws_ok _).mp hW
    obtain ⟨outer, rfl⟩ := (ints_ok _).mp ho
    obtain ⟨x, rfl⟩ := (num_ok _).mp hx
    obtain ⟨h, h8⟩ := and_true h
    obtain ⟨h, h7⟩ := and_true h
    obtain ⟨h, h6⟩ := and_true h
    obtain ⟨h, h5⟩ := and_true h
    obtain ⟨h, h4⟩ := and_true h
    obtain ⟨h, h3⟩ := and_true h
    obtain ⟨h1, h2⟩ := and_true h
    rw [eval_call cWellFormed (vs := [cnfValue n cs]) rfl, wellFormed_run] at h1
    obtain ⟨n, rfl, hc⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj h1))
    rw [eval_call cOkWeights (vs := [.int n, wsValue wl]) rfl, okWeights_run] at h2
    have hw := okB_iff.mp (Value.bool.inj (Option.some.inj h2))
    rw [eval_call cInScope (vs := [.int n, ints outer]) rfl, inScope_run] at h3
    have ho := scopeB_iff.mp (Value.bool.inj (Option.some.inj h3))
    obtain ⟨S, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h4)
    obtain ⟨V, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h5)
    obtain ⟨K, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h6)
    have hd := den_some h7 rfl
    rw [eval_call cBetween (vs := [cnfValue n cs, .int S, wsValue wl, .int V, ints outer, .int K, x.value]) rfl, between_run hc ho hw] at h8
    obtain ⟨W, hW, e⟩ := (between_iff hc ho hw hd).mp (Value.bool.inj (Option.some.inj h8))
    exact ⟨n, cs, S, V, wl, outer, K, x, W, hc, hw, ho, hd, hW, e, rfl⟩
  · rintro ⟨n, cs, S, V, wl, outer, K, x, W, hc, hw, ho, hd, hW, e, rfl⟩
    refine ⟨⟨_, _, rfl, cnf_ok.mpr ⟨_, _, rfl⟩, _, _, rfl, ⟨_, rfl⟩, _, _, rfl, (ws_ok _).mpr ⟨_, rfl⟩, _, _, rfl, ⟨_, rfl⟩, _, _, rfl,
      (ints_ok _).mpr ⟨_, rfl⟩, _, _, rfl, ⟨_, rfl⟩, _, _, rfl, (num_ok _).mpr ⟨_, rfl⟩, rfl⟩, _, _, hC, rfl, call_run rfl ?_⟩
    refine and_eval (and_eval (and_eval (and_eval (and_eval (and_eval (and_eval ?_ ?_) ?_) ?_) ?_) ?_) (den_eval rfl hd)) ?_
    · rw [eval_call cWellFormed (vs := [cnfValue n cs]) rfl, wellFormed_run, wellFormedB_iff.mpr ⟨n, rfl, hc⟩]
    · rw [eval_call cOkWeights (vs := [.int n, wsValue wl]) rfl, okWeights_run, okB_iff.mpr hw]
    · rw [eval_call cInScope (vs := [.int n, ints outer]) rfl, inScope_run, scopeB_iff.mpr ho]
    · exact le_eval rfl rfl (Int.natCast_nonneg _)
    · exact le_eval rfl rfl (Int.natCast_nonneg _)
    · exact le_eval rfl rfl (Int.natCast_nonneg _)
    · rw [eval_call cBetween (vs := [cnfValue n cs, .int S, wsValue wl, .int V, ints outer, .int K, x.value]) rfl, between_run hc ho hw,
        (between_iff hc ho hw hd).mpr ⟨W, hW, e⟩]

end Cert.Weights
