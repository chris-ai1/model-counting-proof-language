import Components.Proof.Meaning
/-
What the types of `components.lib` promise about data, in terms of `Math.lean`.
-/
namespace Cert.Components
open Cert Cert.Count Cert.Cnf

set_option linter.unusedSimpArgs false

def componentValue (n : Int) (cs : List (List Int)) (V : Int) (outer : List Int) (K k : Int) : Value :=
  .list #[cnfValue n cs, .int V, ints outer, .int K, .int k]

def branchValue (lits free hints : List Int) : Value := .list #[ints lits, ints free, ints hints]

def IsImplied (v : Value) : Prop :=
  ∃ (n : Nat) (cs ds : List (List Int)), InScope n cs ∧ InScope n ds ∧ (∀ σ, cnf σ cs = true → cnf σ ds = true) ∧
    v = .list #[cnfValue n cs, cls ds]

def IsComponent (v : Value) : Prop :=
  ∃ (n : Nat) (cs : List (List Int)) (V : Nat) (outer : List Int) (K k : Nat), InScope n cs ∧ Scope n outer ∧
    ComponentOk cs n V outer K k ∧ v = componentValue n cs V outer K k

def IsIndex (v : Value) : Prop :=
  ∃ (n : Int) (cs : List (List Int)) (occ : Value), components.occurrences.call [cnfValue n cs] = some occ ∧ v = .list #[cnfValue n cs, occ]

def IsCounted (v : Value) : Prop :=
  ∃ (n : Nat) (cs : List (List Int)), InScope n cs ∧ v = .list #[cnfValue n cs, .int ((table n).countP fun r => cnf (ofRow r) cs)]

variable {C : Calls}

/-! Types without an invariant -/

def rupValue (r : List Int × List Int) : Value := .list #[ints r.1, ints r.2]

theorem rup_ok (v : Value) : components.Rup.Ok C v ↔ ∃ r, v = rupValue r := by
  constructor
  · rintro ⟨x, _, rfl, hx, y, _, e, hy, e'⟩
    cases e; cases e'
    obtain ⟨c, rfl⟩ := (ints_ok _).mp hx
    obtain ⟨hs, rfl⟩ := (ints_ok _).mp hy
    exact ⟨(c, hs), rfl⟩
  · rintro ⟨⟨c, hs⟩, rfl⟩
    exact ⟨_, _, rfl, (ints_ok _).mpr ⟨_, rfl⟩, _, _, rfl, (ints_ok _).mpr ⟨_, rfl⟩, rfl⟩

theorem branch_some {v : Value} : components.Branch.Ok C v → ∃ lits free hints, v = branchValue lits free hints := by
  rintro ⟨x, _, rfl, hx, y, _, e, hy, z, _, e', hz, e''⟩
  cases e; cases e'; cases e''
  obtain ⟨a, rfl⟩ := (ints_ok _).mp hx
  obtain ⟨b, rfl⟩ := (ints_ok _).mp hy
  obtain ⟨c, rfl⟩ := (ints_ok _).mp hz
  exact ⟨a, b, c, rfl⟩

theorem split_some {v : Value} : components.Split.Ok C v → ∃ outer on l f h l' f' h',
    v = .list #[ints outer, .int on, branchValue l f h, branchValue l' f' h'] := by
  rintro ⟨x, _, rfl, hx, y, _, e, ⟨on, rfl⟩, z, _, e', hz, w, _, e'', hw, e'''⟩
  cases e; cases e'; cases e''; cases e'''
  obtain ⟨a, rfl⟩ := (ints_ok _).mp hx
  obtain ⟨l, f, h, rfl⟩ := branch_some hz
  obtain ⟨l', f', h', rfl⟩ := branch_some hw
  exact ⟨a, on, l, f, h, l', f', h', rfl⟩

/-! `Implied` -/

theorem implied_iff (hC : C[8]? = some components.Implied.invariant.call) {v : Value} : components.Implied.Ok C v ↔ IsImplied v := by
  have c2 : components.Implied.invariant.calls[2]? = some cnf.wellFormed.call := rfl
  have c7 : components.Implied.invariant.calls[7]? = some cnf.entails.call := rfl
  constructor
  · rintro ⟨⟨x, _, rfl, hF, y, _, e, hy, e'⟩, _, _, hr, e'', h⟩
    cases e; cases e'; cases e''
    cases hC.symm.trans hr
    obtain ⟨_, h1, h⟩ := call_some h
    cases h1
    obtain ⟨n, cs, rfl⟩ := cnf_ok.mp hF
    obtain ⟨ds, rfl⟩ := (cls_ok _).mp hy
    obtain ⟨h, h3⟩ := and_true h
    obtain ⟨h1, h2⟩ := and_true h
    rw [eval_call c2 (vs := [cnfValue n cs]) rfl, wellFormed_run] at h1
    rw [eval_call c2 (vs := [cnfValue n ds]) rfl, wellFormed_run] at h2
    obtain ⟨m, rfl, hc⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj h1))
    obtain ⟨m', e, hd⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj h2))
    cases Int.ofNat.inj e
    rw [eval_call c7 (vs := [cnfValue m cs, cls ds]) rfl, entails_run hc hd] at h3
    exact ⟨m, cs, ds, hc, hd, (entails_all hc hd).mp (Value.bool.inj (Option.some.inj h3)), rfl⟩
  · rintro ⟨n, cs, ds, hc, hd, hf, rfl⟩
    refine ⟨⟨_, _, rfl, cnf_ok.mpr ⟨_, _, rfl⟩, _, _, rfl, (cls_ok _).mpr ⟨_, rfl⟩, rfl⟩, _, _, hC, rfl, call_run rfl ?_⟩
    refine (eval_op2 (eval_op2 ((eval_call c2 (vs := [cnfValue n cs]) rfl).trans (wellFormed_run _ _))
      ((eval_call c2 (vs := [cnfValue n ds]) rfl).trans (wellFormed_run _ _)))
      ((eval_call c7 (vs := [cnfValue n cs, cls ds]) rfl).trans (entails_run hc hd))).trans ?_
    rw [wellFormedB_iff.mpr ⟨n, rfl, hc⟩, wellFormedB_iff.mpr ⟨n, rfl, hd⟩, (entails_all hc hd).mpr hf]
    rfl

/-! `Index` -/

theorem index_iff (hC : C[22]? = some components.Index.invariant.call) {v : Value} : components.Index.Ok C v → IsIndex v := by
  rintro ⟨⟨x, _, rfl, hF, y, _, e, hy, e'⟩, _, _, hr, e'', h⟩
  cases e; cases e'; cases e''
  cases hC.symm.trans hr
  obtain ⟨_, h1, h⟩ := call_some h
  cases h1
  obtain ⟨n, cs, rfl⟩ := cnf_ok.mp hF
  obtain ⟨z, h1, h2⟩ := eq_true h
  cases h1
  rw [eval_call (run := components.occurrences.call) rfl (vs := [cnfValue n cs]) rfl] at h2
  exact ⟨n, cs, _, h2, rfl⟩

/-! `Component` -/

theorem upper_iff {n V k : Nat} {cs : List (List Int)} {outer : List Int} (hc : InScope n cs) (ho : Scope n outer) :
    (table n).countP (extB cs n V outer) ≤ k ↔ Upper n V (fun σ => cnf σ cs = true ∧ clause σ outer = false) k := by
  have ext {b : List Bool} : extB cs n V outer b = true ↔
      ∃ r ∈ table n, (cnf (ofRow r) cs = true ∧ clause (ofRow r) outer = false) ∧ cut n V (ofRow r) = b := by
    simp [extB, and_assoc]
  constructor
  · refine upper_of (fun σ τ h hq => ?_) fun r hr hq => ext.mpr ⟨r, hr, hq, rfl⟩
    rwa [← cnf_agree hc h, ← clause_agree ho h]
  · refine of_upper fun r _ h => ?_
    obtain ⟨s, hs, hq, e⟩ := ext.mp h
    exact ⟨s, hs, hq, e.symm⟩

theorem lower_iff {n V K k : Nat} {cs : List (List Int)} (hc : InScope n cs) :
    k ≤ (table n).countP (fun r => decide (cut n V (ofRow r) = r) && settledB cs V K (ofRow r)) ↔ Lower cs n V K [] k := by
  constructor
  · refine lower_of fun r _ h => ?_
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    exact ⟨of_decide_eq_true h1, (settledB_iff hc).mp h2⟩
  · refine of_lower fun r _ h1 h2 => ?_
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true h1, (settledB_iff hc).mpr h2⟩

theorem component_iff (hC : C[17]? = some components.Component.invariant.call) {v : Value} : components.Component.Ok C v ↔ IsComponent v := by
  have c1 : components.Component.invariant.calls[1]? = some cnf.inScope.call := rfl
  have c2 : components.Component.invariant.calls[2]? = some cnf.wellFormed.call := rfl
  have c15 : components.Component.invariant.calls[15]? = some components.extendableCount.call := rfl
  have c16 : components.Component.invariant.calls[16]? = some components.settledCount.call := rfl
  constructor
  · rintro ⟨⟨x1, _, rfl, hF, x2, _, e1, ⟨V, rfl⟩, x3, _, e2, ho, x4, _, e3, ⟨K, rfl⟩, x5, _, e4, ⟨k, rfl⟩, e5⟩, _, _, hr, e6, h⟩
    cases e1; cases e2; cases e3; cases e4; cases e5; cases e6
    cases hC.symm.trans hr
    obtain ⟨_, h1, h⟩ := call_some h
    cases h1
    obtain ⟨n, cs, rfl⟩ := cnf_ok.mp hF
    obtain ⟨outer, rfl⟩ := (ints_ok _).mp ho
    obtain ⟨h, h6⟩ := and_true h
    obtain ⟨h, h5⟩ := and_true h
    obtain ⟨h, h4⟩ := and_true h
    obtain ⟨h, h3⟩ := and_true h
    obtain ⟨h1, h2⟩ := and_true h
    rw [eval_call c2 (vs := [cnfValue n cs]) rfl, wellFormed_run] at h1
    rw [eval_call c1 (vs := [.int n, ints outer]) rfl, inScope_run] at h2
    obtain ⟨n, rfl, hc⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj h1))
    have ho := scopeB_iff.mp (Value.bool.inj (Option.some.inj h2))
    obtain ⟨V, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h3)
    obtain ⟨K, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h4)
    have h5 := not_lt_some h5 rfl ((eval_call c15 (vs := [cnfValue n cs, .int V, ints outer]) rfl).trans (extendableCount_run hc ho))
    have h6 := not_lt_some h6 ((eval_call c16 (vs := [cnfValue n cs, .int V, .int K]) rfl).trans (settledCount_run hc)) rfl
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (a := k) (by omega)
    exact ⟨n, cs, V, outer, K, k, hc, ho, ⟨(upper_iff hc ho).mp (Int.ofNat_le.mp h5), (lower_iff hc).mp (Int.ofNat_le.mp h6)⟩, rfl⟩
  · rintro ⟨n, cs, V, outer, K, k, hc, ho, ⟨hu, hl⟩, rfl⟩
    refine ⟨⟨_, _, rfl, cnf_ok.mpr ⟨_, _, rfl⟩, _, _, rfl, ⟨_, rfl⟩, _, _, rfl, (ints_ok _).mpr ⟨_, rfl⟩, _, _, rfl, ⟨_, rfl⟩,
      _, _, rfl, ⟨_, rfl⟩, rfl⟩, _, _, hC, rfl, call_run rfl ?_⟩
    have hu := Int.ofNat_le.mpr ((upper_iff hc ho).mpr hu)
    have hl := Int.ofNat_le.mpr ((lower_iff hc).mpr hl)
    refine (eval_op2 (x := .bool true) (y := .bool true) (eval_op2 (x := .bool true) (y := .bool true)
      (eval_op2 (x := .bool true) (y := .bool true) (eval_op2 (x := .bool true) (y := .bool true)
      (eval_op2 (x := .bool true) (y := .bool true) ?_ ?_) ?_) ?_) ?_) ?_).trans rfl
    · rw [eval_call c2 (vs := [cnfValue n cs]) rfl, wellFormed_run, wellFormedB_iff.mpr ⟨n, rfl, hc⟩]
    · rw [eval_call c1 (vs := [.int n, ints outer]) rfl, inScope_run, scopeB_iff.mpr ho]
    · exact le_eval rfl rfl (Int.natCast_nonneg _)
    · exact le_eval rfl rfl (Int.natCast_nonneg _)
    · exact le_eval rfl ((eval_call c15 (vs := [cnfValue n cs, .int V, ints outer]) rfl).trans (extendableCount_run hc ho)) hu
    · exact le_eval ((eval_call c16 (vs := [cnfValue n cs, .int V, .int K]) rfl).trans (settledCount_run hc)) rfl hl

/-! `Counted` -/

theorem counted_iff (hC : C[18]? = some components.Counted.invariant.call) {v : Value} : components.Counted.Ok C v ↔ IsCounted v := by
  have c2 : components.Counted.invariant.calls[2]? = some cnf.wellFormed.call := rfl
  have c6 : components.Counted.invariant.calls[6]? = some cnf.count.call := rfl
  constructor
  · rintro ⟨⟨x, _, rfl, hF, y, _, e, ⟨k, rfl⟩, e'⟩, _, _, hr, e'', h⟩
    cases e; cases e'; cases e''
    cases hC.symm.trans hr
    obtain ⟨_, h1, h⟩ := call_some h
    cases h1
    obtain ⟨n, cs, rfl⟩ := cnf_ok.mp hF
    obtain ⟨h1, h2⟩ := and_true h
    rw [eval_call c2 (vs := [cnfValue n cs]) rfl, wellFormed_run] at h1
    obtain ⟨n, rfl, hc⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj h1))
    obtain ⟨z, h1, h2⟩ := eq_true h2
    cases h1
    rw [eval_call c6 (vs := [cnfValue n cs]) rfl, count_run hc] at h2
    cases h2
    exact ⟨n, cs, hc, rfl⟩
  · rintro ⟨n, cs, hc, rfl⟩
    refine ⟨⟨_, _, rfl, cnf_ok.mpr ⟨_, _, rfl⟩, _, _, rfl, ⟨_, rfl⟩, rfl⟩, _, _, hC, rfl, call_run rfl ?_⟩
    refine (eval_op2 ((eval_call c2 (vs := [cnfValue n cs]) rfl).trans (wellFormed_run _ _))
      (eval_op2 rfl ((eval_call c6 (vs := [cnfValue n cs]) rfl).trans (count_run hc)))).trans ?_
    rw [wellFormedB_iff.mpr ⟨n, rfl, hc⟩, decide_eq_true rfl]
    rfl

end Cert.Components
