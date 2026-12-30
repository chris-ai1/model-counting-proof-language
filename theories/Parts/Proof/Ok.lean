import Parts.Proof.Meaning
/-
What the types of `parts.lib` promise about data, in terms of `Math.lean`.
-/
namespace Cert.Parts
open Cert Cert.Count

set_option linter.unusedSimpArgs false

def partValue (n : Int) (cs : List (List Int)) (V : Int) (outer : List Int) (K k : Int) : Value :=
  .list #[cnfValue n cs, .int V, ints outer, .int K, .int k]

def branchValue (lits free hints : List Int) : Value := .list #[ints lits, ints free, ints hints]

def IsFacts (v : Value) : Prop :=
  ∃ (n : Nat) (cs ds : List (List Int)), InScope n cs ∧ InScope n ds ∧ (∀ σ, cnf σ cs = true → cnf σ ds = true) ∧
    v = .list #[cnfValue n cs, cls ds]

def IsPart (v : Value) : Prop :=
  ∃ (n : Nat) (cs : List (List Int)) (V : Nat) (outer : List Int) (K k : Nat), InScope n cs ∧ Scope n outer ∧
    PartOk cs n V outer K k ∧ v = partValue n cs V outer K k

def IsIndex (v : Value) : Prop :=
  ∃ (n : Int) (cs : List (List Int)) (occ : Value), parts.occurrences.call [cnfValue n cs] = some occ ∧ v = .list #[cnfValue n cs, occ]

def IsCounted (v : Value) : Prop :=
  ∃ (n : Nat) (cs : List (List Int)), InScope n cs ∧ v = .list #[cnfValue n cs, .int ((table n).countP fun r => cnf (ofRow r) cs)]

variable {C : Calls}

/-! Types without an invariant -/

theorem int_ok (v : Value) : Ty.int.Ok C v ↔ ∃ i, v = .int i := Iff.rfl
theorem ints_ok (v : Value) : (Ty.list .int).Ok C v ↔ ∃ c, v = ints c := list_ok int_ok v
theorem cls_ok (v : Value) : (Ty.list (.list .int)).Ok C v ↔ ∃ cs, v = cls cs := list_ok ints_ok v

theorem cnf_ok {v : Value} : parts.Formula.Ok C v ↔ ∃ n cs, v = cnfValue n cs := by
  constructor
  · rintro ⟨x, _, rfl, ⟨n, rfl⟩, y, _, e, hy, e'⟩
    cases e; cases e'
    obtain ⟨cs, rfl⟩ := (cls_ok _).mp hy
    exact ⟨n, cs, rfl⟩
  · rintro ⟨n, cs, rfl⟩
    exact ⟨_, _, rfl, ⟨n, rfl⟩, _, _, rfl, (cls_ok _).mpr ⟨cs, rfl⟩, rfl⟩

def rupValue (r : List Int × List Int) : Value := .list #[ints r.1, ints r.2]

theorem rup_ok (v : Value) : parts.Rup.Ok C v ↔ ∃ r, v = rupValue r := by
  constructor
  · rintro ⟨x, _, rfl, hx, y, _, e, hy, e'⟩
    cases e; cases e'
    obtain ⟨c, rfl⟩ := (ints_ok _).mp hx
    obtain ⟨hs, rfl⟩ := (ints_ok _).mp hy
    exact ⟨(c, hs), rfl⟩
  · rintro ⟨⟨c, hs⟩, rfl⟩
    exact ⟨_, _, rfl, (ints_ok _).mpr ⟨_, rfl⟩, _, _, rfl, (ints_ok _).mpr ⟨_, rfl⟩, rfl⟩

theorem branch_some {v : Value} : parts.Branch.Ok C v → ∃ lits free hints, v = branchValue lits free hints := by
  rintro ⟨x, _, rfl, hx, y, _, e, hy, z, _, e', hz, e''⟩
  cases e; cases e'; cases e''
  obtain ⟨a, rfl⟩ := (ints_ok _).mp hx
  obtain ⟨b, rfl⟩ := (ints_ok _).mp hy
  obtain ⟨c, rfl⟩ := (ints_ok _).mp hz
  exact ⟨a, b, c, rfl⟩

theorem split_some {v : Value} : parts.Split.Ok C v → ∃ outer on l f h l' f' h',
    v = .list #[ints outer, .int on, branchValue l f h, branchValue l' f' h'] := by
  rintro ⟨x, _, rfl, hx, y, _, e, ⟨on, rfl⟩, z, _, e', hz, w, _, e'', hw, e'''⟩
  cases e; cases e'; cases e''; cases e'''
  obtain ⟨a, rfl⟩ := (ints_ok _).mp hx
  obtain ⟨l, f, h, rfl⟩ := branch_some hz
  obtain ⟨l', f', h', rfl⟩ := branch_some hw
  exact ⟨a, on, l, f, h, l', f', h', rfl⟩

/-! `Facts` -/

theorem follow_all {n : Nat} {cs ds : List (List Int)} (hc : InScope n cs) (hd : InScope n ds) :
    ((table n).all fun r => !cnf (ofRow r) cs || cnf (ofRow r) ds) = true ↔ ∀ σ, cnf σ cs = true → cnf σ ds = true := by
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h σ hσ
    obtain ⟨r, hr, e⟩ := table_all n σ
    rw [← cnf_agree hc e] at hσ
    rw [← cnf_agree hd e]
    exact (h r hr).resolve_left (by simp [hσ])
  · intro h r _
    cases e : cnf (ofRow r) cs
    · exact .inl rfl
    · exact .inr (h _ e)

theorem facts_iff (hC : C[8]? = some parts.Facts.invariant.call) {v : Value} : parts.Facts.Ok C v ↔ IsFacts v := by
  have c2 : parts.Facts.invariant.calls[2]? = some parts.proper.call := rfl
  have c7 : parts.Facts.invariant.calls[7]? = some parts.follow.call := rfl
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
    rw [eval_call c2 (vs := [cnfValue n cs]) rfl, proper_run] at h1
    rw [eval_call c2 (vs := [cnfValue n ds]) rfl, proper_run] at h2
    obtain ⟨m, rfl, hc⟩ := properB_iff.mp (Value.bool.inj (Option.some.inj h1))
    obtain ⟨m', e, hd⟩ := properB_iff.mp (Value.bool.inj (Option.some.inj h2))
    cases Int.ofNat.inj e
    rw [eval_call c7 (vs := [cnfValue m cs, cls ds]) rfl, follow_run hc hd] at h3
    exact ⟨m, cs, ds, hc, hd, (follow_all hc hd).mp (Value.bool.inj (Option.some.inj h3)), rfl⟩
  · rintro ⟨n, cs, ds, hc, hd, hf, rfl⟩
    refine ⟨⟨_, _, rfl, cnf_ok.mpr ⟨_, _, rfl⟩, _, _, rfl, (cls_ok _).mpr ⟨_, rfl⟩, rfl⟩, _, _, hC, rfl, call_run rfl ?_⟩
    refine (eval_op2 (eval_op2 ((eval_call c2 (vs := [cnfValue n cs]) rfl).trans (proper_run _ _))
      ((eval_call c2 (vs := [cnfValue n ds]) rfl).trans (proper_run _ _)))
      ((eval_call c7 (vs := [cnfValue n cs, cls ds]) rfl).trans (follow_run hc hd))).trans ?_
    rw [properB_iff.mpr ⟨n, rfl, hc⟩, properB_iff.mpr ⟨n, rfl, hd⟩, (follow_all hc hd).mpr hf]
    rfl

/-! `Index` -/

theorem index_iff (hC : C[22]? = some parts.Index.invariant.call) {v : Value} : parts.Index.Ok C v → IsIndex v := by
  rintro ⟨⟨x, _, rfl, hF, y, _, e, hy, e'⟩, _, _, hr, e'', h⟩
  cases e; cases e'; cases e''
  cases hC.symm.trans hr
  obtain ⟨_, h1, h⟩ := call_some h
  cases h1
  obtain ⟨n, cs, rfl⟩ := cnf_ok.mp hF
  obtain ⟨z, h1, h2⟩ := eq_true h
  cases h1
  rw [eval_call (run := parts.occurrences.call) rfl (vs := [cnfValue n cs]) rfl] at h2
  exact ⟨n, cs, _, h2, rfl⟩

/-! `Part` -/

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

theorem part_iff (hC : C[17]? = some parts.Part.invariant.call) {v : Value} : parts.Part.Ok C v ↔ IsPart v := by
  have c1 : parts.Part.invariant.calls[1]? = some parts.inScope.call := rfl
  have c2 : parts.Part.invariant.calls[2]? = some parts.proper.call := rfl
  have c15 : parts.Part.invariant.calls[15]? = some parts.extendable.call := rfl
  have c16 : parts.Part.invariant.calls[16]? = some parts.settling.call := rfl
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
    rw [eval_call c2 (vs := [cnfValue n cs]) rfl, proper_run] at h1
    rw [eval_call c1 (vs := [.int n, ints outer]) rfl, inScope_run] at h2
    obtain ⟨n, rfl, hc⟩ := properB_iff.mp (Value.bool.inj (Option.some.inj h1))
    have ho := scopeB_iff.mp (Value.bool.inj (Option.some.inj h2))
    obtain ⟨V, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h3)
    obtain ⟨K, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h4)
    have h5 := not_lt_some h5 rfl ((eval_call c15 (vs := [cnfValue n cs, .int V, ints outer]) rfl).trans (extendable_run hc ho))
    have h6 := not_lt_some h6 ((eval_call c16 (vs := [cnfValue n cs, .int V, .int K]) rfl).trans (settling_run hc)) rfl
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
    · rw [eval_call c2 (vs := [cnfValue n cs]) rfl, proper_run, properB_iff.mpr ⟨n, rfl, hc⟩]
    · rw [eval_call c1 (vs := [.int n, ints outer]) rfl, inScope_run, scopeB_iff.mpr ho]
    · exact le_eval rfl rfl (Int.natCast_nonneg _)
    · exact le_eval rfl rfl (Int.natCast_nonneg _)
    · exact le_eval rfl ((eval_call c15 (vs := [cnfValue n cs, .int V, ints outer]) rfl).trans (extendable_run hc ho)) hu
    · exact le_eval ((eval_call c16 (vs := [cnfValue n cs, .int V, .int K]) rfl).trans (settling_run hc)) rfl hl

/-! `Counted` -/

theorem counted_iff (hC : C[18]? = some parts.Counted.invariant.call) {v : Value} : parts.Counted.Ok C v ↔ IsCounted v := by
  have c2 : parts.Counted.invariant.calls[2]? = some parts.proper.call := rfl
  have c6 : parts.Counted.invariant.calls[6]? = some parts.count.call := rfl
  constructor
  · rintro ⟨⟨x, _, rfl, hF, y, _, e, ⟨k, rfl⟩, e'⟩, _, _, hr, e'', h⟩
    cases e; cases e'; cases e''
    cases hC.symm.trans hr
    obtain ⟨_, h1, h⟩ := call_some h
    cases h1
    obtain ⟨n, cs, rfl⟩ := cnf_ok.mp hF
    obtain ⟨h1, h2⟩ := and_true h
    rw [eval_call c2 (vs := [cnfValue n cs]) rfl, proper_run] at h1
    obtain ⟨n, rfl, hc⟩ := properB_iff.mp (Value.bool.inj (Option.some.inj h1))
    obtain ⟨z, h1, h2⟩ := eq_true h2
    cases h1
    rw [eval_call c6 (vs := [cnfValue n cs]) rfl, count_run hc] at h2
    cases h2
    exact ⟨n, cs, hc, rfl⟩
  · rintro ⟨n, cs, hc, rfl⟩
    refine ⟨⟨_, _, rfl, cnf_ok.mpr ⟨_, _, rfl⟩, _, _, rfl, ⟨_, rfl⟩, rfl⟩, _, _, hC, rfl, call_run rfl ?_⟩
    refine (eval_op2 ((eval_call c2 (vs := [cnfValue n cs]) rfl).trans (proper_run _ _))
      (eval_op2 rfl ((eval_call c6 (vs := [cnfValue n cs]) rfl).trans (count_run hc)))).trans ?_
    rw [properB_iff.mpr ⟨n, rfl, hc⟩, decide_eq_true rfl]
    rfl

end Cert.Parts
