import Components.Proof.Meaning
/-
What the types of `components.lib` promise about data, in terms of `Math.lean`.
-/
namespace Cert.Components
open Cert Cert.Count Cert.Cnf

set_option linter.unusedSimpArgs false

def componentValue (n : Int) (cs : List (List Int)) (S O V : Int) (outer : List Int) (K k : Int) : Value :=
  .list #[cnfValue n cs, .int S, .int O, .int V, ints outer, .int K, .int k]

def branchValue (lits chosen free hints : List Int) : Value := .list #[ints lits, ints chosen, ints free, ints hints]

def IsImplied (v : Value) : Prop :=
  ∃ (n : Nat) (cs ds : List (List Int)), InScope n cs ∧ InScope n ds ∧ (∀ σ, cnf σ cs = true → cnf σ ds = true) ∧
    v = .list #[cnfValue n cs, cls ds]

def IsComponent (v : Value) : Prop :=
  ∃ (n : Nat) (cs : List (List Int)) (S O V : Nat) (outer : List Int) (K k : Nat), InScope n cs ∧ Scope n outer ∧ S &&& O = S ∧
    ComponentOk cs n S O V outer K k ∧ v = componentValue n cs S O V outer K k

def IsDetermined (v : Value) : Prop :=
  ∃ (n : Nat) (cs : List (List Int)) (S O : Nat), InScope n cs ∧ S &&& O = S ∧ Determines cs n S O ∧
    v = .list #[cnfValue n cs, .int S, .int O]

def IsIndex (v : Value) : Prop :=
  ∃ (n : Int) (cs : List (List Int)) (occ ps pl : Value), components.occurrences.call [cnfValue n cs] = some occ ∧
    components.pieces.call [cnfValue n cs] = some ps ∧ components.places.call [.int (n + cs.length)] = some pl ∧
    v = .list #[cnfValue n cs, occ, ps, pl]

def IsCounted (v : Value) : Prop :=
  ∃ (n : Nat) (cs : List (List Int)) (vs : List Int), InScope n cs ∧ Vars n vs ∧
    v = .list #[problemValue n cs vs, .int (projected n cs (setN vs))]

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

theorem problem_ok {v : Value} : components.Problem.Ok C v ↔ ∃ n cs vs, v = problemValue n cs vs := by
  constructor
  · rintro ⟨x, _, rfl, hx, y, _, e, hy, e'⟩
    cases e; cases e'
    obtain ⟨n, cs, rfl⟩ := cnf_ok.mp hx
    obtain ⟨vs, rfl⟩ := (ints_ok _).mp hy
    exact ⟨n, cs, vs, rfl⟩
  · rintro ⟨n, cs, vs, rfl⟩
    exact ⟨_, _, rfl, cnf_ok.mpr ⟨_, _, rfl⟩, _, _, rfl, (ints_ok _).mpr ⟨_, rfl⟩, rfl⟩

theorem branch_some {v : Value} : components.Branch.Ok C v → ∃ lits chosen free hints, v = branchValue lits chosen free hints := by
  rintro ⟨x, _, rfl, hx, y, _, e, hy, z, _, e', hz, w, _, e'', hw, e₃⟩
  cases e; cases e'; cases e''; cases e₃
  obtain ⟨a, rfl⟩ := (ints_ok _).mp hx
  obtain ⟨b, rfl⟩ := (ints_ok _).mp hy
  obtain ⟨c, rfl⟩ := (ints_ok _).mp hz
  obtain ⟨d, rfl⟩ := (ints_ok _).mp hw
  exact ⟨a, b, c, d, rfl⟩

theorem split_some {v : Value} : components.Split.Ok C v → ∃ outer on l c f h l' c' f' h',
    v = .list #[ints outer, .int on, branchValue l c f h, branchValue l' c' f' h'] := by
  rintro ⟨x, _, rfl, hx, y, _, e, ⟨on, rfl⟩, z, _, e', hz, w, _, e'', hw, e₃⟩
  cases e; cases e'; cases e''; cases e₃
  obtain ⟨a, rfl⟩ := (ints_ok _).mp hx
  obtain ⟨l, c, f, h, rfl⟩ := branch_some hz
  obtain ⟨l', c', f', h', rfl⟩ := branch_some hw
  exact ⟨a, on, l, c, f, h, l', c', f', h', rfl⟩

/-! `Implied` -/

theorem implied_iff (hC : C[components.Implied.invariant.pos]? = some components.Implied.invariant.call) {v : Value} : components.Implied.Ok C v ↔ IsImplied v := by
  have cWellFormed : components.Implied.invariant.calls[cnf.wellFormed.pos]? = some cnf.wellFormed.call := rfl
  have cEntails : components.Implied.invariant.calls[cnf.entails.pos]? = some cnf.entails.call := rfl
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
    rw [eval_call cWellFormed (vs := [cnfValue n cs]) rfl, wellFormed_run] at h1
    rw [eval_call cWellFormed (vs := [cnfValue n ds]) rfl, wellFormed_run] at h2
    obtain ⟨m, rfl, hc⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj h1))
    obtain ⟨m', e, hd⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj h2))
    cases Int.ofNat.inj e
    rw [eval_call cEntails (vs := [cnfValue m cs, cls ds]) rfl, entails_run hc hd] at h3
    exact ⟨m, cs, ds, hc, hd, (entails_all hc hd).mp (Value.bool.inj (Option.some.inj h3)), rfl⟩
  · rintro ⟨n, cs, ds, hc, hd, hf, rfl⟩
    refine ⟨⟨_, _, rfl, cnf_ok.mpr ⟨_, _, rfl⟩, _, _, rfl, (cls_ok _).mpr ⟨_, rfl⟩, rfl⟩, _, _, hC, rfl, call_run rfl ?_⟩
    refine (eval_op2 (eval_op2 ((eval_call cWellFormed (vs := [cnfValue n cs]) rfl).trans (wellFormed_run _ _))
      ((eval_call cWellFormed (vs := [cnfValue n ds]) rfl).trans (wellFormed_run _ _)))
      ((eval_call cEntails (vs := [cnfValue n cs, cls ds]) rfl).trans (entails_run hc hd))).trans ?_
    rw [wellFormedB_iff.mpr ⟨n, rfl, hc⟩, wellFormedB_iff.mpr ⟨n, rfl, hd⟩, (entails_all hc hd).mpr hf]
    rfl

/-! `Index` -/

theorem index_iff (hC : C[components.Index.invariant.pos]? = some components.Index.invariant.call) {v : Value} : components.Index.Ok C v → IsIndex v := by
  rintro ⟨⟨x, _, rfl, hF, y, _, e1, -, z, _, e2, -, w, _, e3, -, e4⟩, _, _, hr, e5, h⟩
  cases e1; cases e2; cases e3; cases e4; cases e5
  cases hC.symm.trans hr
  obtain ⟨_, h1, h⟩ := call_some h
  cases h1
  obtain ⟨n, cs, rfl⟩ := cnf_ok.mp hF
  obtain ⟨h, h3⟩ := and_true h
  obtain ⟨h1, h2⟩ := and_true h
  obtain ⟨a, ha, h1⟩ := eq_true h1
  cases ha
  obtain ⟨b, hb, h2⟩ := eq_true h2
  cases hb
  obtain ⟨c, hc, h3⟩ := eq_true h3
  cases hc
  rw [eval_call (run := components.occurrences.call) rfl (vs := [cnfValue n cs]) rfl] at h1
  rw [eval_call (run := components.pieces.call) rfl (vs := [cnfValue n cs]) rfl] at h2
  rw [eval_call (run := components.places.call) rfl (vs := [.int (n + cs.length)]) (by ev [cnfValue])] at h3
  exact ⟨n, cs, _, _, _, h1, h2, h3, rfl⟩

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

theorem lower_iff {n O V K k : Nat} {cs : List (List Int)} (hc : InScope n cs) :
    k ≤ (table n).countP (wayB cs n V (V &&& O) K) ↔ Lower cs n O V K [] k := by
  have way {b : List Bool} : wayB cs n V (V &&& O) K b = true ↔ ∃ r ∈ table n, Settled cs n V K (ofRow r) ∧ cut n (V &&& O) (ofRow r) = b := by
    simp [wayB, settledB_iff hc]
  exact ⟨lower_of fun b _ h => way.mp h, of_lower fun r hr h => way.mpr ⟨r, hr, h, rfl⟩⟩

theorem subset_some {a b : Expr} {env} {S O : Nat} (h : (Expr.op2 .eq (.op2 .and a b) a).eval C env = some (.bool true))
    (ha : a.eval C env = some (.int S)) (hb : b.eval C env = some (.int O)) : S &&& O = S := by
  obtain ⟨z, h1, h2⟩ := eq_true h
  rw [eval_op2 ha hb, op_meet] at h1
  rw [ha, ← h1] at h2
  exact (Int.ofNat.inj (Value.int.inj (Option.some.inj h2))).symm

theorem subset_eval {a b : Expr} {env} {S O : Nat} (h : S &&& O = S)
    (ha : a.eval C env = some (.int S)) (hb : b.eval C env = some (.int O)) :
    (Expr.op2 .eq (.op2 .and a b) a).eval C env = some (.bool true) := by
  rw [eval_op2 ((eval_op2 ha hb).trans (op_meet S O)) ha, h, op_eq, decide_eq_true rfl]

/-- Arguments that are lists of expressions, with a part of a set in them. -/
theorem part_args {F A B T : Expr} {env} {f t : Value} {V S : Nat} (hA : A.eval C env = some (.int V)) (hB : B.eval C env = some (.int S))
    (hF : F.eval C env = some f := by rfl) (hT : T.eval C env = some t := by rfl) :
    (Expr.op2 .push (.op2 .push (.op2 .push (.const (.list #[])) F) (.op2 .and A B)) T).eval C env = some (.list ⟨[f, .int (V &&& S : Nat), t]⟩) := by
  rw [eval_op2 ((eval_op2 ((eval_op2 (eval_const _ _) hF).trans (op_push _ _)) ((eval_op2 hA hB).trans (op_meet V S))).trans (op_push _ _)) hT, op_push]
  rfl

theorem part_args' {F G A B T : Expr} {env} {f g t : Value} {V S : Nat} (hA : A.eval C env = some (.int V)) (hB : B.eval C env = some (.int S))
    (hF : F.eval C env = some f := by rfl) (hG : G.eval C env = some g := by rfl) (hT : T.eval C env = some t := by rfl) :
    (Expr.op2 .push (.op2 .push (.op2 .push (.op2 .push (.const (.list #[])) F) G) (.op2 .and A B)) T).eval C env =
      some (.list ⟨[f, g, .int (V &&& S : Nat), t]⟩) := by
  rw [eval_op2 ((eval_op2 ((eval_op2 ((eval_op2 (eval_const _ _) hF).trans (op_push _ _)) hG).trans (op_push _ _))
    ((eval_op2 hA hB).trans (op_meet V S))).trans (op_push _ _)) hT, op_push]
  rfl

theorem and_eval {a b : Expr} {env} (ha : a.eval C env = some (.bool true)) (hb : b.eval C env = some (.bool true)) :
    (Expr.op2 .and a b).eval C env = some (.bool true) := (eval_op2 ha hb).trans rfl

theorem component_iff (hC : C[components.Component.invariant.pos]? = some components.Component.invariant.call) {v : Value} : components.Component.Ok C v ↔ IsComponent v := by
  have cInScope : components.Component.invariant.calls[cnf.inScope.pos]? = some cnf.inScope.call := rfl
  have cWellFormed : components.Component.invariant.calls[cnf.wellFormed.pos]? = some cnf.wellFormed.call := rfl
  have cExtendableCount : components.Component.invariant.calls[components.extendableCount.pos]? = some components.extendableCount.call := rfl
  have cSettledCount : components.Component.invariant.calls[components.settledCount.pos]? = some components.settledCount.call := rfl
  constructor
  · rintro ⟨⟨x1, _, rfl, hF, x2, _, e1, ⟨S, rfl⟩, x3, _, e2, ⟨O, rfl⟩, x4, _, e3, ⟨V, rfl⟩, x5, _, e4, ho, x6, _, e5, ⟨K, rfl⟩,
      x7, _, e6, ⟨k, rfl⟩, e7⟩, _, _, hr, e8, h⟩
    cases e1; cases e2; cases e3; cases e4; cases e5; cases e6; cases e7; cases e8
    cases hC.symm.trans hr
    obtain ⟨_, h1, h⟩ := call_some h
    cases h1
    obtain ⟨n, cs, rfl⟩ := cnf_ok.mp hF
    obtain ⟨outer, rfl⟩ := (ints_ok _).mp ho
    obtain ⟨h, h9⟩ := and_true h
    obtain ⟨h, h8⟩ := and_true h
    obtain ⟨h, h7⟩ := and_true h
    obtain ⟨h, h6⟩ := and_true h
    obtain ⟨h, h5⟩ := and_true h
    obtain ⟨h, h4⟩ := and_true h
    obtain ⟨h, h3⟩ := and_true h
    obtain ⟨h1, h2⟩ := and_true h
    rw [eval_call cWellFormed (vs := [cnfValue n cs]) rfl, wellFormed_run] at h1
    rw [eval_call cInScope (vs := [.int n, ints outer]) rfl, inScope_run] at h2
    obtain ⟨n, rfl, hc⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj h1))
    have ho := scopeB_iff.mp (Value.bool.inj (Option.some.inj h2))
    obtain ⟨S, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h3)
    obtain ⟨O, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h4)
    have hSO := subset_some h5 rfl rfl
    obtain ⟨V, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h6)
    obtain ⟨K, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h7)
    have h8 := not_lt_some h8 rfl ((eval_call cExtendableCount (vs := [cnfValue n cs, .int (V &&& S : Nat), ints outer]) (part_args rfl rfl)).trans (extendableCount_run hc ho))
    have h9 := not_lt_some h9 ((eval_call cSettledCount (vs := [cnfValue n cs, .int V, .int (V &&& O : Nat), .int K]) (part_args' rfl rfl)).trans (settledCount_run hc)) rfl
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (a := k) (by omega)
    exact ⟨n, cs, S, O, V, outer, K, k, hc, ho, hSO, ⟨(upper_iff hc ho).mp (Int.ofNat_le.mp h8), (lower_iff hc).mp (Int.ofNat_le.mp h9)⟩, rfl⟩
  · rintro ⟨n, cs, S, O, V, outer, K, k, hc, ho, hSO, ⟨hu, hl⟩, rfl⟩
    refine ⟨⟨_, _, rfl, cnf_ok.mpr ⟨_, _, rfl⟩, _, _, rfl, ⟨_, rfl⟩, _, _, rfl, ⟨_, rfl⟩, _, _, rfl, ⟨_, rfl⟩, _, _, rfl, (ints_ok _).mpr ⟨_, rfl⟩,
      _, _, rfl, ⟨_, rfl⟩, _, _, rfl, ⟨_, rfl⟩, rfl⟩, _, _, hC, rfl, call_run rfl ?_⟩
    have hu := Int.ofNat_le.mpr ((upper_iff hc ho).mpr hu)
    have hl := Int.ofNat_le.mpr ((lower_iff hc).mpr hl)
    refine and_eval (and_eval (and_eval (and_eval (and_eval (and_eval (and_eval (and_eval ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · rw [eval_call cWellFormed (vs := [cnfValue n cs]) rfl, wellFormed_run, wellFormedB_iff.mpr ⟨n, rfl, hc⟩]
    · rw [eval_call cInScope (vs := [.int n, ints outer]) rfl, inScope_run, scopeB_iff.mpr ho]
    · exact le_eval rfl rfl (Int.natCast_nonneg _)
    · exact le_eval rfl rfl (Int.natCast_nonneg _)
    · exact subset_eval hSO rfl rfl
    · exact le_eval rfl rfl (Int.natCast_nonneg _)
    · exact le_eval rfl rfl (Int.natCast_nonneg _)
    · exact le_eval rfl ((eval_call cExtendableCount (vs := [cnfValue n cs, .int (V &&& S : Nat), ints outer]) (part_args rfl rfl)).trans (extendableCount_run hc ho)) hu
    · exact le_eval ((eval_call cSettledCount (vs := [cnfValue n cs, .int V, .int (V &&& O : Nat), .int K]) (part_args' rfl rfl)).trans (settledCount_run hc)) rfl hl

/-! `Determined` -/

theorem determined_iff (hC : C[components.Determined.invariant.pos]? = some components.Determined.invariant.call) {v : Value} :
    components.Determined.Ok C v ↔ IsDetermined v := by
  have cWellFormed : components.Determined.invariant.calls[cnf.wellFormed.pos]? = some cnf.wellFormed.call := rfl
  have cDetermines : components.Determined.invariant.calls[components.determines.pos]? = some components.determines.call := rfl
  constructor
  · rintro ⟨⟨x, _, rfl, hF, y, _, e, ⟨S, rfl⟩, z, _, e', ⟨O, rfl⟩, e''⟩, _, _, hr, e3, h⟩
    cases e; cases e'; cases e''; cases e3
    cases hC.symm.trans hr
    obtain ⟨_, h1, h⟩ := call_some h
    cases h1
    obtain ⟨n, cs, rfl⟩ := cnf_ok.mp hF
    obtain ⟨h, h5⟩ := and_true h
    obtain ⟨h, h4⟩ := and_true h
    obtain ⟨h, h3⟩ := and_true h
    obtain ⟨h1, h2⟩ := and_true h
    rw [eval_call cWellFormed (vs := [cnfValue n cs]) rfl, wellFormed_run] at h1
    obtain ⟨n, rfl, hc⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj h1))
    obtain ⟨S, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h2)
    obtain ⟨O, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h3)
    rw [eval_call cDetermines (vs := [cnfValue n cs, .int S, .int O]) rfl, determines_run hc] at h5
    exact ⟨n, cs, S, O, hc, subset_some h4 rfl rfl, (determines_iff hc).mp (Value.bool.inj (Option.some.inj h5)), rfl⟩
  · rintro ⟨n, cs, S, O, hc, hSO, hd, rfl⟩
    refine ⟨⟨_, _, rfl, cnf_ok.mpr ⟨_, _, rfl⟩, _, _, rfl, ⟨_, rfl⟩, _, _, rfl, ⟨_, rfl⟩, rfl⟩, _, _, hC, rfl, call_run rfl ?_⟩
    refine and_eval (and_eval (and_eval (and_eval ?_ ?_) ?_) ?_) ?_
    · rw [eval_call cWellFormed (vs := [cnfValue n cs]) rfl, wellFormed_run, wellFormedB_iff.mpr ⟨n, rfl, hc⟩]
    · exact le_eval rfl rfl (Int.natCast_nonneg _)
    · exact le_eval rfl rfl (Int.natCast_nonneg _)
    · exact subset_eval hSO rfl rfl
    · rw [eval_call cDetermines (vs := [cnfValue n cs, .int S, .int O]) rfl, determines_run hc, (determines_iff hc).mpr hd]

/-! `Counted` -/

theorem counted_iff (hC : C[components.Counted.invariant.pos]? = some components.Counted.invariant.call) {v : Value} : components.Counted.Ok C v ↔ IsCounted v := by
  have cWellFormed : components.Counted.invariant.calls[cnf.wellFormed.pos]? = some cnf.wellFormed.call := rfl
  have cProjectedCount : components.Counted.invariant.calls[components.projectedCount.pos]? = some components.projectedCount.call := rfl
  constructor
  · rintro ⟨⟨x, _, rfl, hF, y, _, e, ⟨k, rfl⟩, e'⟩, _, _, hr, e'', h⟩
    cases e; cases e'; cases e''
    cases hC.symm.trans hr
    obtain ⟨_, h1, h⟩ := call_some h
    cases h1
    obtain ⟨n, cs, vs, rfl⟩ := problem_ok.mp hF
    obtain ⟨h1, h2⟩ := and_true h
    rw [eval_call cWellFormed (vs := [cnfValue n cs]) rfl, wellFormed_run] at h1
    obtain ⟨n, rfl, hc⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj h1))
    obtain ⟨z, h1, h2⟩ := eq_true h2
    cases h1
    rw [eval_call cProjectedCount (vs := [problemValue n cs vs]) rfl] at h2
    obtain ⟨hv, e⟩ := projectedCount_some hc h2
    cases e
    exact ⟨n, cs, vs, hc, hv, rfl⟩
  · rintro ⟨n, cs, vs, hc, hv, rfl⟩
    refine ⟨⟨_, _, rfl, problem_ok.mpr ⟨_, _, _, rfl⟩, _, _, rfl, ⟨_, rfl⟩, rfl⟩, _, _, hC, rfl, call_run rfl ?_⟩
    refine and_eval ?_ ?_
    · rw [eval_call cWellFormed (vs := [cnfValue n cs]) rfl, wellFormed_run, wellFormedB_iff.mpr ⟨n, rfl, hc⟩]
    · rw [eval_op2 rfl ((eval_call cProjectedCount (vs := [problemValue n cs vs]) rfl).trans (projectedCount_run hc hv)), op_eq, decide_eq_true rfl]

end Cert.Components
