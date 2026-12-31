import Weights.Proof.Ok
/-
The proof of `weights.lib`: every function keeps the invariants.
-/
namespace Cert.Weights
open Cert Cert.Count Cert.Cnf Cert.Components

set_option linter.unusedSimpArgs false

variable {C : Calls}

theorem pair_inj {a b : List Frac} (h : pairValue a = pairValue b) : a = b :=
  map_inj (fun h => value_inj h) (by simpa [pairValue] using h)
theorem ws_inj {a b : List (List Frac)} (h : wsValue a = wsValue b) : a = b :=
  map_inj (fun h => pair_inj h) (by simpa [wsValue] using h)

theorem same_ws {C : Calls} {x y : Expr} {env : Env} {a b : List (List Frac)} (h : (Expr.op2 .eq x y).eval C env = some (.bool true))
    (hx : x.eval C env = some (wsValue a)) (hy : y.eval C env = some (wsValue b)) : a = b := by
  obtain ⟨z, h1, h2⟩ := eq_true h
  exact ws_inj (Option.some.inj ((hx.symm.trans h1).trans (h2.symm.trans hy)))

theorem equal_some {C : Calls} {i : Nat} {A B : Expr} {env : Env} {a b : Frac} (hi : C[i]? = some weights.numEqual.call)
    (h : (Expr.call i (.op2 .push (.op2 .push (.const (.list #[])) A) B)).eval C env = some (.bool true))
    (hA : A.eval C env = some a.value) (hB : B.eval C env = some b.value) (ha : 0 < a.den) (hb : 0 < b.den) : a.num = b.num := by
  simp [Expr.eval, hi, hA, hB, op_push, numEqual_run] at h
  exact (feq_iff (by omega) (by omega)).mp h

theorem total_false (n P : Nat) (w : Nat → Bool → Num) : total n P w (fun _ => false) = 0 := by
  unfold total
  simp only [Bool.false_eq_true, ite_false]
  exact sumOn_zero P n _

theorem wfields (n : Int) (cs : List (List Int)) (S : Int) (wl : List (List Frac)) (V : Int) (outer : List Int) (K : Int) (x : Frac) :
    let P := wcomponentValue n cs S wl V outer K x
    Op2.eval .get P (.int 0) = some (cnfValue n cs) ∧ Op2.eval .get P (.int 1) = some (.int S) ∧ Op2.eval .get P (.int 2) = some (wsValue wl) ∧
      Op2.eval .get P (.int 3) = some (.int V) ∧ Op2.eval .get P (.int 4) = some (ints outer) ∧ Op2.eval .get P (.int 5) = some (.int K) ∧
      Op2.eval .get P (.int 6) = some x.value := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! The functions. `hF`, `hI`, `hP`, `hN`: the numbers of the invariants in `C`. -/

variable (hF : C[8]? = some components.Implied.invariant.call) (hI : C[28]? = some components.Index.invariant.call)
  (hP : C[55]? = some weights.WComponent.invariant.call) (hN : C[51]? = some weights.Weighted.invariant.call)

include hF hP in
theorem wempty_ok : Keeps C weights.wempty weights.wempty.call := by
  intro args v ha h
  refine (wcomponent_iff hP).mpr ?_
  obtain ⟨x, y, z, rfl, hx, hy, hz⟩ := promised3 ha
  obtain ⟨n, cs, ds, hc, hd, hf, rfl⟩ := (implied_iff hF).mp hx
  obtain ⟨S, rfl⟩ := hy
  obtain ⟨wl, rfl⟩ := (ws_ok _).mp hz
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨hq, rfl⟩ := require_some h
  obtain ⟨h1, h2⟩ := and_true hq
  obtain ⟨S, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h1)
  rw [eval_call (run := weights.okWeights.call) rfl (vs := [.int n, wsValue wl]) rfl, okWeights_run] at h2
  have hw := okB_iff.mp (Value.bool.inj (Option.some.inj h2))
  cases hr
  exact ⟨n, cs, S, 0, wl, [], 0, fone, fun _ => true, hc, hw, by simp [Scope], by decide, ways_none cs n S _,
    by rw [fone_num, total_none], rfl⟩

include hP in
theorem wproduct_ok : Keeps C weights.wproduct weights.wproduct.call := by
  intro args v ha h
  refine (wcomponent_iff hP).mpr ?_
  obtain ⟨x, y, rfl, hx, hy⟩ := promised2 ha
  obtain ⟨n, cs, S, V, wl, o, K, x, W, hc, hw, ho, hd, hW, e, rfl⟩ := (wcomponent_iff hP).mp hx
  obtain ⟨n', cs', S', V', wl', o', K', x', W', -, -, ho', hd', hW', e', rfl⟩ := (wcomponent_iff hP).mp hy
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨hq, rfl⟩ := require_some h
  obtain ⟨hq, h2⟩ := and_true hq
  obtain ⟨hq, h7⟩ := and_true hq
  obtain ⟨h1, h8⟩ := and_true hq
  cases Int.ofNat.inj (same_int (a := S) (b := S') h8 rfl rfl)
  cases same_ws (a := wl) (b := wl') h7 rfl rfl
  obtain ⟨e1, rfl⟩ := same_cnf (n := n) (cs := cs) (m := n') (ds := cs') h1 rfl rfl
  cases Int.ofNat.inj e1
  obtain ⟨z, h5, h6⟩ := eq_true h2
  cases h6
  rw [eval_op2 (x := .int V) (y := .int V') rfl rfl, op_meet] at h5
  have hdis : V &&& V' = 0 := Int.ofNat.inj (Value.int.inj (Option.some.inj h5))
  obtain ⟨b1, b2⟩ := hW.both hW' hdis (wfun wl)
  refine ⟨n, cs', S, V ||| V', wl, o ++ o', K ||| K', fmul x x', fun σ => W σ && W' σ, hc, hw, scope_append ho ho', fmul_den hd hd',
    b1.weaken ?_, by rw [fmul_num (by omega) (by omega), e, e', b2], ?_⟩
  · intro σ ⟨h1, h2⟩
    have h2 : (o ++ o').any (lit σ) = false := h2
    rw [List.any_append, Bool.or_eq_false_iff] at h2
    exact ⟨⟨h1, h2.1⟩, h1, h2.2⟩
  · refine Option.some.inj (hr.symm.trans ?_)
    have cat : Op2.eval .cat (ints o) (ints o') = some (ints (o ++ o')) := by simp [ints, op_cat]
    simp [weights.wproduct, Expr.eval, wfields, op_push, op_join, cat, show weights.wproduct.calls[43]? = some weights.numMul.call from rfl,
      numMul_run]
    rfl

include hP in
theorem wsame_ok : Keeps C weights.wsame weights.wsame.call := by
  intro args v ha h
  refine (wcomponent_iff hP).mpr ?_
  obtain ⟨x, y, rfl, hx, hy⟩ := promised2 ha
  obtain ⟨n, cs, S, V, wl, o, K, x, W, hc, hw, ho, hd, hW, e, rfl⟩ := (wcomponent_iff hP).mp hx
  obtain ⟨y, rfl⟩ := (num_ok _).mp hy
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨hq, rfl⟩ := require_some h
  obtain ⟨h1, h2⟩ := and_true hq
  have hd' := den_some h1 rfl
  have := equal_some (a := x) (b := y) rfl h2 rfl rfl hd hd'
  cases hr
  exact ⟨n, cs, S, V, wl, o, K, y, W, hc, hw, ho, hd', hW, by rw [← this, e], rfl⟩

include hN in
theorem renumber_ok : Keeps C weights.renumber weights.renumber.call := by
  intro args v ha h
  refine (weighted_iff hN).mpr ?_
  obtain ⟨x, y, rfl, hx, hy⟩ := promised2 ha
  obtain ⟨n, cs, vs, wl, x, hc, hv, hw, hd, e, rfl⟩ := (weighted_iff hN).mp hx
  obtain ⟨y, rfl⟩ := (num_ok _).mp hy
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨hq, rfl⟩ := require_some h
  obtain ⟨h1, h2⟩ := and_true hq
  have hd' := den_some h1 rfl
  have := equal_some (a := x) (b := y) rfl h2 rfl rfl hd hd'
  cases hr
  exact ⟨n, cs, vs, wl, y, hc, hv, hw, hd', by rw [← this, e], rfl⟩

include hF hN in
theorem wunsat_ok : Keeps C weights.wunsat weights.wunsat.call := by
  intro args v ha h
  refine (weighted_iff hN).mpr ?_
  obtain ⟨x, i, q, rfl, hx, -, hq⟩ := promised3 ha
  obtain ⟨n, cs, ds, hc, hd, hf, rfl⟩ := (implied_iff hF).mp hx
  obtain ⟨n1, cs1, vs, wl, rfl⟩ := wproblem_ok.mp hq
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨hq, rfl⟩ := require_some h
  obtain ⟨hq, h3⟩ := and_true hq
  obtain ⟨hq, h6⟩ := and_true hq
  obtain ⟨h4, h5⟩ := and_true hq
  obtain ⟨e, rfl⟩ := same_cnf (n := n) (cs := cs) (m := n1) (ds := cs1) h4 rfl rfl
  cases e
  have hv : Components.Vars n vs := by
    obtain ⟨y, h6, -⟩ := op1_some h5
    obtain ⟨a, b, ha, -, -⟩ := op2_some h6
    exact (setOf_some ((eval_call (run := components.setOf.call) rfl (vs := [.int n, ints vs]) rfl).symm.trans ha)).1
  rw [eval_call (run := weights.okWeights.call) rfl (vs := [.int n, wsValue wl]) rfl, okWeights_run] at h6
  have hw := okB_iff.mp (Value.bool.inj (Option.some.inj h6))
  obtain ⟨z, h1, h2⟩ := eq_true h3
  cases h2
  obtain ⟨y, hy, hl⟩ := op1_some h1
  obtain ⟨d, hm, rfl⟩ := get_cls_some (i := i) hy
  rw [len_ints] at hl
  have hl : d.length = 0 := Int.ofNat.inj (Value.int.inj (Option.some.inj hl))
  cases List.eq_nil_of_length_eq_zero hl
  have no (σ) : cnf σ cs1 = false := by
    apply Bool.eq_false_iff.mpr
    intro e
    have := List.all_eq_true.mp (hf σ e) [] hm
    cases this
  refine ⟨n, cs1, vs, wl, fzero, hc, hv, hw, by decide, ?_, (Option.some.inj hr).symm⟩
  rw [(countF_num hw cs1 (setN vs)).2, fzero_num, total_congr (W' := fun _ => false) _ fun σ => by simp [extB, no], total_false]

end Cert.Weights
