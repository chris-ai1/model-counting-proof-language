import Weights.Proof.Search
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

include hP hN in
theorem wwhole_ok : Keeps C weights.wwhole weights.wwhole.call := by
  intro args v ha h
  refine (weighted_iff hN).mpr ?_
  obtain ⟨x, z, rfl, hx, hz⟩ := promised2 ha
  obtain ⟨n, cs, S, V, wl, o, K, x, W, hc, hw, ho, hd, hW, e, rfl⟩ := (wcomponent_iff hP).mp hx
  obtain ⟨n2, cs2, vs, wl2, rfl⟩ := wproblem_ok.mp hz
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e0, h0, h⟩ := seq_some h
  obtain ⟨e2, h2, h3⟩ := seq_some h
  cases h1
  obtain ⟨hq, rfl⟩ := require_some h0
  obtain ⟨hq, q3⟩ := and_true hq
  obtain ⟨q1, q2⟩ := and_true hq
  obtain ⟨rfl, rfl⟩ := same_cnf (n := n2) (cs := cs2) q1 rfl rfl
  have ew := same_ws (a := wl2) (b := wl) q3 rfl rfl
  subst ew
  obtain ⟨z, h1, h4⟩ := eq_true q2
  cases h4
  obtain ⟨hv, e'⟩ := setOf_some ((eval_call (run := components.setOf.call) rfl (vs := [.int n, ints vs]) rfl).symm.trans h1)
  cases Int.ofNat.inj (Value.int.inj e')
  obtain ⟨hq, rfl⟩ := require_some h2
  obtain ⟨h4, h5⟩ := and_true hq
  obtain ⟨z, h6, h7⟩ := eq_true h4
  cases h7
  have h6 := (eval_op1 (x := ints o) rfl).symm.trans h6
  rw [len_ints] at h6
  have h6 : o.length = 0 := Int.ofNat.inj (Value.int.inj (Option.some.inj h6))
  cases List.eq_nil_of_length_eq_zero h6
  have hV : (V : Int) = (2 ^ (n + 1) : Nat) + -2 := by
    obtain ⟨z, h1, h2⟩ := eq_true h5
    cases h1
    have hb : Op1.eval .bit (.int ((n + 1 : Nat) : Int)) = some (.int (2 ^ (n + 1) : Nat)) := op_bit _
    rw [eval_op2 (x := .int (2 ^ (n + 1) : Nat)) (y := .int (-2)) ((eval_op1 rfl).trans hb) rfl] at h2
    exact (Value.int.inj (Option.some.inj h2)).symm
  have hV (v) (h1 : 1 ≤ v) (h2 : v ≤ n) : V.testBit v = true := by
    have : V = 2 * (2 ^ n - 1) := by
      have := Nat.pow_succ (n := 2) (m := n)
      have := Nat.two_pow_pos n
      omega
    obtain ⟨v, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
    rw [this, Nat.testBit_succ, Nat.mul_div_cancel_left _ (by omega), Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  let P : Value := wcomponentValue n cs (setN vs) wl2 V [] K x
  let Q : Value := wproblemValue n cs vs wl2
  have hK : (∃ w, env = [P, Q, cnfValue n cs, w]) ∧
      ∀ i c, cs[i]? = some c → K.testBit i = true ∨ ∀ σ, clause σ c = true := by
    rcases ite_some h3 with ⟨-, h3⟩ | ⟨h1, h3⟩
    · have := loop_inv (n := cs.length) (fun i e => (∃ w, e = [P, Q, cnfValue n cs, w]) ∧
          ∀ j, j < i → ∀ c, cs[j]? = some c → K.testBit j = true ∨ ∀ σ, clause σ c = true)
        h3 (by ev [weights.wwhole, List.replicate]) ⟨⟨_, rfl⟩, fun j h => absurd h (Nat.not_lt_zero j)⟩ (by
          rintro i e e' hi ⟨⟨w, rfl⟩, ih⟩ h
          have hand : Expr.eval weights.wwhole.calls [P, Q, cnfValue n cs, .int i]
              (.op2 .and (.op2 .get (.var 0) (.const (.int 5))) (.op1 .bit (.var 3))) = some (.int (K &&& 2 ^ i : Nat)) :=
            (eval_op2 rfl ((eval_op1 rfl).trans (op_bit i))).trans (op_meet _ _)
          rcases ite_some h with ⟨-, h⟩ | ⟨h1, h⟩
          · obtain ⟨hq, rfl⟩ := require_some h
            rw [eval_call (run := components.tautology.call) rfl (vs := [ints cs[i]]) (by ev [get_cls hi])] at hq
            refine ⟨⟨_, rfl⟩, fun j hj c hcj => ?_⟩
            by_cases e : j = i
            · subst e
              rw [List.getElem?_eq_getElem hi] at hcj
              cases hcj
              exact .inr (tautology_some (hc _ (List.getElem_mem hi)) hq)
            · exact ih j (by omega) c hcj
          · cases h
            have h1 := (eval_op2 hand rfl).symm.trans h1
            rw [op_eq] at h1
            refine ⟨⟨_, rfl⟩, fun j hj c hcj => ?_⟩
            by_cases e : j = i
            · subst e
              left
              cases ht : K.testBit j
              · rw [(and_bit K j).mpr ht] at h1; cases h1
              · rfl
            · exact ih j (by omega) c hcj)
      refine ⟨this.1, fun i c hi => this.2 i ?_ c hi⟩
      exact (List.getElem?_eq_some_iff.mp hi).1
    · cases h3
      refine ⟨⟨_, rfl⟩, fun i c hi => .inl ?_⟩
      have hb : Op1.eval .bit (.int cs.length) = some (.int (2 ^ cs.length : Nat)) := op_bit _
      obtain ⟨y, h1, h2⟩ := op1_some h1
      have h1 := (eval_op2 (x := .int K) (y := .int ((2 ^ cs.length : Nat) + -1)) rfl
        ((eval_op2 (x := .int (2 ^ cs.length : Nat)) (y := .int (-1))
          ((eval_op1 (x := .int cs.length) (by ev [weights.wwhole, List.replicate])).trans hb) rfl).trans rfl)).symm.trans h1
      rw [op_eq] at h1
      cases h1
      have h2 : (!decide (Value.int K = .int ((2 ^ cs.length : Nat) + -1))) = false := Value.bool.inj (Option.some.inj h2)
      have h2 : (K : Int) = (2 ^ cs.length : Nat) + -1 := by simpa using h2
      have : K = 2 ^ cs.length - 1 := by
        have := Nat.two_pow_pos cs.length
        omega
      rw [this, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨⟨w, rfl⟩, hK⟩ := hK
  refine ⟨n, cs, vs, wl2, x, hc, hv, hw, hd, ?_, (Option.some.inj hr).symm⟩
  rw [e, (countF_num hw cs (setN vs)).2]
  have root := hW.root hV hK
  rw [total_set (wfun wl2) W (P' := setN vs) fun v h1 h2 => by rw [Nat.testBit_and, hV v h1 h2, Bool.true_and]]
  refine total_congr _ fun σ => Bool.eq_iff_iff.mpr ?_
  rw [root σ, ext_iff]
  constructor
  · rintro ⟨τ, ha, hτ⟩
    obtain ⟨s, hs, es⟩ := table_all n τ
    exact ⟨s, hs, ⟨by rw [cnf_agree hc es]; exact hτ, rfl⟩, cut_agree fun v hv => (es v hv.1 hv.2.1).trans (ha v hv).symm⟩
  · rintro ⟨r, hr, ⟨h1, -⟩, h2⟩
    exact ⟨ofRow r, agree_of_cut h2.symm, h1⟩

include hF hI hP in
theorem wimply_ok : Keeps C weights.wimply weights.wimply.call := by
  intro args v ha h
  refine (wcomponent_iff hP).mpr ?_
  obtain ⟨a0, a1, a2, a3, a4, rfl, hx, hy, hz, ho, hb⟩ := promised5 ha
  obtain ⟨n, cs, ds, hc, hd, hf, rfl⟩ := (implied_iff hF).mp hx
  obtain ⟨n1, cs1, occ, hocc, rfl⟩ := index_iff hI hy
  obtain ⟨n2, cs2, S, V, wl, o', K, x, W, -, hw, ho', hdx, hW, ex, rfl⟩ := (wcomponent_iff hP).mp hz
  obtain ⟨outer, rfl⟩ := (ints_ok _).mp ho
  obtain ⟨lits, chosen, free, hints, rfl⟩ := branch_some hb
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨e3, h3, h4⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  obtain ⟨hq, hs⟩ := and_true hq
  obtain ⟨hq1, hq2⟩ := and_true hq
  obtain ⟨rfl, rfl⟩ := same_cnf hq1 rfl rfl
  obtain ⟨e, rfl⟩ := same_cnf (n := n2) (cs := cs2) hq2 rfl rfl
  cases Int.ofNat.inj e
  rw [eval_call (run := cnf.inScope.call) rfl (vs := [.int n, ints outer]) rfl, inScope_run] at hs
  have hs := scopeB_iff.mp (Value.bool.inj (Option.some.inj hs))
  obtain ⟨occ, rfl, hoc⟩ := occurrences_some hc hocc
  obtain ⟨cv, hcv, rfl⟩ := set_some h2
  obtain rfl : cv = componentValue n cs1 S S V o' K 0 := Option.some.inj (hcv.symm.trans rfl)
  obtain ⟨hr1, rfl⟩ := require_some h3
  obtain ⟨wv, hwv, rfl⟩ := set_some h4
  obtain ⟨a, h5, h6⟩ := check_some rfl rfl hr1 rfl rfl rfl rfl rfl rfl rfl
  have h7 := (eval_call (run := components.extendBy.call) rfl rfl).symm.trans hwv
  obtain ⟨V', K', j, rfl, hz', hfr, W', hW', ht⟩ := warm (start := []) hd hf hoc ho' h5 h6 h7 (wfun wl) hW
  obtain ⟨f1, f2⟩ := factorF_num hw S lits free
  refine ⟨n, _, S, V', wl, outer, K', fmul x (factorF wl S lits free), W', hc, hw, hs, fmul_den hdx f1,
    (hW'.weaken fun σ hσ => ⟨hσ, by simp⟩).sub (fun _ h => by cases h), ?_, ?_⟩
  · rw [fmul_num (by omega) (by omega), ex, f2, ht]
  · refine Option.some.inj (hr.symm.trans ?_)
    simp [weights.wimply, Expr.eval, wfields, extendedValue, op_get, get0, get1, get2, op_push,
      show weights.wimply.calls[43]? = some weights.numMul.call from rfl,
      show weights.wimply.calls[62]? = some weights.factor.call from rfl, factor_run hw S chosen hints hz' hfr, numMul_run]
    rfl

end Cert.Weights
