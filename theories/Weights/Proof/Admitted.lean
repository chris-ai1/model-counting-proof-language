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

variable (hF : C[8]? = some components.Implied.invariant.call) (hI : C[31]? = some components.Index.invariant.call)
  (hP : C[60]? = some weights.WComponent.invariant.call) (hN : C[56]? = some weights.Weighted.invariant.call)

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
    simp [weights.wproduct, Expr.eval, wfields, op_push, op_join, cat, show weights.wproduct.calls[48]? = some weights.numMul.call from rfl,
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
  obtain ⟨n1, cs1, occ, ps, pl, hocc, hps, hpl, rfl⟩ := index_iff hI hy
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
  have hoc := index_good hc hocc hps hpl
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
      show weights.wimply.calls[48]? = some weights.numMul.call from rfl,
      show weights.wimply.calls[67]? = some weights.factor.call from rfl, factor_run hw S chosen hints hz' hfr, numMul_run]
    rfl

include hF hI hP in
theorem wsplit_ok : Keeps C weights.wsplit weights.wsplit.call := by
  intro args v ha h
  refine (wcomponent_iff hP).mpr ?_
  obtain ⟨a0, a1, a2, a3, a4, rfl, hx, hy, hz, hw', hb⟩ := promised5 ha
  obtain ⟨n, cs, ds, hc, hd, hf, rfl⟩ := (implied_iff hF).mp hx
  obtain ⟨n1, cs1, occ, ps, pl, hocc, hps, hpl, rfl⟩ := index_iff hI hy
  obtain ⟨n2, cs2, S, V, wl, o, K, x, W, -, hw, ho, hdx, hW, ex, rfl⟩ := (wcomponent_iff hP).mp hz
  obtain ⟨n3, cs3, S', V', wl', o', K', y, W', -, -, ho', hdy, hW', ey, rfl⟩ := (wcomponent_iff hP).mp hw'
  obtain ⟨outer, on, l, c, f, hi, l', c', f', hi', rfl⟩ := split_some hb
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨e21, h21, h⟩ := seq_some h
  obtain ⟨e22, h22, h⟩ := seq_some h
  obtain ⟨e23, h23, h⟩ := seq_some h
  obtain ⟨ec, hcc, h⟩ := seq_some h
  obtain ⟨ed, hdd, h⟩ := seq_some h
  obtain ⟨e3, h3, h⟩ := seq_some h
  obtain ⟨e4, h4, h⟩ := seq_some h
  obtain ⟨e5, h5, h⟩ := seq_some h
  obtain ⟨e6, h6, h⟩ := seq_some h
  obtain ⟨e7, h7, h⟩ := seq_some h
  obtain ⟨e8, h8, h⟩ := seq_some h
  obtain ⟨e9, h9, h⟩ := seq_some h
  obtain ⟨e10, h10, h⟩ := seq_some h
  obtain ⟨e11, h11, h12⟩ := seq_some h
  cases h1
  obtain ⟨hq, rfl⟩ := require_some h2
  obtain ⟨hq, hs⟩ := and_true hq
  obtain ⟨hq, hq3⟩ := and_true hq
  obtain ⟨hq1, hq2⟩ := and_true hq
  obtain ⟨rfl, rfl⟩ := same_cnf hq1 rfl rfl
  obtain ⟨e, rfl⟩ := same_cnf (n := n2) (cs := cs2) hq2 rfl rfl
  cases Int.ofNat.inj e
  obtain ⟨e, rfl⟩ := same_cnf (n := n3) (cs := cs3) hq3 rfl rfl
  cases Int.ofNat.inj e
  rw [eval_call (run := cnf.inScope.call) rfl (vs := [.int n, ints outer]) rfl, inScope_run] at hs
  have hs := scopeB_iff.mp (Value.bool.inj (Option.some.inj hs))
  have hoc := index_good hc hocc hps hpl
  let D : Value := impliedValue n cs1 ds
  let X : Value := .list #[cnfValue n cs1, occ, ps, pl]
  let P : Value := wcomponentValue n cs1 S wl V o K x
  let Q : Value := wcomponentValue n cs1 S' wl' V' o' K' y
  let T : Value := .list #[ints outer, .int on, branchValue l c f hi, branchValue l' c' f' hi']
  cases h21
  have h22 : some e22 = some [D, X, P, Q, T, .int n, .int on.natAbs, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0] := by
    rw [← h22]
    by_cases hneg : on < 0
    · have e : (on.natAbs : Int) = -on := by omega
      rw [e]
      simp [Stmt.exec, Expr.eval, op_lt, hneg, op_mul, op_add, update, Value.put, noPath, weights.wsplit, List.replicate, op_get, get1, D, X, P, Q, T, impliedValue]
    · have e : (on.natAbs : Int) = on := by omega
      rw [e]
      simp [Stmt.exec, Expr.eval, op_lt, hneg, update, Value.put, noPath, weights.wsplit, List.replicate, op_get, get1, D, X, P, Q, T, impliedValue]
  cases h22
  obtain ⟨hq, rfl⟩ := require_some h23
  obtain ⟨hq, hO⟩ := and_true hq
  obtain ⟨h7', h8'⟩ := and_true hq
  cases Int.ofNat.inj (same_int (a := S) (b := S') h7' rfl rfl)
  have ew := same_ws (a := wl) (b := wl') h8' rfl rfl
  subst ew
  have hO : S.testBit on.natAbs = true := by
    obtain ⟨y, h5, h6⟩ := op1_some hO
    have hand : Expr.eval weights.wsplit.calls [D, X, P, Q, T, .int n, .int on.natAbs, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0]
        (.op2 .and (.op2 .get (.var 2) (.const (.int 1))) (.op1 .bit (.var 6))) = some (.int (S &&& 2 ^ on.natAbs : Nat)) :=
      (eval_op2 rfl ((eval_op1 rfl).trans (op_bit _))).trans (op_meet S _)
    have h5 := (eval_op2 hand rfl).symm.trans h5
    rw [op_eq] at h5
    cases h5
    cases hO : S.testBit on.natAbs
    · rw [(and_bit S _).mpr hO] at h6; cases h6
    · rfl
  let CV : Value := componentValue n cs1 S S V o K 0
  let DV : Value := componentValue n cs1 S S V' o' K' 0
  obtain ⟨cv, hcv, rfl⟩ := set_some hcc
  obtain rfl : cv = CV := Option.some.inj (hcv.symm.trans rfl)
  obtain ⟨dv, hdv, rfl⟩ := set_some hdd
  obtain rfl : dv = DV := Option.some.inj (hdv.symm.trans rfl)
  obtain ⟨hr1, rfl⟩ := require_some h3
  obtain ⟨hr2, rfl⟩ := require_some h4
  obtain ⟨a, b1', b2'⟩ := check_some rfl rfl hr1 rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨b, b1, b2⟩ := check_some (s := ints [-on]) rfl rfl hr2 rfl rfl
    (by simp [Expr.eval, op_get, get1, op_mul, op_add, op_push, ints, T]) rfl rfl rfl rfl
  cases h5
  obtain ⟨va, u, rfl, hon⟩ := any_some (n := l.length) (s := 9) (i := 10)
    (E := fun v w => [D, X, P, Q, T, .int n, .int on.natAbs, CV, DV, v, w, .int 0, .int 0, .int 0]) places h6 (by ev [T, branchValue])
  cases h7
  obtain ⟨vb, u, rfl, hoff⟩ := any_some (n := l'.length) (s := 11) (i := 10)
    (E := fun v w => [D, X, P, Q, T, .int n, .int on.natAbs, CV, DV, va, w, v, .int 0, .int 0]) places h8 (by ev [T, branchValue])
  obtain ⟨hab, rfl⟩ := require_some h9
  obtain ⟨hva, hvb⟩ := and_true hab
  have hon : on ∈ l := by
    rcases hon (Option.some.inj hva) with e | ⟨j, u, hj, e⟩
    · cases e
    · ev_at e [T, branchValue, get_ints hj]
      rw [← e]; exact List.getElem_mem hj
  have hoff : -on ∈ l' := by
    rcases hoff (Option.some.inj hvb) with e | ⟨j, u, hj, e⟩
    · cases e
    · ev_at e [T, branchValue, get_ints hj]
      rw [← e]; exact List.getElem_mem hj
  obtain ⟨xv, hxv, rfl⟩ := set_some h10
  obtain ⟨yv, hyv, rfl⟩ := set_some h11
  have hxv := (eval_call (run := components.extendBy.call) rfl rfl).symm.trans hxv
  have hyv := (eval_call (run := components.extendBy.call) rfl rfl).symm.trans hyv
  obtain ⟨V1, K1, j1, rfl, hz1, hf1, W1, hW1, t1⟩ := warm (start := [on]) hd hf hoc ho b1' b2' hxv (wfun wl) hW
  obtain ⟨V2, K2, j2, rfl, hz2, hf2, W2, hW2, t2⟩ := warm (start := [-on]) hd hf hoc ho' b1 b2 hyv (wfun wl) hW'
  obtain ⟨hv, rfl⟩ := require_some h12
  obtain ⟨z, h1, h2⟩ := eq_true hv
  cases h1
  cases Int.ofNat.inj (Value.int.inj (Option.some.inj h2))
  have h0 := (hz1 on hon).1
  have hr' : ∀ σ, (cnf σ cs1 = true ∧ clause σ outer = false) →
      ((cnf σ cs1 = true ∧ clause σ outer = false) ∧ ∀ m ∈ [on], lit σ m = true) ∨
      ((cnf σ cs1 = true ∧ clause σ outer = false) ∧ ∀ m ∈ [-on], lit σ m = true) := fun σ hσ => by
    cases e : lit σ on
    · exact .inr ⟨hσ, by simp [lit_neg h0, e]⟩
    · exact .inl ⟨hσ, by simp [e]⟩
  obtain ⟨s1, s2⟩ := hW1.split hW2 h0 hon hoff hO hr' (wfun wl)
  obtain ⟨f1, f2⟩ := factorF_num hw S l f
  obtain ⟨g1, g2⟩ := factorF_num hw S l' f'
  have d1 := fmul_den hdx f1
  have d2 := fmul_den hdy g1
  refine ⟨n, _, S, V1, wl, outer, K1 &&& K2, fadd (fmul x (factorF wl S l f)) (fmul y (factorF wl S l' f')), fun σ => W1 σ || W2 σ,
    hc, hw, hs, fadd_den d1 d2, s1, ?_, ?_⟩
  · rw [fadd_num (by omega) (by omega), fmul_num (by omega) (by omega), fmul_num (by omega) (by omega), ex, ey, f2, g2, s2, t1, t2]
  · refine Option.some.inj (hr.symm.trans ?_)
    simp [weights.wsplit, Expr.eval, wfields, extendedValue, op_get, get0, get1, get2, get3, get4, op_push, op_meet, T, X, P, Q,
      show weights.wsplit.calls[48]? = some weights.numMul.call from rfl, show weights.wsplit.calls[47]? = some weights.numAdd.call from rfl,
      show weights.wsplit.calls[67]? = some weights.factor.call from rfl, factor_run hw S c hi hz1 hf1, factor_run hw S c' hi' hz2 hf2,
      numMul_run, numAdd_run]
    rfl

theorem promised4 {C : Calls} {t1 t2 t3 t4 : Ty} {args : List Value} (h : Promised C [t1, t2, t3, t4] args) :
    ∃ a b c d, args = [a, b, c, d] ∧ t1.Ok C a ∧ t2.Ok C b ∧ t3.Ok C c ∧ t4.Ok C d := by
  match args, h with
  | [a, b, c, d], h => exact ⟨a, b, c, d, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

include hN in
theorem scale_ok : Keeps C weights.scale weights.scale.call := by
  intro args r ha h
  refine (weighted_iff hN).mpr ?_
  obtain ⟨a0, a1, a2, a3, rfl, hx, ⟨v, rfl⟩, hy, hp⟩ := promised4 ha
  obtain ⟨n, cs, vs, wl, x, hc, hv, hw, hd, ex, rfl⟩ := (weighted_iff hN).mp hx
  obtain ⟨f, rfl⟩ := (num_ok _).mp hy
  obtain ⟨NP, rfl⟩ := (pair_ok _).mp hp
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨e3, h3, h⟩ := seq_some h
  obtain ⟨e4, h4, h⟩ := seq_some h
  obtain ⟨e5, h5, h⟩ := seq_some h
  obtain ⟨e6, h6, h⟩ := seq_some h
  obtain ⟨e7, h7, h8⟩ := seq_some h
  cases h1
  obtain ⟨hq, rfl⟩ := require_some h2
  obtain ⟨hq, q4⟩ := and_true hq
  obtain ⟨hq, q3⟩ := and_true hq
  obtain ⟨q1, q2⟩ := and_true hq
  have hfd := den_some q1 rfl
  ev_at q2 []
  have q3 : v ≤ n := not_lt_some (x := n) (y := v) q3 rfl rfl
  rw [eval_call (run := weights.okPair.call) rfl (vs := [pairValue NP]) rfl, okPair_run] at q4
  have q4 : NP.length = 2 ∧ ∀ q ∈ NP, 0 < q.den := by simpa [okPairB] using q4
  obtain ⟨p0, p1, rfl⟩ : ∃ p0 p1, NP = [p0, p1] := by
    match NP, q4.1 with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  have hp0 := q4.2 p0 (by simp)
  have hp1 := q4.2 p1 (by simp)
  cases h3
  let CW : Value := .list #[wproblemValue n cs vs wl, x.value]
  obtain ⟨sh, u, rfl, hsh⟩ := any_some (n := vs.length) (s := 5) (i := 6)
    (E := fun a w => [CW, .int v, f.value, pairValue [p0, p1], wproblemValue n cs vs wl, a, w, .int 0]) places h4 (by ev [wproblemValue])
  obtain ⟨hq, rfl⟩ := require_some h5
  have hmem : v ∈ vs := by
    rcases hsh (Option.some.inj hq) with e | ⟨j, u, hj, e⟩
    · cases e
    · ev_at e [wproblemValue, get_ints hj]
      rw [← e]; exact List.getElem_mem hj
  cases h6
  obtain ⟨m, rfl⟩ : ∃ m : Nat, v = (m : Int) + 1 := ⟨(v - 1).toNat, by omega⟩
  obtain ⟨hi, i0, i1, e0, e1⟩ := fw_get hw (m := m) (by omega)
  have g0 : Op2.eval .get (pairValue wl[m]) (.int 0) = some wl[m][0].value := get_pair (l := wl[m]) (k := 0) i0
  have g1 : Op2.eval .get (pairValue wl[m]) (.int 1) = some wl[m][1].value := get_pair (l := wl[m]) (k := 1) i1
  have n0 : Op2.eval .get (pairValue [p0, p1]) (.int 0) = some p0.value := rfl
  have n1 : Op2.eval .get (pairValue [p0, p1]) (.int 1) = some p1.value := rfl
  have a2 : (m : Int) + 1 + -1 = m := by omega
  have dm := hw.2 _ (List.getElem_mem hi)
  have d0 := dm.2 _ (List.getElem_mem i0)
  have d1 := dm.2 _ (List.getElem_mem i1)
  obtain ⟨hq, rfl⟩ := require_some h7
  simp [Expr.eval, op_get, op_push, op_add, op_mul, op_and, a2, get_ws hi, g0, g1, n0, n1, wproblemValue, get2,
    show weights.scale.calls[48]? = some weights.numMul.call from rfl, show weights.scale.calls[49]? = some weights.numEqual.call from rfl,
    numMul_run, numEqual_run] at hq
  have q0 := (feq_iff (by omega) (by have := fmul_den d0 hfd; omega)).mp hq.1
  have q1' := (feq_iff (by omega) (by have := fmul_den d1 hfd; omega)).mp hq.2
  rw [fmul_num (by omega) (by omega)] at q0 q1'
  have hput : Value.put (pairValue [p0, p1]) [.int m] (wsValue wl) = some (wsValue (wl.set m [p0, p1])) := put_map pairValue wl hi rfl
  simp [Stmt.exec, Expr.eval, op_push, op_add, op_mul, a2, update, hput] at h8
  have hw' : OkW n (wl.set m [p0, p1]) := ⟨by rw [List.length_set]; exact hw.1, fun l hl => by
    rcases List.mem_or_eq_of_mem_set hl with hl | rfl
    · exact hw.2 l hl
    · exact q4⟩
  have hs : ∀ b, wfun (wl.set m [p0, p1]) (m + 1) b = wfun wl (m + 1) b * f.num := by
    intro b
    cases b
    · have : fw (wl.set m [p0, p1]) (m + 1) false = p1 := by simp [fw, List.getD_eq_getElem?_getD, hi]
      unfold wfun; rw [this, e1]; exact q1'
    · have : fw (wl.set m [p0, p1]) (m + 1) true = p0 := by simp [fw, List.getD_eq_getElem?_getD, hi]
      unfold wfun; rw [this, e0]; exact q0
  have ho : ∀ u b, 1 ≤ u → u ≠ m + 1 → wfun (wl.set m [p0, p1]) u b = wfun wl u b := by
    intro u b h1 hne
    have : (wl.set m [p0, p1]).getD (u - 1) [] = wl.getD (u - 1) [] := by
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_set_ne (by omega)]
    unfold wfun fw
    rw [this]
  have hbit : (setN vs).testBit (m + 1) = true := setN_bit.mpr ⟨_, hmem, by omega⟩
  subst h8
  refine ⟨n, cs, vs, wl.set m [p0, p1], fmul x f, hc, hv, hw', fmul_den hd hfd, ?_, ?_⟩
  · rw [fmul_num (by omega) (by omega), ex, (countF_num hw cs _).2, (countF_num hw' cs _).2, total_scale hbit (by omega) (by omega) hs ho]
  · refine Option.some.inj (hr.symm.trans ?_)
    simp [weights.scale, Expr.eval, op_get, op_push, get0, get1, wproblemValue, CW,
      show weights.scale.calls[48]? = some weights.numMul.call from rfl, numMul_run]

theorem admitted : weights.lib.Admitted := by
  intro i f run hf hr hc
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 27 | 28 | 29 | 30
  | 31 | 35 | 36 | 37 | 38 | 39 | 44 | 46 | 47 | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 | 61 | 62 | 65 | 66 | 67 => cases hf; cases hc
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
  | 63 => cases hf; cases hr; exact wempty_ok rfl rfl
  | 64 => cases hf; cases hr; exact wproduct_ok rfl
  | 68 => cases hf; cases hr; exact wimply_ok rfl rfl rfl
  | 69 => cases hf; cases hr; exact wsplit_ok rfl rfl rfl
  | 70 => cases hf; cases hr; exact wsame_ok rfl
  | 71 => cases hf; cases hr; exact wwhole_ok rfl rfl
  | 72 => cases hf; cases hr; exact wunsat_ok rfl rfl
  | 73 => cases hf; cases hr; exact renumber_ok rfl
  | 74 => cases hf; cases hr; exact scale_ok rfl
  | _ + 75 => cases hf

end Cert.Weights
