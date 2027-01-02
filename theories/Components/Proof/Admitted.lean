import Components.Proof.Extend
/-
The proof of `components.lib`: every function keeps the invariants.
-/
namespace Cert.Components
open Cert Cert.Count Cert.Cnf

set_option linter.unusedSimpArgs false

variable {C : Calls}

theorem promised2 {C : Calls} {t1 t2 : Ty} {args : List Value} (h : Promised C [t1, t2] args) :
    ∃ a b, args = [a, b] ∧ t1.Ok C a ∧ t2.Ok C b := by
  match args, h with
  | [a, b], h => exact ⟨a, b, rfl, h.1, h.2.1⟩

theorem promised3 {C : Calls} {t1 t2 t3 : Ty} {args : List Value} (h : Promised C [t1, t2, t3] args) :
    ∃ a b c, args = [a, b, c] ∧ t1.Ok C a ∧ t2.Ok C b ∧ t3.Ok C c := by
  match args, h with
  | [a, b, c], h => exact ⟨a, b, c, rfl, h.1, h.2.1, h.2.2.1⟩

theorem promised4 {C : Calls} {t1 t2 t3 t4 : Ty} {args : List Value} (h : Promised C [t1, t2, t3, t4] args) :
    ∃ a b c d, args = [a, b, c, d] ∧ t1.Ok C a ∧ t2.Ok C b ∧ t3.Ok C c ∧ t4.Ok C d := by
  match args, h with
  | [a, b, c, d], h => exact ⟨a, b, c, d, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem promised5 {C : Calls} {t1 t2 t3 t4 t5 : Ty} {args : List Value} (h : Promised C [t1, t2, t3, t4, t5] args) :
    ∃ a b c d e, args = [a, b, c, d, e] ∧ t1.Ok C a ∧ t2.Ok C b ∧ t3.Ok C c ∧ t4.Ok C d ∧ t5.Ok C e := by
  match args, h with
  | [a, b, c, d, e], h => exact ⟨a, b, c, d, e, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

theorem promised6 {C : Calls} {t1 t2 t3 t4 t5 t6 : Ty} {args : List Value} (h : Promised C [t1, t2, t3, t4, t5, t6] args) :
    ∃ a b c d e f, args = [a, b, c, d, e, f] ∧ t1.Ok C a ∧ t2.Ok C b ∧ t3.Ok C c ∧ t4.Ok C d ∧ t5.Ok C e ∧ t6.Ok C f := by
  match args, h with
  | [a, b, c, d, e, f], h => exact ⟨a, b, c, d, e, f, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-! `tautology` -/

theorem tautology_some {n : Nat} {c : List Int} (hc : Scope n c) (h : components.tautology.call [ints c] = some (.bool true)) :
    ∀ σ, clause σ c = true := by
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h2⟩ := seq_some h
  cases h1
  obtain ⟨v, w1, w2, rfl, hv⟩ := loop_inv (n := c.length)
    (fun _ e => ∃ v w1 w2, e = [ints c, v, w1, w2] ∧ (v = .bool true → ∃ i j, ∃ (hi : i < c.length) (hj : j < c.length), c[i] = -c[j]))
    h2 (by ev []) ⟨_, _, _, rfl, fun h => by cases h⟩ (by
      rintro i e e' hi ⟨v, w1, w2, rfl, ih⟩ h
      obtain ⟨v', w, rfl, hv⟩ := any_some (n := i) (E := fun v w => [ints c, v, .int i, w]) (s := 1) (i := 3) places h rfl
      refine ⟨_, _, _, rfl, fun e => ?_⟩
      rcases hv e with e | ⟨j, u, hj, e⟩
      · exact ih e
      · have hj : j < c.length := by omega
        ev_at e [get_ints hi, get_ints hj]
        exact ⟨i, j, hi, hj, e⟩)
  cases hr
  obtain ⟨i, j, hi, hj, e⟩ := hv rfl
  intro σ
  have h0 := (hc _ (List.getElem_mem hj)).1
  apply List.any_eq_true.mpr
  cases hl : lit σ c[j]
  · exact ⟨_, List.getElem_mem hi, by rw [e, lit_neg h0, hl]; rfl⟩
  · exact ⟨_, List.getElem_mem hj, hl⟩

/-! `learn` -/

theorem learn_some {n : Nat} {cs ds : List (List Int)} {steps : List (List Int × List Int)} {v} (hd : InScope n ds)
    (h : components.learn.call [impliedValue n cs ds, .list (steps.map rupValue).toArray] = some v) :
    ∃ ds', v = impliedValue n cs ds' ∧ InScope n ds' ∧ ∀ σ, cnf σ ds = true → cnf σ ds' = true := by
  let D : Value := impliedValue n cs ds
  let S : Value := .list (steps.map rupValue).toArray
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨e3, h3, h4⟩ := seq_some h
  cases h1
  cases h2
  obtain ⟨x, hx, rfl⟩ := set_some h3
  have hx : x = .list (Array.replicate (2 * n + 1) (.int (-1))) := by
    rw [eval_op2 (x := .int (2 * n + 1 : Nat)) (y := .int (-1)) (by ev [components.learn]) rfl, op_fill] at hx
    exact (Option.some.inj hx).symm
  subst hx
  obtain ⟨es, a, w1, w2, w3, w4, w5, w6, w7, w8, rfl, -, hs, hf⟩ := loop_inv (n := steps.length)
    (fun i e => ∃ es a w1 w2 w3 w4 w5 w6 w7 w8, e = [D, S, .int n, cls es, .list a, w1, w2, w3, w4, w5, w6, w7, w8] ∧
      Before i a ∧ InScope n es ∧ ∀ σ, cnf σ ds = true → cnf σ es = true)
    h4 (by ev [S]) ⟨ds, _, _, _, _, _, _, _, _, _, rfl, fun j v h => ⟨_, (get_fill h).1, by omega⟩, hd, fun _ h => h⟩ (by
      rintro i e e' hi ⟨es, a, w1, w2, w3, w4, w5, w6, w7, w8, rfl, hb, hs, hf⟩ h
      let c := steps[i].1
      let hints := steps[i].2
      have hstep : Op2.eval .get S (.int i) = some (rupValue steps[i]) := get_map rupValue steps hi
      have hc : Expr.eval components.learn.calls [D, S, .int n, cls es, .list a, .int i, w2, w3, w4, w5, w6, w7, w8]
        (.op2 .get (.op2 .get (.var 1) (.var 5)) (.const (.int 0))) = some (ints c) := by ev [hstep, rupValue]; rfl
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨e2, h2, h⟩ := seq_some h
      obtain ⟨e3, h3, h⟩ := seq_some h
      obtain ⟨e4, h4, h⟩ := seq_some h
      obtain ⟨e5, h5, h⟩ := seq_some h
      obtain ⟨e6, h6, h⟩ := seq_some h
      obtain ⟨e7, h7, h8⟩ := seq_some h
      obtain ⟨x, hx, rfl⟩ := set_some h1
      cases hc.symm.trans hx
      obtain ⟨hq, rfl⟩ := require_some h2
      rw [eval_call (run := cnf.inScope.call) rfl (vs := [.int n, ints c]) rfl, inScope_run] at hq
      have hsc := scopeB_iff.mp (Value.bool.inj (Option.some.inj hq))
      let G : Assignment → Prop := fun σ => cnf σ es = true ∧ clause σ c = false
      let I : Array Value → Prop := fun a => Before (i + 1) a ∧ Known n (.int i) (Fails G) a
      obtain ⟨a, w, rfl, ha⟩ := put_loop (E := fun a w => [D, S, .int n, cls es, a, .int i, ints c, w, w4, w5, w6, w7, w8])
        (s := 4) (i := 7) places I (n := c.length) h3 (by ev [])
        ⟨fun j v h => (hb j v h).imp fun z h => ⟨h.1, by omega⟩, fun l _ h => by
          obtain ⟨z, e, hz⟩ := hb _ _ h
          cases e; omega⟩
        (fun k a b v j hk ha hv hj hp => by
          cases hv
          ev_at hj [get_ints hk]
          subst hj
          exact ⟨ha.1.put (by omega) hp, ha.2.put hp fun _ σ hσ => not_clause hσ.2 (List.getElem_mem hk)⟩)
      cases h4
      have hh : Expr.eval components.learn.calls [D, S, .int n, cls es, .list a, .int i, ints c, w, .bool false, w5, w6, w7, w8]
        (.op2 .get (.op2 .get (.var 1) (.var 5)) (.const (.int 1))) = some (ints hints) := by ev [hstep, rupValue]; rfl
      obtain ⟨x, hx, rfl⟩ := set_some h5
      cases hh.symm.trans hx
      obtain ⟨a, done, w1, w2, w3, w4, rfl, ha, hdone⟩ := loop_inv (n := hints.length)
        (fun _ e => ∃ a done w1 w2 w3 w4, e = [D, S, .int n, cls es, .list a, .int i, ints c, w1, done, ints hints, w2, w3, w4] ∧
          I a ∧ (done = .bool true → ∀ σ, ¬ G σ))
        h6 (by ev []) ⟨a, _, _, _, _, _, rfl, ha, fun h => by cases h⟩ (by
          rintro k e e' hk ⟨a, done, w1, w2, w3, w4, rfl, ha, hdone⟩ h
          rcases ite_some h with ⟨-, h⟩ | ⟨-, h⟩
          rotate_left
          · cases h
            exact ⟨a, done, _, _, _, _, rfl, ha, hdone⟩
          obtain ⟨e1, h1, h⟩ := seq_some h
          obtain ⟨e2, h2, h⟩ := seq_some h
          obtain ⟨e3, h3, h⟩ := seq_some h
          obtain ⟨e4, h4, h5⟩ := seq_some h
          obtain ⟨x, hx, rfl⟩ := set_some h1
          cases h2
          rw [eval_op2 (x := cls es) (y := .int hints[k]) rfl (by ev [get_ints hk])] at hx
          obtain ⟨d, hm, rfl⟩ := get_cls_some hx
          obtain ⟨l, w, rfl, hl⟩ := unit_loop (P := Fails G) (d := d) (u := 12) (i := 7)
            (E := fun u w => [D, S, .int n, cls es, .list a, .int i, ints c, w, done, ints hints, .int k, ints d, u])
            places h3 (by ev []) (fun a k h => by ev [get_ints h])
            (fun u k h ht => by
              obtain ⟨x, h1, h2⟩ := eq_true ht
              cases h2
              ev_at h1 [get_ints h]
              exact ha.2 _ (hs d hm _ (List.getElem_mem h)).1 h1)
            (fun l hl => (hs d hm l hl).1)
          obtain ⟨hneg, hzero⟩ := unit_next (G := G) (fun σ hσ => List.all_eq_true.mp hσ.1 d hm) hl
          obtain ⟨done', rfl, hdone'⟩ : ∃ done', e4 = [D, S, .int n, cls es, .list a, .int i, ints c, w, done', ints hints, .int k, ints d,
              .int l] ∧ (done' = .bool true → ∀ σ, ¬ G σ) := by
            rcases ite_some h4 with ⟨h6, h7⟩ | ⟨-, h7⟩
            · cases h7
              ev_at h6 []
              exact ⟨_, rfl, fun _ => hzero h6⟩
            · cases h7
              exact ⟨_, rfl, hdone⟩
          obtain ⟨v, j, b, hv, hj, hp, rfl⟩ := put_some h5 rfl
          cases hv
          ev_at hj []
          subst hj
          exact ⟨b, _, _, _, _, _, rfl, ⟨ha.1.put (by omega) hp, ha.2.put hp hneg⟩, hdone'⟩)
      obtain ⟨hq, rfl⟩ := require_some h7
      have hno := hdone (Option.some.inj hq)
      obtain ⟨v, hv, rfl⟩ := push_some h8 rfl
      cases hv
      refine ⟨es ++ [c], a, .int i, ints c, w1, done, ints hints, w2, w3, w4, ?_, ha.1, ?_, fun σ hσ => ?_⟩
      · simp [cls]
      · intro d hd
        rcases List.mem_append.mp hd with hd | hd
        · exact hs d hd
        · cases List.mem_singleton.mp hd; exact hsc
      · have h1 := hf σ hσ
        rw [cnf, List.all_append, Bool.and_eq_true]
        refine ⟨h1, ?_⟩
        cases e : clause σ c
        · exact (hno σ ⟨h1, e⟩).elim
        · simp [e])
  refine ⟨es, ?_, hs, hf⟩
  refine (Option.some.inj (hr.symm.trans ?_))
  ev [components.learn, D, impliedValue]

/-! The functions. `hF`, `hP`, `hD`, `hN`, `hI`: the numbers of the invariants in `C`. -/

variable (hF : C[8]? = some components.Implied.invariant.call) (hP : C[20]? = some components.Component.invariant.call) (hD : C[23]? = some components.Determined.invariant.call)
  (hN : C[24]? = some components.Counted.invariant.call) (hI : C[31]? = some components.Index.invariant.call)

include hF in
theorem start_ok : Keeps C components.start components.start.call := by
  intro args v ha h
  refine (implied_iff hF).mpr ?_
  match args, ha with
  | [x], ha =>
    obtain ⟨n, cs, rfl⟩ := cnf_ok.mp ha.1
    obtain ⟨env, h, hr⟩ := call_some h
    obtain ⟨hq, rfl⟩ := require_some h
    rw [eval_call (run := cnf.wellFormed.call) rfl (vs := [cnfValue n cs]) rfl, wellFormed_run] at hq
    obtain ⟨n, rfl, hc⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj hq))
    exact ⟨n, cs, cs, hc, hc, fun _ h => h, (Option.some.inj hr).symm⟩

include hF in
theorem learn_ok : Keeps C components.learn components.learn.call := by
  intro args v ha h
  refine (implied_iff hF).mpr ?_
  match args, ha with
  | [x, y], ha =>
    obtain ⟨n, cs, ds, hc, hd, hf, rfl⟩ := (implied_iff hF).mp ha.1
    obtain ⟨steps, rfl⟩ := (list_ok rup_ok _).mp ha.2.1
    obtain ⟨es, rfl, he, hf'⟩ := learn_some hd h
    exact ⟨n, cs, es, hc, he, fun σ hσ => hf' σ (hf σ hσ), rfl⟩

include hF hI in
theorem index_ok : Keeps C components.index components.index.call := by
  intro args v ha h
  match args, ha with
  | [x], ha =>
    obtain ⟨n, cs, ds, hc, hd, hf, rfl⟩ := (implied_iff hF).mp ha.1
    obtain ⟨env, h, hr⟩ := call_some h
    cases h
    obtain ⟨a, c3, h1, h4, h5⟩ := op2_some hr
    obtain ⟨a, c2, h1, h3, h6⟩ := op2_some h1
    obtain ⟨a, c1, h1, h2, h7⟩ := op2_some h1
    cases h1
    have h2 := (eval_call (run := components.occurrences.call) rfl (vs := [cnfValue n cs]) rfl).symm.trans h2
    have h3 := (eval_call (run := components.pieces.call) rfl (vs := [cnfValue n cs]) rfl).symm.trans h3
    have h4 := (eval_call (run := components.places.call) rfl (vs := [.int ((n : Int) + cs.length)])
      (by ev [impliedValue, cnfValue])).symm.trans h4
    obtain ⟨occ, rfl, ho⟩ := occurrences_some hc h2
    obtain ⟨ps, rfl, hp⟩ := pieces_some hc h3
    obtain ⟨pl, rfl, hat⟩ := places_some (k := n + cs.length) (by simpa using h4)
    rw [op_push] at h7; cases h7
    rw [op_push] at h6; cases h6
    rw [op_push] at h5; cases h5
    refine ⟨⟨_, _, rfl, cnf_ok.mpr ⟨_, _, rfl⟩, _, _, rfl, ⟨_, rfl, fun x hx => ?_⟩, _, _, rfl, ⟨_, rfl, fun x hx => ?_⟩,
      _, _, rfl, ⟨_, rfl, fun x hx => ?_⟩, rfl⟩, _, _, hI, rfl, call_run rfl ?_⟩
    · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hx
      obtain ⟨-, s, e, -⟩ := ho (j - n) _ (by
        rw [show (n : Int) + (j - n) = (j : Nat) by omega, get_nat]; exact Array.getElem?_eq_getElem hj)
      exact ⟨s, e⟩
    · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hx
      obtain ⟨qs, e, hq⟩ := hp (j - n) _ (by
        rw [show (n : Int) + (j - n) = (j : Nat) by omega, get_nat]; exact Array.getElem?_eq_getElem hj)
      refine ⟨qs, e, fun q hq' => ?_⟩
      obtain ⟨w, m, rfl, -⟩ := hq q hq'
      exact ⟨_, rfl, fun z hz => by simp at hz; rcases hz with rfl | rfl <;> exact ⟨_, rfl⟩⟩
    · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hx
      have e := hat.2 j (by have := hat.1; omega)
      rw [Option.some.inj ((Array.getElem?_eq_getElem hj).symm.trans e)]
      exact ⟨_, rfl, fun z hz => by simp at hz; rcases hz with rfl | rfl <;> exact ⟨_, rfl⟩⟩
    · refine and_eval (and_eval ?_ ?_) ?_
      · refine (eval_op2 rfl ((eval_call (run := components.occurrences.call) rfl (vs := [cnfValue n cs]) rfl).trans h2)).trans ?_
        rw [op_eq, decide_eq_true rfl]
      · refine (eval_op2 rfl ((eval_call (run := components.pieces.call) rfl (vs := [cnfValue n cs]) rfl).trans h3)).trans ?_
        rw [op_eq, decide_eq_true rfl]
      · refine (eval_op2 rfl ((eval_call (run := components.places.call) rfl (vs := [.int ((n : Int) + cs.length)])
          (by ev [cnfValue])).trans h4)).trans ?_
        rw [op_eq, decide_eq_true rfl]

include hF hP in
theorem empty_ok : Keeps C components.empty components.empty.call := by
  intro args v ha h
  refine (component_iff hP).mpr ?_
  match args, ha with
  | [x, y, z], ha =>
    obtain ⟨n, cs, ds, hc, hd, hf, rfl⟩ := (implied_iff hF).mp ha.1
    obtain ⟨S, rfl⟩ := ha.2.1
    obtain ⟨O, rfl⟩ := ha.2.2.1
    obtain ⟨env, h, hr⟩ := call_some h
    obtain ⟨hq, rfl⟩ := require_some h
    obtain ⟨hq, h3⟩ := and_true hq
    obtain ⟨h1, h2⟩ := and_true hq
    obtain ⟨S, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h1)
    obtain ⟨O, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h2)
    cases hr
    exact ⟨n, cs, S, O, 0, [], 0, 1, hc, by simp [Scope], subset_some h3 rfl rfl,
      ⟨by rw [Nat.zero_and]; exact upper_none _ _, lower_none _ _ _⟩, rfl⟩

theorem scope_append {n : Nat} {a b : List Int} (ha : Scope n a) (hb : Scope n b) : Scope n (a ++ b) :=
  fun l hl => (List.mem_append.mp hl).elim (ha l) (hb l)

theorem same_int {C : Calls} {x y : Expr} {env : Env} {a b : Int} (h : (Expr.op2 .eq x y).eval C env = some (.bool true))
    (hx : x.eval C env = some (.int a)) (hy : y.eval C env = some (.int b)) : a = b := by
  obtain ⟨z, h1, h2⟩ := eq_true h
  exact Value.int.inj (Option.some.inj ((hx.symm.trans h1).trans (h2.symm.trans hy)))

include hP in
theorem product_ok : Keeps C components.product components.product.call := by
  intro args v ha h
  refine (component_iff hP).mpr ?_
  obtain ⟨x, y, rfl, hx, hy⟩ := promised2 ha
  · skip
    obtain ⟨n, cs, S, O, V, o, K, k, hc, ho, hSO, hp, rfl⟩ := (component_iff hP).mp hx
    obtain ⟨n', cs', S', O', V', o', K', k', -, ho', -, hp', rfl⟩ := (component_iff hP).mp hy
    obtain ⟨env, h, hr⟩ := call_some h
    obtain ⟨hq, rfl⟩ := require_some h
    obtain ⟨hq, h2⟩ := and_true hq
    obtain ⟨hq, h7⟩ := and_true hq
    obtain ⟨h1, h8⟩ := and_true hq
    cases Int.ofNat.inj (same_int (a := S) (b := S') h8 rfl rfl)
    cases Int.ofNat.inj (same_int (a := O) (b := O') h7 rfl rfl)
    obtain ⟨z, h3, h4⟩ := eq_true h1
    cases h3
    have h4 : cnfValue n' cs' = cnfValue n cs := Option.some.inj h4
    obtain ⟨e, rfl⟩ := cnf_inj h4.symm
    cases Int.ofNat.inj e
    obtain ⟨z, h5, h6⟩ := eq_true h2
    cases h6
    rw [eval_op2 (x := .int V) (y := .int V') rfl rfl, op_meet] at h5
    have hd : V &&& V' = 0 := Int.ofNat.inj (Value.int.inj (Option.some.inj h5))
    refine ⟨n, cs, S, O, V ||| V', o ++ o', K ||| K', k * k', hc, scope_append ho ho', hSO,
      ⟨(hp.upper.both_part hp'.upper hd).weaken ?_, hp.lower.both hp'.lower hd⟩, ?_⟩
    · intro σ ⟨h1, h2⟩
      have h2 : (o ++ o').any (lit σ) = false := h2
      rw [List.any_append, Bool.or_eq_false_iff] at h2
      exact ⟨⟨h1, h2.1⟩, h1, h2.2⟩
    · refine Option.some.inj (hr.symm.trans ?_)
      have cat : Op2.eval .cat (ints o) (ints o') = some (ints (o ++ o')) := by simp [ints, op_cat]
      simp [components.product, Expr.eval, fields, op_push, op_join, cat, op_mul]
      rfl

/-- The check before `extendBy`. -/
theorem check_some {C : Calls} {D O S H N B P : Expr} {env : Env} {d o s h n b p : Value}
    (h26 : C[35]? = some components.propagate.call) (h27 : C[36]? = some components.branchHolds.call)
    (hc : (Expr.call 36 (.op2 .push (.op2 .push (.op2 .push (.op2 .push (.const (.list #[])) (.call 35
      (.op2 .push (.op2 .push (.op2 .push (.op2 .push (.const (.list #[])) D) O) S) H))) N) B) P)).eval C env = some (.bool true))
    (hD : D.eval C env = some d) (hO : O.eval C env = some o) (hS : S.eval C env = some s) (hH : H.eval C env = some h)
    (hN : N.eval C env = some n) (hB : B.eval C env = some b) (hP : P.eval C env = some p) :
    ∃ a, components.propagate.call [d, o, s, h] = some a ∧ components.branchHolds.call [a, n, b, p] = some (.bool true) := by
  cases e : components.propagate.call [d, o, s, h] with
  | none => simp [Expr.eval, h26, h27, hD, hO, hS, hH, hN, hB, hP, op_push, e] at hc
  | some a =>
    refine ⟨a, rfl, ?_⟩
    simpa [Expr.eval, h26, h27, hD, hO, hS, hH, hN, hB, hP, op_push, e] using hc

/-- One branch: all that starts as `start` says is in the component that `extendBy` gives, and all of that has the literals of the branch. -/
theorem arm {n : Nat} {cs ds : List (List Int)} {outer start o lits chosen free hints : List Int} {a w : Value} {S O V K k : Nat} {X : Value}
    (hd : InScope n ds) (hf : ∀ σ, cnf σ cs = true → cnf σ ds = true) (hX : IndexOk n cs X) (ho : Scope n o) (hSO : S &&& O = S) (hp : ComponentOk cs n S O V o K k)
    (h1 : components.propagate.call [impliedValue n cs ds, ints outer, ints start, ints hints] = some a)
    (h2 : components.branchHolds.call [a, .int n, branchValue lits chosen free hints, componentValue n cs S O V o K k] = some (.bool true))
    (h3 : components.extendBy.call [X, componentValue n cs S O V o K k, branchValue lits chosen free hints] = some w) :
    ∃ V' K' k' : Nat, w = extendedValue V' K' k' ∧
      Upper n (V' &&& S) (fun σ => (cnf σ cs = true ∧ clause σ outer = false) ∧ ∀ l ∈ start, lit σ l = true) k' ∧
      Lower cs n O V' K' lits k' ∧ ∀ l ∈ lits, l ≠ 0 := by
  obtain ⟨a, rfl, hk⟩ := propagate_some hd h1
  obtain ⟨ha, hb⟩ := branchHolds_some h2
  obtain ⟨V', K', k', rfl, hu, hl, hz⟩ := extendBy_some hX hSO h3
  refine ⟨V', K', k', rfl, hu _ ?_ (hp.upper.weaken ?_), hl hp.lower, hz⟩
  · intro σ hσ l hm h0
    have := hk (-l) (by omega) (ha l hm) σ ⟨hf σ hσ.1.1, hσ.1.2, hσ.2⟩
    rw [lit_neg h0] at this
    simpa using this
  · intro σ hσ
    refine ⟨hσ.1.1, Bool.eq_false_iff.mpr fun e => ?_⟩
    obtain ⟨l, hm, e⟩ := List.any_eq_true.mp e
    rw [hk l (ho l hm).1 (hb l hm) σ ⟨hf σ hσ.1.1, hσ.1.2, hσ.2⟩] at e
    cases e

include hF hI hP in
theorem imply_ok : Keeps C components.imply components.imply.call := by
  intro args v ha h
  refine (component_iff hP).mpr ?_
  obtain ⟨x, y, z, o, b, rfl, hx, hy, hz, ho, hb⟩ := promised5 ha
  · skip
    obtain ⟨n, cs, ds, hc, hd, hf, rfl⟩ := (implied_iff hF).mp hx
    obtain ⟨n1, cs1, occ, ps, pl, hocc, hps, hat, rfl⟩ := index_iff hI hy
    obtain ⟨n2, cs2, S, O, V, o', K, k, -, ho', hSO, hp, rfl⟩ := (component_iff hP).mp hz
    obtain ⟨outer, rfl⟩ := (ints_ok _).mp ho
    obtain ⟨lits, chosen, free, hints, rfl⟩ := branch_some hb
    obtain ⟨env, h, hr⟩ := call_some h
    obtain ⟨e1, h1, h2⟩ := seq_some h
    obtain ⟨hq, rfl⟩ := require_some h1
    obtain ⟨e2, h2, h3⟩ := seq_some h2
    obtain ⟨hr1, rfl⟩ := require_some h2
    obtain ⟨w, hw, rfl⟩ := set_some h3
    obtain ⟨hq, hs⟩ := and_true hq
    obtain ⟨hq1, hq2⟩ := and_true hq
    obtain ⟨rfl, rfl⟩ := same_cnf hq1 rfl rfl
    obtain ⟨e, rfl⟩ := same_cnf (n := n2) (cs := cs2) hq2 rfl rfl
    cases Int.ofNat.inj e
    rw [eval_call (run := cnf.inScope.call) rfl (vs := [.int n, ints outer]) rfl, inScope_run] at hs
    have hs := scopeB_iff.mp (Value.bool.inj (Option.some.inj hs))
    have hoc := index_good hc hocc hps hat
    obtain ⟨a, h4, h5⟩ := check_some rfl rfl hr1 rfl rfl rfl rfl rfl rfl rfl
    have h6 := (eval_call (run := components.extendBy.call) rfl rfl).symm.trans hw
    obtain ⟨V', K', k', rfl, hu, hl, -⟩ := arm (start := []) hd hf hoc ho' hSO hp h4 h5 h6
    refine ⟨n, _, S, O, V', outer, K', k', hc, hs, hSO, ⟨hu.weaken fun σ hσ => ⟨hσ, by simp⟩, hl.forget⟩, ?_⟩
    refine Option.some.inj (hr.symm.trans ?_)
    simp [components.imply, Expr.eval, fields, extendedValue, op_get, get0, get1, get2, op_push]
    rfl

include hF hI hP in
theorem split_ok : Keeps C components.split components.split.call := by
  intro args v ha h
  refine (component_iff hP).mpr ?_
  obtain ⟨x, y, z, w, b, rfl, hx, hy, hz, hw, hb⟩ := promised5 ha
  · skip
    obtain ⟨n, cs, ds, hc, hd, hf, rfl⟩ := (implied_iff hF).mp hx
    obtain ⟨n1, cs1, occ, ps, pl, hocc, hps, hat, rfl⟩ := index_iff hI hy
    obtain ⟨n2, cs2, S, O, V, o, K, k, -, ho, hSO, hp, rfl⟩ := (component_iff hP).mp hz
    obtain ⟨n3, cs3, S', O', V', o', K', k', -, ho', -, hp', rfl⟩ := (component_iff hP).mp hw
    obtain ⟨outer, on, l, c, f, hi, l', c', f', hi', rfl⟩ := split_some hb
    obtain ⟨env, h, hr⟩ := call_some h
    obtain ⟨e1, h1, h⟩ := seq_some h
    obtain ⟨e2, h2, h⟩ := seq_some h
    obtain ⟨e21, h21, h⟩ := seq_some h
    obtain ⟨e22, h22, h⟩ := seq_some h
    obtain ⟨e23, h23, h⟩ := seq_some h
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
    have hoc := index_good hc hocc hps hat
    let D : Value := impliedValue n cs1 ds
    let X : Value := .list #[cnfValue n cs1, occ, ps, pl]
    let P : Value := componentValue n cs1 S O V o K k
    let Q : Value := componentValue n cs1 S' O' V' o' K' k'
    let T : Value := .list #[ints outer, .int on, branchValue l c f hi, branchValue l' c' f' hi']
    cases h21
    have h22 : some e22 = some [D, X, P, Q, T, .int n, .int on.natAbs, .int 0, .int 0, .int 0, .int 0, .int 0] := by
      rw [← h22]
      by_cases hneg : on < 0
      · have e : (on.natAbs : Int) = -on := by omega
        rw [e]
        simp [Stmt.exec, Expr.eval, op_lt, hneg, op_mul, op_add, update, Value.put, noPath, components.split, List.replicate, op_get, get1, D, X, P, Q, T, impliedValue]
      · have e : (on.natAbs : Int) = on := by omega
        rw [e]
        simp [Stmt.exec, Expr.eval, op_lt, hneg, update, Value.put, noPath, components.split, List.replicate, op_get, get1, D, X, P, Q, T, impliedValue]
    cases h22
    obtain ⟨hq, rfl⟩ := require_some h23
    obtain ⟨hq, hO⟩ := and_true hq
    obtain ⟨h7', h8'⟩ := and_true hq
    cases Int.ofNat.inj (same_int (a := S) (b := S') h7' rfl rfl)
    cases Int.ofNat.inj (same_int (a := O) (b := O') h8' rfl rfl)
    have hO : O.testBit on.natAbs = true := by
      obtain ⟨y, h5, h6⟩ := op1_some hO
      have hand : Expr.eval components.split.calls [D, X, P, Q, T, .int n, .int on.natAbs, .int 0, .int 0, .int 0, .int 0, .int 0]
          (.op2 .and (.op2 .get (.var 2) (.const (.int 2))) (.op1 .bit (.var 6))) = some (.int (O &&& 2 ^ on.natAbs : Nat)) :=
        (eval_op2 rfl ((eval_op1 rfl).trans (op_bit _))).trans (op_meet O _)
      have h5 := (eval_op2 hand rfl).symm.trans h5
      rw [op_eq] at h5
      cases h5
      cases hO : O.testBit on.natAbs
      · rw [(and_bit O _).mpr hO] at h6; cases h6
      · rfl
    obtain ⟨hr1, rfl⟩ := require_some h3
    obtain ⟨hr2, rfl⟩ := require_some h4
    obtain ⟨a, a1, a2⟩ := check_some rfl rfl hr1 rfl rfl rfl rfl rfl rfl rfl
    obtain ⟨b, b1, b2⟩ := check_some (s := ints [-on]) rfl rfl hr2 rfl rfl
      (by simp [Expr.eval, op_get, get1, op_mul, op_add, op_push, ints, T]) rfl rfl rfl rfl
    cases h5
    obtain ⟨va, u, rfl, hon⟩ := any_some (n := l.length) (s := 7) (i := 8)
      (E := fun v w => [D, X, P, Q, T, .int n, .int on.natAbs, v, w, .int 0, .int 0, .int 0]) places h6 (by ev [T, branchValue])
    cases h7
    obtain ⟨vb, u, rfl, hoff⟩ := any_some (n := l'.length) (s := 9) (i := 8)
      (E := fun v w => [D, X, P, Q, T, .int n, .int on.natAbs, va, w, v, .int 0, .int 0]) places h8 (by ev [T, branchValue])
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
    obtain ⟨x, hx, rfl⟩ := set_some h10
    obtain ⟨y, hy, rfl⟩ := set_some h11
    have hx := (eval_call (run := components.extendBy.call) rfl rfl).symm.trans hx
    have hy := (eval_call (run := components.extendBy.call) rfl rfl).symm.trans hy
    obtain ⟨V1, K1, k1, rfl, hu1, hl1, hz⟩ := arm (start := [on]) hd hf hoc ho hSO hp a1 a2 hx
    obtain ⟨V2, K2, k2, rfl, hu2, hl2, -⟩ := arm (start := [-on]) hd hf hoc ho' hSO hp' b1 b2 hy
    obtain ⟨hv, rfl⟩ := require_some h12
    obtain ⟨z, h1, h2⟩ := eq_true hv
    cases h1
    cases Int.ofNat.inj (Value.int.inj (Option.some.inj h2))
    have h0 := hz on hon
    refine ⟨n, _, S, O, V1, outer, K1 &&& K2, k1 + k2, hc, hs, hSO, ⟨hu1.split hu2 fun σ hσ => ?_, hl1.split hl2 h0 hon hoff hO⟩, ?_⟩
    · cases e : lit σ on
      · exact .inr ⟨hσ, by simp [lit_neg h0, e]⟩
      · exact .inl ⟨hσ, by simp [e]⟩
    · refine Option.some.inj (hr.symm.trans ?_)
      simp [components.split, Expr.eval, fields, extendedValue, op_get, get0, get1, get2, get3, get4, op_push, op_meet, op_add, T, X, P]
      rfl

include hF hN in
theorem unsat_ok : Keeps C components.unsat components.unsat.call := by
  intro args v ha h
  refine (counted_iff hN).mpr ?_
  obtain ⟨x, i, q, rfl, hx, -, hq⟩ := promised3 ha
  · skip
    obtain ⟨n, cs, ds, hc, hd, hf, rfl⟩ := (implied_iff hF).mp hx
    obtain ⟨n1, cs1, vs, rfl⟩ := problem_ok.mp hq
    obtain ⟨env, h, hr⟩ := call_some h
    obtain ⟨hq, rfl⟩ := require_some h
    obtain ⟨hq, h3⟩ := and_true hq
    obtain ⟨h4, h5⟩ := and_true hq
    obtain ⟨e, rfl⟩ := same_cnf (n := n) (cs := cs) h4 rfl rfl
    cases e
    have hv : Vars n vs := by
      obtain ⟨y, h6, -⟩ := op1_some h5
      obtain ⟨a, b, ha, -, -⟩ := op2_some h6
      exact (setOf_some ((eval_call (run := components.setOf.call) rfl (vs := [.int n, ints vs]) rfl).symm.trans ha)).1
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
    refine ⟨n, cs1, vs, hc, hv, ?_⟩
    have : projected n cs1 (setN vs) = 0 := by simp [projected, extB, no]
    rw [this]
    exact (Option.some.inj hr).symm

include hD in
theorem same_ok : Keeps C components.same components.same.call := by
  intro args v ha h
  refine (determined_iff hD).mpr ?_
  match args, ha with
  | [x, y], ha =>
    obtain ⟨n, cs, rfl⟩ := cnf_ok.mp ha.1
    obtain ⟨S, rfl⟩ := ha.2.1
    obtain ⟨env, h, hr⟩ := call_some h
    obtain ⟨hq, rfl⟩ := require_some h
    obtain ⟨h1, h2⟩ := and_true hq
    rw [eval_call (run := cnf.wellFormed.call) rfl (vs := [cnfValue n cs]) rfl, wellFormed_run] at h1
    obtain ⟨n, rfl, hc⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj h1))
    obtain ⟨S, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h2)
    exact ⟨n, cs, S, S, hc, Nat.and_self S, fun _ _ _ _ h => h, (Option.some.inj hr).symm⟩

include hP hD hN in
theorem whole_ok : Keeps C components.whole components.whole.call := by
  intro args v ha h
  refine (counted_iff hN).mpr ?_
  obtain ⟨x, y, z, rfl, hx, hy, hz⟩ := promised3 ha
  · skip
    obtain ⟨n, cs, S, O, V, o, K, k, hc, ho, hSO, hp, rfl⟩ := (component_iff hP).mp hx
    obtain ⟨n1, cs1, S1, O1, -, -, hdet, rfl⟩ := (determined_iff hD).mp hy
    obtain ⟨n2, cs2, vs, rfl⟩ := problem_ok.mp hz
    obtain ⟨env, h, hr⟩ := call_some h
    obtain ⟨e1, h1, h⟩ := seq_some h
    obtain ⟨e0, h0, h⟩ := seq_some h
    obtain ⟨e2, h2, h3⟩ := seq_some h
    cases h1
    obtain ⟨hq, rfl⟩ := require_some h0
    obtain ⟨hq, q5⟩ := and_true hq
    obtain ⟨hq, q4⟩ := and_true hq
    obtain ⟨hq, q3⟩ := and_true hq
    obtain ⟨q1, q2⟩ := and_true hq
    obtain ⟨rfl, rfl⟩ := same_cnf (n := n2) (cs := cs2) q1 rfl rfl
    obtain ⟨e, rfl⟩ := same_cnf (n := n1) (cs := cs1) q2 rfl rfl
    cases Int.ofNat.inj e
    cases Int.ofNat.inj (same_int (a := S1) (b := S) q4 rfl rfl)
    cases Int.ofNat.inj (same_int (a := O1) (b := O) q5 rfl rfl)
    obtain ⟨z, h1, h4⟩ := eq_true q3
    cases h4
    obtain ⟨hv, e⟩ := setOf_some ((eval_call (run := components.setOf.call) rfl (vs := [.int n, ints vs]) rfl).symm.trans h1)
    cases Int.ofNat.inj (Value.int.inj e)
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
    let P : Value := componentValue n cs (setN vs) O V [] K k
    let D : Value := .list #[cnfValue n cs, .int (setN vs), .int O]
    let Q : Value := problemValue n cs vs
    have hK : (∃ w, env = [P, D, Q, cnfValue n cs, w]) ∧
        ∀ i c, cs[i]? = some c → K.testBit i = true ∨ ∀ σ, clause σ c = true := by
      rcases ite_some h3 with ⟨-, h3⟩ | ⟨h1, h3⟩
      · have := loop_inv (n := cs.length) (fun i e => (∃ w, e = [P, D, Q, cnfValue n cs, w]) ∧
            ∀ j, j < i → ∀ c, cs[j]? = some c → K.testBit j = true ∨ ∀ σ, clause σ c = true)
          h3 (by ev [components.whole, List.replicate]) ⟨⟨_, rfl⟩, fun j h => absurd h (Nat.not_lt_zero j)⟩ (by
            rintro i e e' hi ⟨⟨w, rfl⟩, ih⟩ h
            have hand : Expr.eval components.whole.calls [P, D, Q, cnfValue n cs, .int i]
                (.op2 .and (.op2 .get (.var 0) (.const (.int 5))) (.op1 .bit (.var 4))) = some (.int (K &&& 2 ^ i : Nat)) :=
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
            ((eval_op1 (x := .int cs.length) (by ev [components.whole, List.replicate])).trans hb) rfl).trans rfl)).symm.trans h1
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
    refine ⟨n, cs, vs, hc, hv, ?_⟩
    have hext (b) : extB cs n (setN vs) [] b = true ↔ ∃ r ∈ table n, cnf (ofRow r) cs = true ∧ cut n (setN vs) (ofRow r) = b := by
      simp [extB, clause]
    rw [show projected n cs (setN vs) = k from root_count hc hext hV hK hdet hp]
    exact (Option.some.inj hr).symm

theorem formula_ok : Keeps C components.formula components.formula.call := by
  intro args v ha h
  match args, ha with
  | [x], ha =>
    obtain ⟨n, cs, vs, rfl⟩ := problem_ok.mp ha.1
    cases h
    exact cnf_ok.mpr ⟨_, _, rfl⟩

theorem admitted : components.lib.Admitted := by
  intro i f run hf hr hc
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 27 | 28 | 29 | 30
  | 31 | 35 | 36 | 37 | 38 | 39 | 44 => cases hf; cases hc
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
  | _ + 47 => cases hf

end Cert.Components
