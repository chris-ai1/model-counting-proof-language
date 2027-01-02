import Tables.Proof.Ok
import ProofKit.Frame
/-
The proof of `tables.lib`: every function keeps the invariants. Those of `arjun.lib` are not proven again.
-/
namespace Cert.Tables
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Arjun

set_option linter.unusedSimpArgs false

/-! The functions that the others use -/

theorem placed_some {U c ats : List Int} (h : tables.placed.call [ints U, ints c, ints ats] = some (.bool true)) :
    ∃ ps : List Nat, ats = nats ps ∧ ps.length = c.length ∧ ∀ t (ht : t < c.length), U[ps.getD t 0]? = some (c[t].natAbs : Int) := by
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h2⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  obtain ⟨v, w, rfl, hv⟩ := all_some (n := c.length) (E := fun v w => [ints U, ints c, ints ats, v, w]) (s := 3) (i := 4) places h2 (by ev [])
  have hv' : v = .bool true := by simpa [tables.placed, Expr.eval] using hr
  obtain ⟨hx', hall⟩ := hv hv'
  subst hx'
  have hlen : ats.length = c.length := by ev_at hx []; omega
  have key : ∀ t (h1 : t < c.length) (h2 : t < ats.length), ∃ m : Nat, ats[t] = m ∧ U[m]? = some (c[t].natAbs : Int) := by
    intro t h1 h2
    have hz := hall t h1
    obtain ⟨z, hz1, hz2⟩ := eq_true hz
    rw [eval_call (show tables.placed.calls[49]? = some arjun.variable.call from rfl) (vs := [.int c[t]]) (by ev [get_ints h1]),
      variable_run] at hz2
    cases hz2
    obtain ⟨a, b, ha, hb, hg⟩ := op2_some hz1
    cases ha
    rw [eval_op2 (x := ints ats) (y := .int t) rfl rfl, get_ints h2] at hb
    cases hb
    obtain ⟨m, hm, l, hl, e⟩ := ints_get hg
    cases e
    exact ⟨m, Value.int.inj hm, hl⟩
  refine ⟨ats.map Int.toNat, ?_, by simp [hlen], fun t ht => ?_⟩
  · rw [nats, List.map_map]
    refine (List.map_id ats).symm.trans (List.map_congr_left fun m hm => ?_)
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hm
    obtain ⟨m, e, -⟩ := key t (by omega) ht
    rw [e]; rfl
  · obtain ⟨m, e, hm⟩ := key t ht (by omega)
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show t < ats.length by omega), e] using hm

theorem nats_get {ps : List Nat} {k : Nat} (h : k < ps.length) : Op2.eval .get (ints (nats ps)) (.int k) = some (.int (ps.getD k 0 : Nat)) := by
  rw [get_ints (by simpa [nats] using h)]
  simp [nats, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem clauseTrue_run (c : List Int) {ps : List Nat} (hl : ps.length = c.length) (j : Nat) :
    tables.clauseTrue.call [ints c, ints (nats ps), .int j] = some (.bool (trueAt c ps j)) := by
  refine (any_loop (List.range c.length) (fun t => decide (j.testBit (ps.getD t 0) = decide (0 < c.getD t 0)))
    (E := fun a w => [ints c, ints (nats ps), .int j, a, w]) (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run rfl h) rfl
  · exact places
  · ev []
  · intro k h b
    have h : k < c.length := by simpa using h
    ev [get_ints h, nats_get (ps := ps) (k := k) (by omega), show tables.clauseTrue.calls[9]? = some components.has.call from rfl, has_run,
      List.getD_eq_getElem?_getD (l := c), List.getElem?_eq_getElem h]

theorem narrow_run (j : Nat) (ps : List Nat) : tables.narrow.call [.int j, ints (nats ps)] = some (.int (pickN j ps)) := by
  refine (fold_loop (List.range ps.length) (fun i p => i + (if j.testBit (ps.getD p 0) then 1 else 0) * 2 ^ p) (fun i : Nat => Value.int i)
    (E := fun a w => [.int j, ints (nats ps), a, w]) (b := 0) (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run rfl h) rfl
  · exact places
  · ev [nats]
  · intro k h b
    have h : k < ps.length := by simpa using h
    ev [nats_get h, show tables.narrow.calls[9]? = some components.has.call from rfl, has_run,
      show tables.narrow.calls[78]? = some tables.truth.call from rfl, truth_run]
    by_cases hb : j.testBit (ps[k]?.getD 0) = true <;> simp [hb]

theorem widen_run (j k : Nat) (b : Bool) : tables.widen.call [.int j, .int k, .int (if b then 1 else 0)] = some (.int (ins j k b)) := by
  unfold tables.widen.call Fn.run tables.widen
  have e1 : (2 : Int) ^ k + -1 = ((2 ^ k - 1 : Nat) : Int) := by
    have := Nat.two_pow_pos k
    have : ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := by simp
    omega
  ev [Stmt.exec, List.replicate, update, Value.put, e1, Nat.and_two_pow_sub_one_eq_mod]
  have := Nat.mod_le j (2 ^ k)
  cases b <;> simp [ins, Int.natCast_sub this, Int.natCast_emod, Int.sub_eq_add_neg]

theorem erase_eq (vs : List Int) {k : Nat} (hk : k < vs.length) :
    vs.eraseIdx k = (List.range k).map (fun p => vs.getD p 0) ++ (List.range (vs.length - k - 1)).map (fun p => vs.getD (k + 1 + p) 0) := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_eraseIdx]
  by_cases hi : i < k
  · rw [ifp hi, List.getElem?_append_left (by simpa using hi)]
    simp [hi, List.getElem?_eq_getElem (show i < vs.length by omega)]
  · rw [ifn hi, List.getElem?_append_right (by simp; omega)]
    simp only [List.length_map, List.length_range, List.getElem?_map]
    by_cases h2 : i + 1 < vs.length
    · rw [List.getElem?_eq_getElem h2, List.getElem?_range (by omega)]
      simp [List.getD_eq_getElem?_getD, show k + 1 + (i - k) = i + 1 by omega, List.getElem?_eq_getElem h2]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
      rfl

theorem without_run {vs : List Int} {k : Nat} (hk : k < vs.length) : tables.without.call [ints vs, .int k] = some (ints (vs.eraseIdx k)) := by
  obtain ⟨w1, h1⟩ := push_loop (C := tables.without.calls) (List.range k) (fun p => Value.int (vs.getD p 0))
    (E := fun a w => [ints vs, .int k, a, w, .int 0]) (s := 2) (i := 3) (bound := .var 1)
    (e := .op2 .get (.var 0) (.var 3)) (w := .int 0) places (by ev []) (fun p hp a => by
      have hp : p < k := by simpa using hp
      ev [get_ints (show p < vs.length by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show p < vs.length by omega)])
  obtain ⟨w2, h2⟩ := push_loop (C := tables.without.calls) (List.range (vs.length - k - 1)) (fun p => Value.int (vs.getD (k + 1 + p) 0))
    (E := fun a w => [ints vs, .int k, .list ((List.range k).map fun p => Value.int (vs.getD p 0)).toArray, w, a]) (s := 4) (i := 3)
    (bound := .op2 .add (.op2 .add (.op1 .len (.var 0)) (.op2 .mul (.const (.int (-1))) (.var 1))) (.op2 .mul (.const (.int (-1))) (.const (.int 1))))
    (e := .op2 .get (.var 0) (.op2 .add (.op2 .add (.var 1) (.const (.int 1))) (.var 3))) (w := w1) places (by ev []; omega) (fun p hp a => by
      have hp : p < vs.length - k - 1 := by simpa using hp
      have hg := get_ints (c := vs) (show k + 1 + p < vs.length by omega)
      push_cast at hg
      ev [hg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k + 1 + p < vs.length by omega)])
  refine call_run (seq_run rfl (seq_run h1 (seq_run rfl h2))) ?_
  rw [erase_eq vs hk]
  ev [tables.without, ints, List.map_append, List.map_map]
  rfl

/-! The functions that return a table or a component -/

theorem get5 (a : Array Value) : Value.get a 5 = a[5]? := rfl
theorem get6 (a : Array Value) : Value.get a 6 = a[6]? := rfl

theorem ints_nats {α} (xs : List α) (f : α → Nat) : Value.list (xs.map fun j => Value.int (f j : Nat)).toArray = ints (nats (xs.map f)) := by
  simp [ints, nats, List.map_map, Function.comp_def]

variable {C : Calls} (hF : C[8]? = some components.Implied.invariant.call) (hP : C[20]? = some components.Component.invariant.call)
  (hT : C[77]? = some tables.Table.invariant.call)

include hF hT in
theorem leaf_keeps : Keeps C tables.leaf tables.leaf.call := by
  intro args v ha h
  refine (table_iff hT).mpr ?_
  match args, ha with
  | [D, s, o, i, U, a], ha =>
    obtain ⟨hD, ⟨S, rfl⟩, ⟨O, rfl⟩, ⟨i, rfl⟩, hU, hA, -⟩ := ha
    obtain ⟨n, cs, ds, hc, -, -, rfl⟩ := (implied_iff hF).mp hD
    obtain ⟨U, rfl⟩ := (ints_ok _).mp hU
    obtain ⟨ats, rfl⟩ := (ints_ok _).mp hA
    obtain ⟨env, h, hr⟩ := call_some h
    have h : Stmt.exec tables.leaf.calls [.list #[cnfValue n cs, cls ds], .int S, .int O, .int i, ints U, ints ats, .int 0, .int 0, .int 0, .int 0]
      tables.leaf.body = some env := h
    obtain ⟨e1, h1, h⟩ := seq_some h
    obtain ⟨x, hx, he⟩ := set_some h1
    obtain rfl : x = cnfValue n cs := Option.some.inj (hx.symm.trans (by ev []))
    obtain rfl : e1 = [.list #[cnfValue n cs, cls ds], .int S, .int O, .int i, ints U, ints ats, cnfValue n cs, .int 0, .int 0, .int 0] := he
    obtain ⟨e2, h1, h⟩ := seq_some h
    obtain ⟨y, hy, he⟩ := set_some h1
    obtain ⟨a, b, ha, hb, hg⟩ := op2_some hy
    obtain rfl : a = cls cs := Option.some.inj (ha.symm.trans (by ev [cnfValue]))
    obtain rfl : b = .int i := Option.some.inj (hb.symm.trans (by ev []))
    obtain ⟨i, hi, c, hc', rfl⟩ := cls_get hg
    cases hi
    obtain rfl : e2 = [.list #[cnfValue n cs, cls ds], .int S, .int O, .int i, ints U, ints ats, cnfValue n cs, ints c, .int 0, .int 0] := he
    obtain ⟨_, h1, h⟩ := seq_some h
    obtain ⟨hq, rfl⟩ := require_some h1
    obtain ⟨hq, h3⟩ := and_true hq
    obtain ⟨h1, h2⟩ := and_true hq
    obtain ⟨S, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h1)
    obtain ⟨O, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h2)
    have hSO := subset_some h3 rfl rfl
    obtain ⟨_, h1, h⟩ := seq_some h
    obtain ⟨hq, rfl⟩ := require_some h1
    obtain ⟨h1, h2⟩ := and_true hq
    rw [eval_call (show tables.leaf.calls[76]? = some tables.ascending.call from rfl) (vs := [.int n, ints U]) (by ev [cnfValue]),
      ascending_run] at h1
    have hU := ascB_iff.mp (Value.bool.inj (Option.some.inj h1))
    rw [eval_call (show tables.leaf.calls[79]? = some tables.placed.call from rfl) (vs := [ints U, ints c, ints ats]) (by ev [])] at h2
    obtain ⟨ps, rfl, hl, hat⟩ := placed_some h2
    obtain ⟨e3, h1, h⟩ := seq_some h
    obtain ⟨z, hz, he⟩ := set_some h1
    cases hz
    obtain rfl : e3 = [.list #[cnfValue n cs, cls ds], .int S, .int O, .int i, ints U, ints (nats ps), cnfValue n cs, ints c, .list #[], .int 0] := he
    obtain ⟨w, hw⟩ := push_loop (C := tables.leaf.calls) (List.range (2 ^ U.length))
      (fun j => Value.int ((if trueAt c ps j then 1 else 0 : Nat) : Int))
      (E := fun a w => [.list #[cnfValue n cs, cls ds], .int S, .int O, .int i, ints U, ints (nats ps), cnfValue n cs, ints c, a, w])
      (s := 8) (i := 9) (bound := .op1 .bit (.op1 .len (.var 4)))
      (e := .call 78 (.op2 .push (.const (.list #[])) (.call 80 (.op2 .push (.op2 .push (.op2 .push (.const (.list #[])) (.var 7)) (.var 5)) (.var 9)))))
      (w := .int 0) places (by ev []) (fun k hk a => by
        ev [show tables.leaf.calls[80]? = some tables.clauseTrue.call from rfl, clauseTrue_run c hl,
          show tables.leaf.calls[78]? = some tables.truth.call from rfl, truth_run]
        split <;> rfl)
    cases h.symm.trans hw
    rw [ints_nats] at hr
    refine ⟨n, cs, S, O, setN U, U, 2 ^ i, _, hc, hSO, hU, leaf_ok hc' (hc c (List.mem_of_getElem? hc')) hU hat, ?_⟩
    refine Option.some.inj (hr.symm.trans ?_)
    ev [tables.leaf, show tables.leaf.calls[16]? = some components.setOf.call from rfl, setOf_run hU.vars, tableValue, cnfValue]


include hT in
theorem join_keeps : Keeps C tables.join tables.join.call := by
  intro args v ha h
  refine (table_iff hT).mpr ?_
  obtain ⟨x, y, U, ax, ay, rfl, hx, hy, hU, hax, hay⟩ := promised5 ha
  obtain ⟨n, cs, S, O, V, Ux, K, xs, hc, hSO, hUx, htx, rfl⟩ := (table_iff hT).mp hx
  obtain ⟨n', cs', S', O', W, Uy, K', ys, -, -, hUy, hty, rfl⟩ := (table_iff hT).mp hy
  obtain ⟨U, rfl⟩ := (ints_ok _).mp hU
  obtain ⟨ax, rfl⟩ := (ints_ok _).mp hax
  obtain ⟨ay, rfl⟩ := (ints_ok _).mp hay
  obtain ⟨env, h, hr⟩ := call_some h
  have h : Stmt.exec tables.join.calls [tableValue n cs S O V Ux K (nats xs), tableValue n' cs' S' O' W Uy K' (nats ys), ints U, ints ax, ints ay,
    .int 0, .int 0, .int 0, .int 0, .int 0] tables.join.body = some env := h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, he⟩ := set_some h1
  obtain rfl : z = .int n := Option.some.inj (hz.symm.trans (by ev [tableValue, cnfValue]))
  obtain rfl : e1 = [tableValue n cs S O V Ux K (nats xs), tableValue n' cs' S' O' W Uy K' (nats ys), ints U, ints ax, ints ay,
    .int n, .int 0, .int 0, .int 0, .int 0] := he
  obtain ⟨e0, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  obtain ⟨hq, h3⟩ := and_true hq
  obtain ⟨h1, h2⟩ := and_true hq
  obtain ⟨e, e'⟩ := same_cnf (n := n) (cs := cs) (m := n') (ds := cs') h1 (by ev [tableValue]) (by ev [tableValue])
  have e' := e'.symm
  subst e'
  have e := (Int.ofNat.inj e).symm
  subst e
  have e : S = S' := Int.ofNat.inj (same_int (a := S) (b := S') h2 (by ev [tableValue]) (by ev [tableValue]))
  subst e
  have e : O = O' := Int.ofNat.inj (same_int (a := O) (b := O') h3 (by ev [tableValue]) (by ev [tableValue]))
  subst e
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, he⟩ := set_some h1
  rw [eval_call (show tables.join.calls[16]? = some components.setOf.call from rfl) (vs := [.int n, ints Ux]) (by ev [tableValue]),
    setOf_run hUx.vars] at hz
  cases hz
  obtain rfl : e1 = [tableValue n cs S O V Ux K (nats xs), tableValue n cs S O W Uy K' (nats ys), ints U, ints ax, ints ay, .int n, .int (setN Ux), .int 0, .int 0, .int 0] := he
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, he⟩ := set_some h1
  rw [eval_call (show tables.join.calls[16]? = some components.setOf.call from rfl) (vs := [.int n, ints Uy]) (by ev [tableValue]),
    setOf_run hUy.vars] at hz
  cases hz
  obtain rfl : e1 = [tableValue n cs S O V Ux K (nats xs), tableValue n cs S O W Uy K' (nats ys), ints U, ints ax, ints ay, .int n, .int (setN Ux), .int (setN Uy), .int 0, .int 0] := he
  obtain ⟨e0, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  have hcom : V &&& W &&& (setN Ux &&& setN Uy) = V &&& W := subset_some hq (by ev [tableValue]) (by ev [])
  obtain ⟨e0, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  obtain ⟨h1, h2⟩ := and_true hq
  rw [eval_call (show tables.join.calls[76]? = some tables.ascending.call from rfl) (vs := [.int n, ints U]) (by ev []), ascending_run] at h1
  have hU := ascB_iff.mp (Value.bool.inj (Option.some.inj h1))
  have hs1 := (eval_call (show tables.join.calls[16]? = some components.setOf.call from rfl) (vs := [.int n, ints U])
    (env := [tableValue n cs S O V Ux K (nats xs), tableValue n cs S O W Uy K' (nats ys), ints U, ints ax, ints ay, .int n, .int (setN Ux),
      .int (setN Uy), .int 0, .int 0]) (args := .op2 .push (.op2 .push (.const (.list #[])) (.var 5)) (.var 2)) (by ev [])).trans (setOf_run hU.vars)
  have hset : setN U = setN Ux ||| setN Uy :=
    Int.ofNat.inj (same_int (a := (setN U : Nat)) (b := (setN Ux ||| setN Uy : Nat)) h2 hs1 (by ev []))
  obtain ⟨e0, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  obtain ⟨hp1, hp2⟩ := and_true hq
  have hp1 := (eval_call (show tables.join.calls[79]? = some tables.placed.call from rfl) (vs := [ints U, ints Ux, ints ax])
    (by ev [tableValue])).symm.trans hp1
  have hp2 := (eval_call (show tables.join.calls[79]? = some tables.placed.call from rfl) (vs := [ints U, ints Uy, ints ay])
    (by ev [tableValue])).symm.trans hp2
  obtain ⟨px, rfl, hlx, hpx⟩ := placed_some hp1
  obtain ⟨py, rfl, hly, hpy⟩ := placed_some hp2
  have hpx : ∀ p (h : p < Ux.length), U[px.getD p 0]? = some Ux[p] := fun p h => by
    have := hUx.pos p h
    rw [hpx p h]; congr 1; omega
  have hpy : ∀ p (h : p < Uy.length), U[py.getD p 0]? = some Uy[p] := fun p h => by
    have := hUy.pos p h
    rw [hpy p h]; congr 1; omega
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, he⟩ := set_some h1
  cases hz
  obtain rfl : e1 = [tableValue n cs S O V Ux K (nats xs), tableValue n cs S O W Uy K' (nats ys), ints U, ints (nats px), ints (nats py), .int n, .int (setN Ux), .int (setN Uy), .list #[], .int 0] := he
  obtain ⟨w, hw⟩ := push_loop (C := tables.join.calls) (List.range (2 ^ U.length))
    (fun j => Value.int ((xs.getD (pickN j px) 0 * ys.getD (pickN j py) 0 : Nat) : Int))
    (E := fun a w => [tableValue n cs S O V Ux K (nats xs), tableValue n cs S O W Uy K' (nats ys), ints U, ints (nats px), ints (nats py), .int n, .int (setN Ux), .int (setN Uy), a, w])
    (s := 8) (i := 9) (bound := .op1 .bit (.op1 .len (.var 2)))
    (e := .op2 .mul (.op2 .get (.op2 .get (.var 0) (.const (.int 6))) (.call 82 (.op2 .push (.op2 .push (.const (.list #[])) (.var 9)) (.var 3)))) (.op2 .get (.op2 .get (.var 1) (.const (.int 6))) (.call 82 (.op2 .push (.op2 .push (.const (.list #[])) (.var 9)) (.var 4)))))
    (w := .int 0) places (by ev []) (fun j hj a => by
      have h0 : pickN j px < xs.length := by rw [htx.size, ← hlx]; exact pickN_lt j px
      have h1 : pickN j py < ys.length := by rw [hty.size, ← hly]; exact pickN_lt j py
      ev [show tables.join.calls[82]? = some tables.narrow.call from rfl, narrow_run, tableValue, get6, nats_get (ps := xs) h0, nats_get (ps := ys) h1])
  cases h.symm.trans hw
  rw [ints_nats] at hr
  refine ⟨n, cs, S, O, V ||| W, U, K ||| K', _, hc, hSO, hU, join_ok htx hty hUx hUy hU hset hcom hlx hpx hly hpy, ?_⟩
  refine Option.some.inj (hr.symm.trans ?_)
  ev [tables.join, tableValue, get5]

include hT in
theorem sumOut_keeps : Keeps C tables.sumOut tables.sumOut.call := by
  intro args v ha h
  refine (table_iff hT).mpr ?_
  match args, ha with
  | [x, k], ha =>
    obtain ⟨hx, ⟨k, rfl⟩, -⟩ := ha
    obtain ⟨n, cs, S, O, V, U, K, xs, hc, hSO, hU, ht, rfl⟩ := (table_iff hT).mp hx
    obtain ⟨env, h, hr⟩ := call_some h
    have h : Stmt.exec tables.sumOut.calls [tableValue n cs S O V U K (nats xs), .int k, .int 0, .int 0, .int 0] tables.sumOut.body = some env := h
    obtain ⟨e0, h1, h⟩ := seq_some h
    obtain ⟨hq, rfl⟩ := require_some h1
    obtain ⟨hq, h3⟩ := and_true hq
    obtain ⟨h1, h2⟩ := and_true hq
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h1)
    have hk : k < U.length := by ev_at h2 [tableValue]; omega
    have hpos := hU.pos k hk
    rw [eval_call (show tables.sumOut.calls[9]? = some components.has.call from rfl) (vs := [.int O, .int (U[k].natAbs : Nat)])
      (by ev [tableValue, get_ints hk]; omega), has_run] at h3
    have hO : O.testBit U[k].natAbs = true := Value.bool.inj (Option.some.inj h3)
    obtain ⟨e1, h1, h⟩ := seq_some h
    obtain ⟨z, hz, he⟩ := set_some h1
    rw [eval_call (show tables.sumOut.calls[85]? = some tables.without.call from rfl) (vs := [ints U, .int k]) (by ev [tableValue]),
      without_run hk] at hz
    cases hz
    obtain rfl : e1 = [tableValue n cs S O V U K (nats xs), .int k, ints (U.eraseIdx k), .int 0, .int 0] := he
    obtain ⟨e2, h1, h⟩ := seq_some h
    obtain ⟨z, hz, he⟩ := set_some h1
    cases hz
    obtain rfl : e2 = [tableValue n cs S O V U K (nats xs), .int k, ints (U.eraseIdx k), .list #[], .int 0] := he
    obtain ⟨w, hw⟩ := push_loop (C := tables.sumOut.calls) (List.range (2 ^ (U.eraseIdx k).length))
      (fun j => Value.int ((xs.getD (ins j k false) 0 + xs.getD (ins j k true) 0 : Nat) : Int))
      (E := fun a w => [tableValue n cs S O V U K (nats xs), .int k, ints (U.eraseIdx k), a, w])
      (s := 3) (i := 4) (bound := .op1 .bit (.op1 .len (.var 2)))
      (e := (.op2 .add (.op2 .get (.op2 .get (.var 0) (.const (.int 6))) (.call 84 (.op2 .push (.op2 .push (.op2 .push (.const (.list #[])) (.var 4)) (.var 1)) (.const (.int 0))))) (.op2 .get (.op2 .get (.var 0) (.const (.int 6))) (.call 84 (.op2 .push (.op2 .push (.op2 .push (.const (.list #[])) (.var 4)) (.var 1)) (.const (.int 1)))))))
      (w := .int 0) places (by ev []) (fun j hj a => by
        have hj : j < 2 ^ (U.eraseIdx k).length := by simpa using hj
        have h0 := ins_inside hk ht.size hj false
        have h1 := ins_inside hk ht.size hj true
        have w0 : tables.widen.call [.int j, .int k, .int 0] = some (.int (ins j k false)) := widen_run j k false
        have w1 : tables.widen.call [.int j, .int k, .int 1] = some (.int (ins j k true)) := widen_run j k true
        ev [show tables.sumOut.calls[84]? = some tables.widen.call from rfl, w0, w1, tableValue, get6, nats_get (ps := xs) h0, nats_get (ps := xs) h1])
    cases h.symm.trans hw
    rw [ints_nats] at hr
    refine ⟨n, cs, S, O, V, U.eraseIdx k, K, _, hc, hSO, hU.erase k, sum_ok ht hU hk hO, ?_⟩
    refine Option.some.inj (hr.symm.trans ?_)
    ev [tables.sumOut, tableValue, get5]

include hT in
theorem anyOut_keeps : Keeps C tables.anyOut tables.anyOut.call := by
  intro args v ha h
  refine (table_iff hT).mpr ?_
  match args, ha with
  | [x, k], ha =>
    obtain ⟨hx, ⟨k, rfl⟩, -⟩ := ha
    obtain ⟨n, cs, S, O, V, U, K, xs, hc, hSO, hU, ht, rfl⟩ := (table_iff hT).mp hx
    obtain ⟨env, h, hr⟩ := call_some h
    have h : Stmt.exec tables.anyOut.calls [tableValue n cs S O V U K (nats xs), .int k, .int 0, .int 0, .int 0] tables.anyOut.body = some env := h
    obtain ⟨e0, h1, h⟩ := seq_some h
    obtain ⟨hq, rfl⟩ := require_some h1
    obtain ⟨hq, h3⟩ := and_true hq
    obtain ⟨h1, h2⟩ := and_true hq
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h1)
    have hk : k < U.length := by ev_at h2 [tableValue]; omega
    have hpos := hU.pos k hk
    have h3 := not_true h3
    rw [eval_call (show tables.anyOut.calls[9]? = some components.has.call from rfl) (vs := [.int S, .int (U[k].natAbs : Nat)])
      (by ev [tableValue, get_ints hk]; omega), has_run] at h3
    have hS : S.testBit U[k].natAbs = false := Value.bool.inj (Option.some.inj h3)
    obtain ⟨e0, h1, h⟩ := seq_some h
    obtain ⟨hq, rfl⟩ := require_some h1
    have hin : V &&& S &&& setN U = V &&& S := subset_some hq (S := V &&& S) (O := setN U) (by ev [tableValue])
      ((eval_call (show tables.anyOut.calls[16]? = some components.setOf.call from rfl) (vs := [.int n, ints U]) (by ev [tableValue, cnfValue])).trans
        (setOf_run hU.vars))
    obtain ⟨e1, h1, h⟩ := seq_some h
    obtain ⟨z, hz, he⟩ := set_some h1
    rw [eval_call (show tables.anyOut.calls[85]? = some tables.without.call from rfl) (vs := [ints U, .int k]) (by ev [tableValue]),
      without_run hk] at hz
    cases hz
    obtain rfl : e1 = [tableValue n cs S O V U K (nats xs), .int k, ints (U.eraseIdx k), .int 0, .int 0] := he
    obtain ⟨e2, h1, h⟩ := seq_some h
    obtain ⟨z, hz, he⟩ := set_some h1
    cases hz
    obtain rfl : e2 = [tableValue n cs S O V U K (nats xs), .int k, ints (U.eraseIdx k), .list #[], .int 0] := he
    obtain ⟨w, hw⟩ := push_loop (C := tables.anyOut.calls) (List.range (2 ^ (U.eraseIdx k).length))
      (fun j => Value.int ((if 0 < xs.getD (ins j k false) 0 + xs.getD (ins j k true) 0 then 1 else 0 : Nat) : Int))
      (E := fun a w => [tableValue n cs S O V U K (nats xs), .int k, ints (U.eraseIdx k), a, w])
      (s := 3) (i := 4) (bound := .op1 .bit (.op1 .len (.var 2)))
      (e := (.call 78 (.op2 .push (.const (.list #[])) (.op2 .lt (.const (.int 0)) (.op2 .add (.op2 .get (.op2 .get (.var 0) (.const (.int 6))) (.call 84 (.op2 .push (.op2 .push (.op2 .push (.const (.list #[])) (.var 4)) (.var 1)) (.const (.int 0))))) (.op2 .get (.op2 .get (.var 0) (.const (.int 6))) (.call 84 (.op2 .push (.op2 .push (.op2 .push (.const (.list #[])) (.var 4)) (.var 1)) (.const (.int 1))))))))))
      (w := .int 0) places (by ev []) (fun j hj a => by
        have hj : j < 2 ^ (U.eraseIdx k).length := by simpa using hj
        have h0 := ins_inside hk ht.size hj false
        have h1 := ins_inside hk ht.size hj true
        have w0 : tables.widen.call [.int j, .int k, .int 0] = some (.int (ins j k false)) := widen_run j k false
        have w1 : tables.widen.call [.int j, .int k, .int 1] = some (.int (ins j k true)) := widen_run j k true
        ev [show tables.anyOut.calls[84]? = some tables.widen.call from rfl, w0, w1, tableValue, get6, nats_get (ps := xs) h0, nats_get (ps := xs) h1, show tables.anyOut.calls[78]? = some tables.truth.call from rfl, truth_run]
        split <;> split <;> first | rfl | (exfalso; omega))
    cases h.symm.trans hw
    rw [ints_nats] at hr
    refine ⟨n, cs, S, O, V, U.eraseIdx k, K, _, hc, hSO, hU.erase k, any_ok ht hU hk hS hin, ?_⟩
    refine Option.some.inj (hr.symm.trans ?_)
    ev [tables.anyOut, tableValue, get5]

include hP hT in
theorem close_keeps : Keeps C tables.close tables.close.call := by
  intro args v ha h
  refine (component_iff hP).mpr ?_
  match args, ha with
  | [x], ha =>
    obtain ⟨n, cs, S, O, V, U, K, xs, hc, hSO, hU, ht, rfl⟩ := (table_iff hT).mp ha.1
    obtain ⟨env, h, hr⟩ := call_some h
    have h : Stmt.exec tables.close.calls [tableValue n cs S O V U K (nats xs)] tables.close.body = some env := h
    obtain ⟨hq, rfl⟩ := require_some h
    have hl : U = [] := by ev_at hq [tableValue]; first | exact hq | exact List.eq_nil_of_length_eq_zero (by omega)
    subst hl
    obtain ⟨k, rfl, hok⟩ := close_ok ht
    refine ⟨n, cs, S, O, V, [], K, k, hc, (fun l hl => nomatch hl), hSO, hok, ?_⟩
    refine Option.some.inj (hr.symm.trans ?_)
    ev [tables.close, tableValue, componentValue, get5, get6, nats, ints]

theorem admitted : tables.lib.Admitted := by
  intro i f run hf hr hc
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 27 | 28 | 29 | 30
  | 31 | 35 | 36 | 37 | 38 | 39 | 44 | 47 | 48 | 49 | 55 | 57 | 60 | 61 | 62 | 67 | 68 | 69 | 70 | 71 | 72 | 73 | 74 | 75 | 76 | 77 | 78
  | 79 | 80 | 82 | 84 | 85 => cases hf; cases hc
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
  | 81 => cases hf; cases hr; exact leaf_keeps rfl rfl
  | 83 => cases hf; cases hr; exact join_keeps rfl
  | 86 => cases hf; cases hr; exact sumOut_keeps rfl
  | 87 => cases hf; cases hr; exact anyOut_keeps rfl
  | 88 => cases hf; cases hr; exact close_keeps rfl rfl
  | _ + 89 => cases hf

end Cert.Tables
