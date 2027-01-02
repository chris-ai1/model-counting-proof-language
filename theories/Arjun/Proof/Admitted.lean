import Arjun.Proof.Ok
import Arjun.Proof.Flips
import ProofKit.Frame
/-
The proof of `arjun.lib`: every function keeps the invariants. Those of `components.lib` are not proven again.
-/
namespace Cert.Arjun
open Cert Cert.Count Cert.Cnf Cert.Components

set_option linter.unusedSimpArgs false

variable {C : Calls}

variable (hF : C[8]? = some components.Implied.invariant.call) (hD : C[23]? = some components.Determined.invariant.call)
  (hN : C[24]? = some components.Counted.invariant.call) (hA : C[47]? = some arjun.AtMost.invariant.call)
  (hR : C[48]? = some arjun.Reduced.invariant.call)

theorem map_take_succ {α β} (f : α → β) {xs : List α} {k : Nat} (h : k < xs.length) :
    (xs.take (k + 1)).map f = (xs.take k).map f ++ [f xs[k]] := by
  rw [List.take_succ_eq_append_getElem h, List.map_append]; rfl
theorem ints_snoc (c : List Int) (x : Int) : ints (c ++ [x]) = .list ((c.map Value.int).toArray.push (.int x)) := by simp [ints]
theorem cls_snoc (cs : List (List Int)) (c : List Int) : cls (cs ++ [c]) = .list ((cs.map ints).toArray.push (ints c)) := by simp [cls]

/-! Small functions -/

theorem variable_run (l : Int) : arjun.variable.call [.int l] = some (.int l.natAbs) := by
  unfold arjun.variable.call Fn.run arjun.variable
  by_cases h : l < 0
  · have e : (l.natAbs : Int) = -l := by omega
    rw [e]; ev [Stmt.exec, List.replicate, h, update, Value.put]
  · have e : (l.natAbs : Int) = l := by omega
    rw [e]; ev [Stmt.exec, List.replicate, h, update, Value.put]

theorem copied_run (n T : Nat) (l : Int) : arjun.copied.call [.int n, .int T, .int l] = some (.int (copy n T l)) := by
  have c9 : arjun.copied.calls[9]? = some components.has.call := rfl
  have c49 : arjun.copied.calls[49]? = some arjun.variable.call := rfl
  have run := has_run T l.natAbs
  unfold arjun.copied.call Fn.run arjun.copied copy
  cases hb : T.testBit l.natAbs
  · rw [hb] at run
    by_cases h : l < 0
    · ev [Stmt.exec, List.replicate, h, update, Value.put, c9, c49, variable_run, run]; omega
    · ev [Stmt.exec, List.replicate, h, update, Value.put, c9, c49, variable_run, run]
  · rw [hb] at run
    ev [Stmt.exec, List.replicate, update, Value.put, c9, c49, variable_run, run]

theorem onlyThese_some {c : List Int} {a b : Int} (h : arjun.onlyThese.call [ints c, .int a, .int b] = some (.bool true)) :
    ∀ l ∈ c, l = a ∨ l = b := by
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h2⟩ := seq_some h
  cases h1
  obtain ⟨v, w, rfl, hv⟩ := all_some (n := c.length) (E := fun v w => [ints c, .int a, .int b, v, w]) (s := 3) (i := 4) places h2 (by ev [])
  cases hr
  intro l hl
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
  have := (hv rfl).2 k hk
  ev_at this [get_ints hk]
  exact this

theorem vars_some {C : Calls} {args : Expr} {env : Env} {n : Int} {vs : List Int} (hc : C[16]? = some components.setOf.call)
    (h : (Expr.op1 .not (.op2 .lt (.call 16 args) (.const (.int 0)))).eval C env = some (.bool true))
    (ha : args.eval C env = some (.list ⟨[.int n, ints vs]⟩)) : Components.Vars n vs := by
  obtain ⟨y, h1, -⟩ := op1_some h
  obtain ⟨a, b, h1, -, -⟩ := op2_some h1
  exact (setOf_some ((eval_call hc ha).symm.trans h1)).1

/-! `pick` -/

theorem pick_ok : Keeps C arjun.pick arjun.pick.call := by
  intro args v ha h
  refine problem_ok.mpr ?_
  obtain ⟨x, y, z, rfl, hx, hy, hz⟩ := promised3 ha
  obtain ⟨⟨f, _, rfl, hf, g, _, e, hg, e'⟩, -⟩ := hx
  cases e; cases e'
  obtain ⟨n, cs, rfl⟩ := cnf_ok.mp hf
  obtain ⟨ds, rfl⟩ := (cls_ok _).mp hg
  obtain ⟨ids, rfl⟩ := (ints_ok _).mp hy
  obtain ⟨vs, rfl⟩ := (ints_ok _).mp hz
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h2⟩ := seq_some h
  cases h1
  obtain ⟨es, w, rfl⟩ := loop_inv (n := ids.length)
    (fun _ e => ∃ es w, e = [.list #[cnfValue n cs, cls ds], ints ids, ints vs, cls es, w]) h2 (by ev []) ⟨[], _, rfl⟩ (by
      rintro k e e' hk ⟨es, w, rfl⟩ h
      obtain ⟨u, hu, rfl⟩ := push_some h rfl
      rw [eval_op2 (x := cls ds) (y := .int ids[k]) rfl (by ev [get_ints hk])] at hu
      obtain ⟨d, -, rfl⟩ := get_cls_some hu
      exact ⟨es ++ [d], .int k, by simp [cls]⟩)
  exact ⟨n, es, vs, (Option.some.inj hr).symm⟩

/-! `follows` -/

include hF hA in
theorem follows_ok : Keeps C arjun.follows arjun.follows.call := by
  intro args v ha h
  refine (atMost_iff hA).mpr ?_
  match args, ha with
  | [x, y, z, w], ha =>
  obtain ⟨hx, hy, hz, hw, -⟩ := ha
  obtain ⟨n, cs, vs, rfl⟩ := problem_ok.mp hx
  obtain ⟨n1, cs1, ds, hc, hd, hf, rfl⟩ := (implied_iff hF).mp hy
  obtain ⟨m, qs, ws, rfl⟩ := problem_ok.mp hz
  obtain ⟨by_, rfl⟩ := (ints_ok _).mp hw
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨e3, h3, h⟩ := seq_some h
  obtain ⟨e4, h4, h5⟩ := seq_some h
  cases h1
  obtain ⟨hq, rfl⟩ := require_some h2
  obtain ⟨hw, rfl⟩ := require_some h3
  obtain ⟨hq, q4⟩ := and_true hq
  obtain ⟨hq, q3⟩ := and_true hq
  obtain ⟨q1, q2⟩ := and_true hq
  obtain ⟨rfl, rfl⟩ := same_cnf (n := n1) (cs := cs1) q1 rfl rfl
  have hw := vars_some rfl hw rfl
  obtain ⟨z, h1, h2⟩ := eq_true q2
  cases h1
  cases ints_inj (Option.some.inj h2)
  rw [eval_call (run := cnf.wellFormed.call) rfl (vs := [cnfValue m qs]) rfl, wellFormed_run] at q3
  obtain ⟨m, rfl, hm⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj q3))
  have hle := not_lt_some q4
  have hle : m ≤ n1 := Int.ofNat_le.mp hle
  have hv : Components.Vars n1 vs := fun v h => ⟨(hw v h).1, by have := (hw v h).2; omega⟩
  let P : Value := problemValue n1 cs vs
  let D : Value := .list #[cnfValue n1 cs, cls ds]
  let Q : Value := problemValue m qs vs
  obtain ⟨x, hx, rfl⟩ := set_some h4
  have hx : x = .list (Array.replicate (2 * n1 + 1) (.int (-1))) := by
    rw [eval_op2 (x := .int (2 * n1 + 1 : Nat)) (y := .int (-1)) (by ev [arjun.follows]) rfl, op_fill] at hx
    exact (Option.some.inj hx).symm
  subst hx
  obtain ⟨a, w1, w2, w3, w4, rfl, -, hall⟩ := loop_inv (n := qs.length)
    (fun i e => ∃ a w1 w2 w3 w4, e = [P, D, Q, ints by_, .int n1, .list a, w1, w2, w3, w4] ∧ Before i a ∧
      ∀ j (h : j < qs.length), j < i → ∀ σ, cnf σ ds = true → clause σ qs[j] = true)
    h5 (by ev [Q, problemValue]) ⟨_, _, _, _, _, rfl, fun j v h => ⟨_, (get_fill h).1, by omega⟩, fun j _ h => absurd h (Nat.not_lt_zero j)⟩ (by
      rintro i e e' hi ⟨a, w1, w2, w3, w4, rfl, hb, ih⟩ h
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨x, hx, rfl⟩ := set_some h1
      ev_at hx [Q, problemValue, get_cls hi]
      subst hx
      have more (hn : ∀ σ, cnf σ ds = true → clause σ qs[i] = true) :
          ∀ j (h : j < qs.length), j < i + 1 → ∀ σ, cnf σ ds = true → clause σ qs[j] = true := fun j hj hji => by
        by_cases e : j = i
        · subst e; exact hn
        · exact ih j hj (by omega)
      rcases ite_some h with ⟨-, h⟩ | ⟨-, h⟩
      · obtain ⟨hq, rfl⟩ := require_some h
        rw [eval_call (run := components.tautology.call) rfl (vs := [ints qs[i]]) rfl] at hq
        exact ⟨a, _, _, _, _, rfl, fun j v h => (hb j v h).imp fun z h => ⟨h.1, by omega⟩,
          more fun σ _ => tautology_some (hm _ (List.getElem_mem hi)) hq σ⟩
      obtain ⟨e2, h2, h⟩ := seq_some h
      obtain ⟨e3, h3, h4⟩ := seq_some h
      let I : Array Value → Prop := fun a => Before (i + 1) a ∧ Known n1 (.int i) (· ∈ qs[i]) a
      obtain ⟨a, w, rfl, ha⟩ := put_loop (E := fun a w => [P, D, Q, ints by_, .int n1, a, .int i, ints qs[i], w, w4])
        (s := 5) (i := 8) places I (n := qs[i].length) h2 (by ev [])
        ⟨fun j v h => (hb j v h).imp fun z h => ⟨h.1, by omega⟩, fun l _ h => by
          obtain ⟨z, e, hz⟩ := hb _ _ h
          cases e; omega⟩
        (fun k a b v j hk ha hv hj hp => by
          cases hv
          ev_at hj [get_ints hk]
          subst hj
          exact ⟨ha.1.put (by omega) hp, ha.2.put hp fun _ => List.getElem_mem hk⟩)
      obtain ⟨x, hx, rfl⟩ := set_some h3
      obtain ⟨u, v, hu, -, hx⟩ := op2_some hx
      cases hu
      obtain ⟨d, hdm, rfl⟩ := get_cls_some hx
      obtain ⟨⟨w, rfl⟩, hsub⟩ := loop_inv (n := d.length)
        (fun k e => (∃ w, e = [P, D, Q, ints by_, .int n1, .list a, .int i, ints qs[i], w, ints d]) ∧ ∀ j (h : j < d.length), j < k → d[j] ∈ qs[i])
        h4 (by ev []) ⟨⟨_, rfl⟩, fun j _ h => absurd h (Nat.not_lt_zero j)⟩ (by
          rintro k e e' hk ⟨⟨w, rfl⟩, ih⟩ h
          obtain ⟨hq, rfl⟩ := require_some h
          refine ⟨⟨_, rfl⟩, fun j hj hjk => ?_⟩
          by_cases e : j = k
          · subst e
            obtain ⟨x, h1, h2⟩ := eq_true hq
            cases h2
            ev_at h1 [get_ints hk]
            exact ha.2 _ (hd d hdm _ (List.getElem_mem hk)).1 h1
          · exact ih j hj (by omega))
      refine ⟨a, _, _, _, _, rfl, ha.1, more fun σ hσ => ?_⟩
      obtain ⟨l, hl, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp hσ d hdm)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
      exact List.any_eq_true.mpr ⟨_, hsub j hj hj, e⟩)
  refine ⟨n1, cs, vs, m, qs, vs, hc, hv, hm, hw, projected_le hm (within_setN hv) (within_setN hw) fun σ hσ => ⟨σ, ?_, fun _ _ => rfl⟩,
    (Option.some.inj hr).symm⟩
  refine List.all_eq_true.mpr fun c h => ?_
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  exact hall j hj hj σ (hf σ hσ)

/-! `define` -/

def Flag (a : Array Value) (v : Nat) : Prop := Value.get a v = some (.bool true)

theorem Flag.put {a b v j} (h : Flag a v) (hp : Put a j (.bool true) b) : Flag b v := by
  unfold Flag; rw [hp.2]; split
  · rfl
  · exact h

theorem Flag.new {a b j} {v : Nat} (hp : Put a j (.bool true) b) (e : j = v) : Flag b v := by
  unfold Flag; rw [hp.2, ite_eq_left e.symm]

/-- A loop that marks the place `f k` in each round. -/
theorem mark_loop {s i bound env'} {p : Expr} {E : Value → Value → Env} (hE : Places E s i) {n : Nat} {a : Array Value} {w : Value} (f : Nat → Nat)
    (h : (Stmt.loop i bound (.set s (.op2 .push (.const (.list #[])) p) (.const (.bool true)))).exec C (E (.list a) w) = some env')
    (hb : bound.eval C (E (.list a) w) = some (.int n))
    (hj : ∀ k, k < n → ∀ a j, p.eval C (E a (.int k)) = some (.int j) → j = f k) :
    ∃ a' w', env' = E (.list a') w' ∧ (∀ v, Flag a v → Flag a' v) ∧ ∀ k, k < n → Flag a' (f k) := by
  refine loop_inv (fun k env => ∃ a' w', env = E (.list a') w' ∧ (∀ v, Flag a v → Flag a' v) ∧ ∀ j, j < k → Flag a' (f j)) h hb
    ⟨a, w, rfl, fun _ h => h, fun j h => absurd h (Nat.not_lt_zero j)⟩ ?_
  rintro k e e' hk ⟨a', w', rfl, h1, h2⟩ h
  rw [hE.setLoop] at h
  obtain ⟨v, j, b, hv, hp, hput, rfl⟩ := put_some h (hE.result _ _)
  cases hv
  have ej := hj k hk _ _ hp
  refine ⟨b, _, hE.setResult _ _ _, fun v h => (h1 v h).put hput, fun j' hj' => ?_⟩
  by_cases e : j' = k
  · subst e; exact .new hput ej
  · exact (h2 j' (by omega)).put hput

def defValue (d : Int × List Int) : Value := .list #[.int d.1, ints d.2]

theorem def_ok (v : Value) : arjun.Def.Ok C v ↔ ∃ d, v = defValue d := by
  constructor
  · rintro ⟨x, _, rfl, ⟨i, rfl⟩, y, _, e, hy, e'⟩
    cases e; cases e'
    obtain ⟨c, rfl⟩ := (ints_ok _).mp hy
    exact ⟨(i, c), rfl⟩
  · rintro ⟨⟨i, c⟩, rfl⟩
    exact ⟨_, _, rfl, ⟨i, rfl⟩, _, _, rfl, (ints_ok _).mpr ⟨c, rfl⟩, rfl⟩

include hA in
theorem define_ok : Keeps C arjun.define arjun.define.call := by
  intro args v ha h
  refine (atMost_iff hA).mpr ?_
  obtain ⟨x, y, z, rfl, hx, ⟨N, rfl⟩, hz⟩ := promised3 ha
  obtain ⟨n, cs, vs, rfl⟩ := problem_ok.mp hx
  obtain ⟨defs, rfl⟩ := (list_ok def_ok _).mp hz
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨e3, h3, h⟩ := seq_some h
  obtain ⟨e4, h4, h⟩ := seq_some h
  obtain ⟨e5, h5, h6⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  obtain ⟨hq, q3⟩ := and_true hq
  obtain ⟨q1, q2⟩ := and_true hq
  have hv := vars_some rfl q3 rfl
  rw [eval_call (run := cnf.wellFormed.call) rfl (vs := [cnfValue n cs]) rfl, wellFormed_run] at q1
  obtain ⟨n, rfl, hc⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj q1))
  have hle := not_lt_some q2
  obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le (a := N) (by omega)
  have hle : n ≤ N := Int.ofNat_le.mp hle
  let P : Value := problemValue n cs vs
  let L : Value := .list (defs.map defValue).toArray
  obtain ⟨x, hx, rfl⟩ := set_some h2
  obtain ⟨u, w, hu, hw, hx⟩ := op2_some hx
  obtain ⟨a, rfl⟩ : ∃ a, x = .list a := by
    have : u = .int (N + 1 : Nat) := by
      ev_at hu [arjun.define]
      rw [← hu]; simp
    subst this
    rw [op_fill] at hx
    exact ⟨_, (Option.some.inj hx).symm⟩
  obtain ⟨a, w, rfl, -, hS⟩ := mark_loop (E := fun a w => [P, .int N, L, a, w, .int 0, .int 0, .int 0, .int 0, .int 0]) (s := 3) (i := 4)
    places (n := vs.length) (fun k => (vs.getD k 0).natAbs) h3 (by ev [P, problemValue]) (fun k hk a j h => by
      ev_at h [P, problemValue, get_ints hk]
      have := hv _ (List.getElem_mem hk)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
      omega)
  have hS (v) (h : v ∈ vs) : Flag a v.natAbs := by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
    have := hS k hk
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] using this
  cases h4
  have marks {c : List Int} {a : Array Value} (h : ∀ k, k < c.length → Flag a (c.getD k 0).natAbs) : ∀ l ∈ c, Flag a l.natAbs := by
    intro l hl
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
    have := h k hk
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] using this
  obtain ⟨a, w1, w2, w3, rfl, hS, hG⟩ := loop_inv (n := cs.length)
    (fun i e => ∃ a w1 w2 w3, e = [P, .int N, L, .list a, w1, cls cs, w2, w3, .int 0, .int 0] ∧ (∀ v ∈ vs, Flag a v.natAbs) ∧
      ∀ j (h : j < cs.length), j < i → ∀ l ∈ cs[j], Flag a l.natAbs)
    h5 (by ev []) ⟨a, _, _, _, rfl, hS, fun j _ h => absurd h (Nat.not_lt_zero j)⟩ (by
      rintro i e e' hi ⟨a, w1, w2, w3, rfl, hS, ih⟩ h
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨x, hx, rfl⟩ := set_some h1
      ev_at hx [get_cls hi]
      subst hx
      obtain ⟨a', w, rfl, hk, hnew⟩ := mark_loop (E := fun a w => [P, .int N, L, a, w, cls cs, .int i, ints cs[i], .int 0, .int 0]) (s := 3) (i := 4)
        places (n := cs[i].length) (fun k => (cs[i].getD k 0).natAbs) h (by ev []) (fun k hk a j h => by
          rw [eval_call (run := arjun.variable.call) rfl (vs := [.int cs[i][k]]) (by ev [get_ints hk]), variable_run] at h
          cases h
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk])
      refine ⟨a', _, _, _, rfl, fun v h => hk _ (hS v h), fun j hj hji => ?_⟩
      by_cases e : j = i
      · subst e; exact marks hnew
      · exact fun l hl => hk _ (ih j hj (by omega) l hl))
  have hG : ∀ c ∈ cs, ∀ l ∈ c, Flag a l.natAbs := fun c hm => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    exact hG j hj hj
  obtain ⟨a, w1, ds, w2, w3, w4, w5, rfl, hd, -, -, hE⟩ := loop_inv (n := defs.length)
    (fun _ e => ∃ a w1 ds w2 w3 w4 w5, e = [P, .int N, L, .list a, w1, cls ds, w2, w3, w4, w5] ∧ InScope N ds ∧
      (∀ v ∈ vs, Flag a v.natAbs) ∧ (∀ c ∈ ds, ∀ l ∈ c, Flag a l.natAbs) ∧
      ∀ σ, cnf σ cs = true → ∃ τ, cnf τ ds = true ∧ ∀ v ∈ vs, τ v.natAbs = σ v.natAbs)
    h6 (by ev [L]) ⟨a, _, cs, _, _, _, _, rfl, fun c h l hl => ⟨(hc c h l hl).1, by have := (hc c h l hl).2; omega⟩, hS, hG,
      fun σ h => ⟨σ, h, fun _ _ => rfl⟩⟩ (by
      rintro i e e' hi ⟨a, w1, ds, w2, w3, w4, w5, rfl, hd, hS, hG, hE⟩ h
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨e2, h2, h⟩ := seq_some h
      obtain ⟨e3, h3, h⟩ := seq_some h
      obtain ⟨e4, h4, h⟩ := seq_some h
      obtain ⟨e5, h5, h⟩ := seq_some h
      obtain ⟨e6, h6, h⟩ := seq_some h
      obtain ⟨e7, h7, h8⟩ := seq_some h
      have hget : Op2.eval .get L (.int i) = some (defValue defs[i]) := get_map defValue defs hi
      obtain ⟨x, hx, rfl⟩ := set_some h1
      ev_at hx [hget, defValue]
      subst hx
      obtain ⟨x, hx, rfl⟩ := set_some h2
      ev_at hx [hget, defValue]
      generalize hdv : defs[i].1 = d at *
      generalize hxs : defs[i].2 = xs at *
      subst hx
      obtain ⟨hq, rfl⟩ := require_some h3
      obtain ⟨hq, q3⟩ := and_true hq
      obtain ⟨q1, q2⟩ := and_true hq
      ev_at q1 []
      ev_at q2 []
      obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt q1)
      rw [eval_call (run := cnf.inScope.call) rfl (vs := [.int N, ints xs]) rfl, inScope_run] at q3
      have hx := scopeB_iff.mp (Value.bool.inj (Option.some.inj q3))
      cases h4
      obtain ⟨a', w, rfl, hk, hnew⟩ := loop_inv (n := xs.length)
        (fun k e => ∃ a' w, e = [P, .int N, L, .list a', w, cls (ds ++ (xs.take k).map fun l => [-(d : Int), l]), .int i, ints xs, .int d,
            ints ((d : Int) :: (xs.take k).map (- ·))] ∧ (∀ v, Flag a v → Flag a' v) ∧ ∀ j (h : j < xs.length), j < k → Flag a' xs[j].natAbs)
        h5 (by ev []) ⟨a, _, by simp [ints]; rfl, fun _ h => h, fun j _ h => absurd h (Nat.not_lt_zero j)⟩ (by
          rintro k e e' hk ⟨a', w, rfl, h1', h2'⟩ h
          obtain ⟨e1, h1, h⟩ := seq_some h
          obtain ⟨e2, h2, h3⟩ := seq_some h
          obtain ⟨x, hx, rfl⟩ := push_some h1 rfl
          ev_at hx [get_ints hk]
          subst hx
          obtain ⟨x, hx, rfl⟩ := push_some h2 rfl
          ev_at hx [get_ints hk]
          subst hx
          obtain ⟨v, j, b, hv', hj, hp, rfl⟩ := put_some h3 rfl
          cases hv'
          rw [eval_call (run := arjun.variable.call) rfl (vs := [.int xs[k]]) (by ev [get_ints hk]), variable_run] at hj
          cases hj
          refine ⟨b, .int k, ?_, fun v h => (h1' v h).put hp, fun j hj hjk => ?_⟩
          · rw [map_take_succ _ hk, map_take_succ _ hk, ← List.append_assoc, cls_snoc, ← List.cons_append, ints_snoc]
            rfl
          · by_cases e : j = k
            · subst e; exact .new hp rfl
            · exact (h2' j hj (by omega)).put hp)
      rw [List.take_length] at h6
      obtain ⟨hq, rfl⟩ := require_some h6
      have hfree : ¬ Flag a' d := by
        have := not_true hq
        ev_at this []
        intro h
        rw [Flag, this] at h
        cases h
      obtain ⟨v, j, b, hv', hj, hp, rfl⟩ := put_some h7 rfl
      cases hv'; cases hj
      obtain ⟨x, hx, rfl⟩ := push_some h8 rfl
      cases hx
      have hin : ∀ l ∈ xs, Flag a' l.natAbs := fun l hl => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
        exact hnew j hj hj
      have hd0 : (d : Int) ≠ 0 ∧ (d : Int).natAbs ≤ N := by omega
      refine ⟨b, w, ds ++ defClauses d xs, .int i, ints xs, .int d, ints ((d : Int) :: xs.map (- ·)), ?_, ?_,
        fun v h => (hk _ (hS v h)).put hp, ?_, fun σ hσ => ?_⟩
      · simp [cls, defClauses]
      · intro c hm l hl
        rcases List.mem_append.mp hm with hm | hm
        · exact hd c hm l hl
        rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hm
          rcases List.mem_cons.mp hl with rfl | hl
          · omega
          · cases List.mem_singleton.mp hl; exact hx _ hx'
        · cases List.mem_singleton.mp hm
          rcases List.mem_cons.mp hl with rfl | hl
          · exact hd0
          · obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hl
            have := hx _ hx'
            omega
      · intro c hm l hl
        have hdb : Flag b (d : Int).natAbs := .new hp (by simp)
        rcases List.mem_append.mp hm with hm | hm
        · exact (hk _ (hG c hm l hl)).put hp
        rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hm
          rcases List.mem_cons.mp hl with rfl | hl
          · rw [Int.natAbs_neg]; exact hdb
          · cases List.mem_singleton.mp hl; exact (hin _ hx').put hp
        · cases List.mem_singleton.mp hm
          rcases List.mem_cons.mp hl with rfl | hl
          · exact hdb
          · obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hl
            rw [Int.natAbs_neg]; exact (hin _ hx').put hp
      · obtain ⟨τ, h1, h2⟩ := hE σ hσ
        have ne {l : Int} (h : Flag a' l.natAbs) : l.natAbs ≠ d := fun e => hfree (e ▸ h)
        refine ⟨_, define_step (v := d) (xs := xs) (by omega) h1 (fun c hm l hl => ne (hk _ (hG c hm l hl)))
          (fun l hl => ⟨(hx l hl).1, ne (hin l hl)⟩), fun v h => ?_⟩
        rw [← h2 v h]
        simp [upd, ne (hk _ (hS v h))])
  have hw : Components.Vars N vs := fun v h => ⟨(hv v h).1, by have := (hv v h).2; omega⟩
  refine ⟨n, cs, vs, N, ds, vs, hc, hv, hd, hw, projected_le hd (within_setN hv) (within_setN hw) fun σ hσ => ?_, (Option.some.inj hr).symm⟩
  obtain ⟨τ, h1, h2⟩ := hE σ hσ
  refine ⟨τ, h1, fun v h => ?_⟩
  obtain ⟨w, hw, rfl⟩ := setN_bit.mp h
  exact h2 w hw

include hA in
theorem big_ok : Keeps C arjun.big arjun.big.call := by
  intro args v ha h
  match args, ha with
  | [x], ha =>
    obtain ⟨n, cs, vs, m, ds, ws, -, -, -, -, -, rfl⟩ := (atMost_iff hA).mp ha.1
    cases h
    exact problem_ok.mpr ⟨_, _, _, rfl⟩

include hA hR in
theorem reduce_ok : Keeps C arjun.reduce arjun.reduce.call := by
  intro args v ha h
  refine (reduced_iff hR).mpr ?_
  obtain ⟨x, y, z, rfl, hx, hy, hz⟩ := promised3 ha
  obtain ⟨n1, c1, v1, m1, d1, w1, a1, a2, a3, a4, l1, rfl⟩ := (atMost_iff hA).mp hx
  obtain ⟨n2, c2, v2, m2, d2, w2, -, -, -, -, l2, rfl⟩ := (atMost_iff hA).mp hy
  obtain ⟨n3, c3, v3, m3, d3, w3, -, -, -, -, l3, rfl⟩ := (atMost_iff hA).mp hz
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨hq, rfl⟩ := require_some h
  obtain ⟨hq, q3⟩ := and_true hq
  obtain ⟨q1, q2⟩ := and_true hq
  obtain ⟨e1, rfl, rfl⟩ := same_problem (n := m1) (cs := d1) (vs := w1) (m := n2) (ds := c2) (ws := v2) q1 rfl rfl
  obtain ⟨e2, rfl, rfl⟩ := same_problem (n := m2) (cs := d2) (vs := w2) (m := n3) (ds := c3) (ws := v3) q2 rfl rfl
  obtain ⟨e3, rfl, rfl⟩ := same_problem (n := m3) (cs := d3) (vs := w3) (m := n1) (ds := c1) (ws := v1) q3 rfl rfl
  cases Int.ofNat.inj e1; cases Int.ofNat.inj e2; cases Int.ofNat.inj e3
  exact ⟨_, _, _, _, _, _, 0, a1, a2, a3, a4, by omega, (Option.some.inj hr).symm⟩

/-! `twice`, `determined`, `reproject` -/

theorem twice_run (n T : Nat) (cs : List (List Int)) :
    arjun.twice.call [cnfValue n cs, .int T] = some (cnfValue (2 * n + 1 : Nat) (twice n T cs)) := by
  let F : Value := cnfValue n cs
  obtain ⟨env, h, w1, w2, w3, w4, rfl⟩ := loop_total (C := arjun.twice.calls) (n := cs.length) (s := 4)
    (bound := .op1 .len (.op2 .get (.var 0) (.const (.int 1)))) (body := (arjun.twice.body.nth 2).round)
    (env := [F, .int T, .int n, cls cs, .int 0, .int 0, .int 0, .int 0])
    (fun i e => ∃ w1 w2 w3 w4, e = [F, .int T, .int n, cls (cs ++ (cs.take i).map (·.map (copy n T))), w1, w2, w3, w4])
    (by ev [F]) ⟨.int 0, .int 0, .int 0, .int 0, by simp⟩ (by
      rintro i e hi ⟨w1, w2, w3, w4, rfl⟩
      obtain ⟨w, h⟩ := push_loop (C := arjun.twice.calls) cs[i] (fun l => .int (copy n T l)) (s := 6) (i := 7) (bound := .op1 .len (.var 5))
        (e := .call 55 (.op2 .push (.op2 .push (.op2 .push (.const (.list #[])) (.var 2)) (.var 1)) (.op2 .get (.var 5) (.var 7))))
        (E := fun a w => [F, .int T, .int n, cls (cs ++ (cs.take i).map (·.map (copy n T))), .int i, ints cs[i], a, w]) (w := w4)
        places (by ev []) (fun k hk a => by
          rw [eval_call (run := arjun.copied.call) rfl (vs := [.int n, .int T, .int cs[i][k]]) (by ev [get_ints hk]), copied_run])
      refine ⟨_, seq_run (e := [F, .int T, .int n, cls (cs ++ (cs.take i).map (·.map (copy n T))), .int i, ints cs[i], w3, w4]) ?_
        (seq_run rfl (seq_run h rfl)), .int i, ints cs[i], .list (cs[i].map fun l => Value.int (copy n T l)).toArray, w, ?_⟩
      · rw [exec_put]; ev [F, get_cls hi]
      · rw [map_take_succ _ hi, ← List.append_assoc, cls_snoc,
          show ints (cs[i].map (copy n T)) = .list (cs[i].map fun l => Value.int (copy n T l)).toArray by rw [ints, List.map_map]; rfl]
        rfl)
  rw [List.take_length] at h
  refine call_run (seq_run rfl (seq_run rfl h)) ?_
  ev [arjun.twice, twice, cnfValue]

theorem copied_some {a b : Value} {c : Int} {v} (h : arjun.copied.call [a, b, .int c] = some v) : ∃ i, v = .int i := by
  obtain ⟨env, h, hr⟩ := call_some h
  have hr := (eval_var _ _).symm.trans hr
  rcases ite_some h with ⟨-, h⟩ | ⟨-, h⟩
  · rcases ite_some h with ⟨-, h⟩ | ⟨-, h⟩ <;>
    · obtain ⟨x, hx, rfl⟩ := set_some h
      obtain ⟨a, b, ha, hb, hx⟩ := op2_some hx
      cases ha
      cases hr
      cases b with
      | int b => cases hx; exact ⟨_, rfl⟩
      | bool _ => cases hx
      | list _ => cases hx
  · cases h; cases hr; exact ⟨c, rfl⟩

theorem twice_ok : Keeps C arjun.twice arjun.twice.call := by
  intro args v ha h
  refine cnf_ok.mpr ?_
  obtain ⟨x, y, rfl, hx, ⟨T, rfl⟩⟩ := promised2 ha
  obtain ⟨n, cs, rfl⟩ := cnf_ok.mp hx
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h3⟩ := seq_some h
  cases h1
  cases h2
  obtain ⟨es, w1, w2, w3, w4, rfl⟩ := loop_inv (n := cs.length)
    (fun _ e => ∃ es w1 w2 w3 w4, e = [cnfValue n cs, .int T, .int n, cls es, w1, w2, w3, w4]) h3 (by ev []) ⟨cs, _, _, _, _, rfl⟩ (by
      rintro i e e' hi ⟨es, w1, w2, w3, w4, rfl⟩ h
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨e2, h2, h⟩ := seq_some h
      obtain ⟨e3, h3, h4⟩ := seq_some h
      obtain ⟨x, hx, rfl⟩ := set_some h1
      ev_at hx [get_cls hi]
      subst hx
      cases h2
      obtain ⟨d, w, rfl⟩ := loop_inv (n := cs[i].length)
        (fun _ e => ∃ d w, e = [cnfValue n cs, .int T, .int n, cls es, .int i, ints cs[i], ints d, w]) h3 (by ev []) ⟨[], _, rfl⟩ (by
          rintro k e e' hk ⟨d, w, rfl⟩ h
          obtain ⟨u, hu, rfl⟩ := push_some h rfl
          rw [eval_call (run := arjun.copied.call) rfl (vs := [.int n, .int T, .int cs[i][k]]) (by ev [get_ints hk])] at hu
          obtain ⟨u, rfl⟩ := copied_some hu
          exact ⟨d ++ [u], .int k, by rw [ints_snoc]; rfl⟩)
      obtain ⟨u, hu, rfl⟩ := push_some h4 rfl
      cases hu
      exact ⟨es ++ [d], .int i, ints cs[i], ints d, w, by rw [cls_snoc]; rfl⟩)
  refine ⟨2 * n + 1, es, Option.some.inj (hr.symm.trans ?_)⟩
  ev [arjun.twice, cnfValue]

include hF hD in
theorem determined_ok : Keeps C arjun.determined arjun.determined.call := by
  intro args v ha h
  refine (determined_iff hD).mpr ?_
  obtain ⟨x, y, z, w, u, rfl, hx, hy, ⟨S, rfl⟩, ⟨O, rfl⟩, hu⟩ := promised5 ha
  obtain ⟨m, cs1, ds, hc1, hd, hf, rfl⟩ := (implied_iff hF).mp hx
  obtain ⟨n, cs, rfl⟩ := cnf_ok.mp hy
  obtain ⟨ids, rfl⟩ := (ints_ok _).mp hu
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨e3, h3, h⟩ := seq_some h
  obtain ⟨e4, h4, h5⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  obtain ⟨hq2, rfl⟩ := require_some h2
  obtain ⟨hq, q4⟩ := and_true hq
  obtain ⟨hq, q3⟩ := and_true hq
  obtain ⟨q1, q2⟩ := and_true hq
  rw [eval_call (run := cnf.wellFormed.call) rfl (vs := [cnfValue n cs]) rfl, wellFormed_run] at q1
  obtain ⟨n, rfl, hc⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj q1))
  obtain ⟨S, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some q2)
  obtain ⟨O, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some q3)
  have hSO := subset_some q4 rfl rfl
  obtain ⟨-, rfl⟩ := same_cnf (n := m) (cs := cs1) hq2 rfl
    ((eval_call (run := arjun.twice.call) rfl (vs := [cnfValue n cs, .int S]) rfl).trans (twice_run n S cs))
  cases h3
  cases h4
  let D : Value := .list #[cnfValue m (twice n S cs), cls ds]
  obtain ⟨j, w, rfl, hall⟩ := loop_inv (n := n + 1)
    (fun k e => ∃ j w, e = [D, cnfValue n cs, .int S, .int O, ints ids, .int n, j, w] ∧
      ∀ v, v < k → 1 ≤ v → O.testBit v = true → S.testBit v = false → ∀ σ τ, cnf σ cs = true → cnf τ cs = true → Agree n S σ τ → σ v = τ v)
    h5 (by ev [arjun.determined, List.replicate]) ⟨_, _, rfl, fun v h => absurd h (Nat.not_lt_zero v)⟩ (by
      rintro k e e' hk ⟨j, w, rfl, ih⟩ h
      rcases ite_some h with ⟨-, h⟩ | ⟨hno, h⟩
      · obtain ⟨e1, hr1, hr2⟩ := seq_some h
        obtain ⟨hq, rfl⟩ := require_some hr1
        obtain ⟨x, hx, rfl⟩ := set_some hr2
        refine ⟨x, _, rfl, fun v hv h1 hO hS σ τ hσ hτ ha => ?_⟩
        by_cases e : v = k
        rotate_left
        · exact ih v (by omega) h1 hO hS σ τ hσ hτ ha
        subst e
        obtain ⟨q1, q2⟩ := and_true hq
        have clause_of {i a b : Expr} {x y : Int} {env : Env}
            (h : (Expr.call 57 (.op2 .push (.op2 .push (.op2 .push (.const (.list #[])) (.op2 .get (.op2 .get (.var 0) (.const (.int 1))) i)) a) b)).eval
              arjun.determined.calls env = some (.bool true)) (h0 : env[0]? = some D) (ha : a.eval arjun.determined.calls env = some (.int x))
            (hb : b.eval arjun.determined.calls env = some (.int y)) : ∃ d ∈ ds, ∀ l ∈ d, l = x ∨ l = y := by
          have h0 : (Expr.op2 .get (.var 0) (.const (.int 1))).eval arjun.determined.calls env = some (cls ds) := by
            rw [eval_op2 ((eval_var _ _).trans h0) (eval_const _ _)]; rfl
          cases hi : (Expr.op2 .get (.op2 .get (.var 0) (.const (.int 1))) i).eval arjun.determined.calls env with
          | none => simp only [Expr.eval] at h hi; simp [hi] at h
          | some c =>
            obtain ⟨p, q, hp, -, hpq⟩ := op2_some hi
            cases h0.symm.trans hp
            obtain ⟨d, hdm, rfl⟩ := get_cls_some hpq
            refine ⟨d, hdm, onlyThese_some ((eval_call (run := arjun.onlyThese.call) rfl (vs := [ints d, .int x, .int y]) ?_).symm.trans h)⟩
            rw [eval_op2 ((eval_op2 ((eval_op2 (eval_const _ _) hi).trans (op_push _ _)) ha).trans (op_push _ _)) hb, op_push]
            rfl
        obtain ⟨c, hcm, hc'⟩ := clause_of (x := -(v : Int)) (y := n + 1 + v) q1 rfl (by ev []) (by ev [])
        obtain ⟨d, hdm, hd'⟩ := clause_of (x := v) (y := -((n : Int) + 1 + v)) q2 rfl (by ev []) (by ev [])
        have hm := List.all_eq_true.mp (hf _ (twice_holds hc hσ hτ ha))
        exact same_value ⟨by omega, by omega⟩ hc' hd' (hm c hcm) (hm d hdm)
      · cases h
        refine ⟨j, _, rfl, fun v hv h1 hO hS σ τ hσ hτ ha => ?_⟩
        by_cases e : v = k
        · subst e
          have h9 : arjun.determined.calls[9]? = some components.has.call := rfl
          ev_at hno [h9, has_run, hO, hS, show 0 < v by omega]
        · exact ih v (by omega) h1 hO hS σ τ hσ hτ ha)
  refine ⟨n, cs, S, O, hc, hSO, fun σ τ hσ hτ ha v hv => ?_, (Option.some.inj hr).symm⟩
  cases hS : S.testBit v
  · exact hall v (by have := hv.2.1; omega) hv.1 hv.2.2 hS σ τ hσ hτ ha
  · exact ha v ⟨hv.1, hv.2.1, hS⟩

include hD hR in
theorem reproject_ok : Keeps C arjun.reproject arjun.reproject.call := by
  intro args v ha h
  refine (reduced_iff hR).mpr ?_
  obtain ⟨x, y, z, rfl, hx, hy, hz⟩ := promised3 ha
  obtain ⟨n, cs, S, O, hc, hSO, hd, rfl⟩ := (determined_iff hD).mp hx
  obtain ⟨n1, cs1, vs, rfl⟩ := problem_ok.mp hy
  obtain ⟨ws, rfl⟩ := (ints_ok _).mp hz
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨e3, h3, h4⟩ := seq_some h
  obtain ⟨q1, rfl⟩ := require_some h1
  obtain ⟨rfl, rfl⟩ := same_cnf (n := n1) (cs := cs1) q1 rfl rfl
  obtain ⟨x, hx, rfl⟩ := set_some h2
  obtain ⟨hv, rfl⟩ := setOf_some ((eval_call (run := components.setOf.call) rfl (vs := [.int n, ints vs]) rfl).symm.trans hx)
  obtain ⟨x, hx, rfl⟩ := set_some h3
  obtain ⟨hw, rfl⟩ := setOf_some ((eval_call (run := components.setOf.call) rfl (vs := [.int n, ints ws]) rfl).symm.trans hx)
  obtain ⟨hq, rfl⟩ := require_some h4
  refine ⟨n, cs, vs, n, cs, ws, 0, hc, hv, hc, hw, ?_, (Option.some.inj hr).symm⟩
  rw [Nat.pow_zero, Nat.one_mul]
  rcases or_true hq with hq | hq
  · obtain ⟨q1, q2⟩ := and_true hq
    have e1 := Int.ofNat.inj (same_int (a := setN vs) (b := S) q1 rfl rfl)
    have e2 := Int.ofNat.inj (same_int (a := setN ws) (b := O) q2 rfl rfl)
    subst e1; subst e2
    exact projected_det hc (within_setN hv) (within_setN hw) hSO hd
  · obtain ⟨q1, q2⟩ := and_true hq
    have e1 := Int.ofNat.inj (same_int (a := setN vs) (b := O) q1 rfl rfl)
    have e2 := Int.ofNat.inj (same_int (a := setN ws) (b := S) q2 rfl rfl)
    subst e1; subst e2
    exact (projected_det hc (within_setN hw) (within_setN hv) hSO hd).symm

/-! `flips` -/

/-- The group of a variable -/
def groupOf (G : List Int) (v : Nat) : Int := G.getD v 0

theorem group_some {G : List Int} {l : Int} {v : Value} (h : Op2.eval .get (ints G) (.int l.natAbs) = some v) : v = .int (groupOf G l.natAbs) := by
  by_cases hi : l.natAbs < G.length
  · rw [get_ints hi] at h
    rw [← Option.some.inj h, groupOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  · simp only [ints, op_get, get_nat] at h
    rw [Array.getElem?_eq_none (by simp; omega)] at h
    cases h

theorem flipped_some {G : List Int} {w l : Int} {v : Value} (h : arjun.flipped.call [ints G, .int w, .int l] = some v) :
    v = .int (flipLit (groupOf G) w l) := by
  obtain ⟨env, h, hr⟩ := call_some h
  have key {r : Bool} (hq : (Expr.op2 .eq (.op2 .get (.var 0) (.call 49 (.op2 .push (.const (.list #[])) (.var 2)))) (.var 1)).eval
      arjun.flipped.calls [ints G, .int w, .int l] = some (.bool r)) : r = decide (groupOf G l.natAbs = w) := by
    obtain ⟨x, y, h1, h2, h3⟩ := op2_some hq
    cases h2
    obtain ⟨a, b, ha, hb, h1⟩ := op2_some h1
    cases ha
    rw [eval_call (run := arjun.variable.call) rfl (vs := [.int l]) rfl, variable_run] at hb
    cases hb
    rw [group_some h1, op_eq] at h3
    rw [← Value.bool.inj (Option.some.inj h3)]
    simp
  unfold flipLit
  rcases ite_some h with ⟨hq, h⟩ | ⟨hq, h⟩
  · rw [ite_eq_left (of_decide_eq_true (key hq).symm)]
    obtain ⟨x, hx, rfl⟩ := set_some h
    cases hx
    rw [← Option.some.inj hr]
    exact congrArg Value.int (by omega)
  · rw [ite_eq_right (of_decide_eq_false (key hq).symm)]
    cases h
    exact (Option.some.inj hr).symm

theorem flippable_some {n : Nat} {cs ds : List (List Int)} {G by_ : List Int} (hc : InScope n cs) (hd : InScope n ds)
    (h : arjun.flippable.call [.list #[cnfValue n cs, cls ds], ints G, ints by_] = some (.bool true)) :
    ∀ σ, cnf σ ds = true → ∀ w, w ≠ 0 → cnf σ cs = true → cnf (flip (groupOf G) w σ) cs = true := by
  obtain ⟨env, h, -⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨e3, h3, h4⟩ := seq_some h
  cases h1
  let D : Value := .list #[cnfValue n cs, cls ds]
  obtain ⟨x, hx, rfl⟩ := set_some h2
  cases h3
  have hx : x = .list (Array.replicate (2 * n + 1) (.int (-1))) := by
    rw [eval_op2 (x := .int (2 * n + 1 : Nat)) (y := .int (-1)) (by ev [arjun.flippable]) rfl, op_fill] at hx
    exact (Option.some.inj hx).symm
  subst hx
  obtain ⟨-, hall⟩ := loop_inv (n := cs.length)
    (fun i e => (∃ a j w1 w2 w3 w4 w5 w6, e = [D, ints G, ints by_, .int n, .list a, j, w1, w2, w3, w4, w5, w6] ∧ Before i a) ∧
      ∀ j (h : j < cs.length), j < i → ∀ l ∈ cs[j], groupOf G l.natAbs ≠ 0 →
        ∀ σ, cnf σ ds = true → clause (flip (groupOf G) (groupOf G l.natAbs) σ) cs[j] = true)
    h4 (by ev [D]) ⟨⟨_, _, _, _, _, _, _, _, rfl, fun j v h => ⟨_, (get_fill h).1, by omega⟩⟩, fun j _ h => absurd h (Nat.not_lt_zero j)⟩ (by
      rintro i e e' hi ⟨⟨a, j, w1, w2, w3, w4, w5, w6, rfl, hb⟩, ih⟩ h
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨e2, h2, h3⟩ := seq_some h
      obtain ⟨x, hx, rfl⟩ := set_some h1
      ev_at hx [D, get_cls hi]
      subst hx
      let I : Array Value → Prop := fun a => Before (i + 1) a ∧ Known n (.int i) (· ∈ cs[i]) a
      obtain ⟨a, w, rfl, ha⟩ := put_loop (E := fun a w => [D, ints G, ints by_, .int n, a, j, .int i, ints cs[i], w, w4, w5, w6])
        (s := 4) (i := 8) places I (n := cs[i].length) h2 (by ev [])
        ⟨fun j v h => (hb j v h).imp fun z h => ⟨h.1, by omega⟩, fun l _ h => by
          obtain ⟨z, e, hz⟩ := hb _ _ h
          cases e; omega⟩
        (fun k a b v j hk ha hv hj hp => by
          cases hv
          ev_at hj [get_ints hk]
          subst hj
          exact ⟨ha.1.put (by omega) hp, ha.2.put hp fun _ => List.getElem_mem hk⟩)
      obtain ⟨⟨j, w3, w4, w5, w6, rfl⟩, hnew⟩ := loop_inv (n := cs[i].length)
        (fun k e => (∃ j w3 w4 w5 w6, e = [D, ints G, ints by_, .int n, .list a, j, .int i, ints cs[i], w3, w4, w5, w6]) ∧
          ∀ j (h : j < cs[i].length), j < k → groupOf G cs[i][j].natAbs ≠ 0 →
            ∀ σ, cnf σ ds = true → clause (flip (groupOf G) (groupOf G cs[i][j].natAbs) σ) cs[i] = true)
        h3 (by ev []) ⟨⟨_, _, _, _, _, rfl⟩, fun j _ h => absurd h (Nat.not_lt_zero j)⟩ (by
          rintro k e e' hk ⟨⟨j, w3, w4, w5, w6, rfl⟩, ih⟩ h
          obtain ⟨e1, h1, h⟩ := seq_some h
          obtain ⟨x, hx, rfl⟩ := set_some h1
          obtain ⟨u, v, hu, hv, hx⟩ := op2_some hx
          cases hu
          rw [eval_call (run := arjun.variable.call) rfl (vs := [.int cs[i][k]]) (by ev [get_ints hk]), variable_run] at hv
          cases hv
          have hx := group_some hx
          subst hx
          have more (hn : groupOf G cs[i][k].natAbs ≠ 0 → ∀ σ, cnf σ ds = true → clause (flip (groupOf G) (groupOf G cs[i][k].natAbs) σ) cs[i] = true) :
              ∀ j (h : j < cs[i].length), j < k + 1 → groupOf G cs[i][j].natAbs ≠ 0 →
                ∀ σ, cnf σ ds = true → clause (flip (groupOf G) (groupOf G cs[i][j].natAbs) σ) cs[i] = true := fun j hj hjk => by
            by_cases e : j = k
            · subst e; exact hn
            · exact ih j hj (by omega)
          rcases ite_some h with ⟨-, h⟩ | ⟨hq, h⟩
          rotate_left
          · cases h
            refine ⟨⟨_, _, _, _, _, rfl⟩, more fun h0 => ?_⟩
            ev_at hq [h0]
          obtain ⟨e1, h1, h⟩ := seq_some h
          obtain ⟨x, hx, rfl⟩ := set_some h
          rcases ite_some h1 with ⟨-, h⟩ | ⟨-, h⟩
          · obtain ⟨hq, rfl⟩ := require_some h
            rw [eval_call (run := components.tautology.call) rfl (vs := [ints cs[i]]) rfl] at hq
            exact ⟨⟨_, _, _, _, _, rfl⟩, more fun _ σ _ => tautology_some (hc _ (List.getElem_mem hi)) hq _⟩
          obtain ⟨e2, h2, h⟩ := seq_some h
          obtain ⟨y, hy, rfl⟩ := set_some h2
          obtain ⟨u, v, hu, -, hy⟩ := op2_some hy
          cases hu
          obtain ⟨d, hdm, rfl⟩ := get_cls_some hy
          obtain ⟨⟨w, rfl⟩, hsub⟩ := loop_inv (n := d.length)
            (fun m e => (∃ w, e = [D, ints G, ints by_, .int n, .list a, j, .int i, ints cs[i], .int k, .int (groupOf G cs[i][k].natAbs), ints d, w]) ∧
              ∀ j (h : j < d.length), j < m → flipLit (groupOf G) (groupOf G cs[i][k].natAbs) d[j] ∈ cs[i])
            h (by ev []) ⟨⟨_, rfl⟩, fun j _ h => absurd h (Nat.not_lt_zero j)⟩ (by
              rintro m e e' hm ⟨⟨w, rfl⟩, ih⟩ h
              obtain ⟨hq, rfl⟩ := require_some h
              refine ⟨⟨_, rfl⟩, fun j hj hjk => ?_⟩
              by_cases e : j = m
              · subst e
                obtain ⟨x, h1, h2⟩ := eq_true hq
                cases h2
                obtain ⟨a1, b1, ha1, hb1, h1⟩ := op2_some h1
                cases ha1
                obtain ⟨a1, b2, ha1, hb2, hb1⟩ := op2_some hb1
                cases ha1
                rw [eval_call (run := arjun.flipped.call) rfl (vs := [ints G, .int (groupOf G cs[i][k].natAbs), .int d[j]]) (by ev [get_ints hm])] at hb2
                have := flipped_some hb2
                subst this
                cases hb1
                refine ha.2 _ ?_ h1
                have := (hd d hdm _ (List.getElem_mem hm)).1
                unfold flipLit
                split <;> omega
              · exact ih j hj (by omega))
          refine ⟨⟨_, _, _, _, _, rfl⟩, more fun _ σ hσ => clause_flip (fun l hl => (hd d hdm l hl).1) (fun l hl => ?_)
            (List.all_eq_true.mp hσ d hdm)⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
          exact hsub j hj hj)
      refine ⟨⟨a, _, _, _, _, _, _, _, rfl, ha.1⟩, fun j hj hji => ?_⟩
      by_cases e : j = i
      · subst e
        intro l hl
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
        exact hnew k hk hk
      · exact ih j hj (by omega))
  intro σ hσ w hw hm
  refine List.all_eq_true.mpr fun c h => ?_
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  by_cases e : ∃ l ∈ cs[j], groupOf G l.natAbs = w
  · obtain ⟨l, hl, rfl⟩ := e
    exact hall j hj hj l hl hw σ hσ
  · exact clause_apart (fun l hl e' => e ⟨l, hl, e'⟩) (List.all_eq_true.mp hm _ h)

theorem ungrouped_some {n : Int} {G vs : List Int} {v : Value} (hv : ∀ v ∈ vs, 0 ≤ v)
    (h : arjun.ungrouped.call [.int n, ints G, ints vs] = some v) :
    v = ints (vs.filter fun v => groupOf G v.natAbs = 0) ∧
      vs.Pairwise (fun v u => groupOf G v.natAbs ≠ 0 → groupOf G v.natAbs ≠ groupOf G u.natAbs) := by
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h3⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  cases h2
  obtain ⟨a, rfl⟩ : ∃ a, x = .list a := by
    obtain ⟨u, w, hu, hw, hx⟩ := op2_some hx
    cases hu; cases hw
    simp only [Op2.eval] at hx
    split at hx
    · cases hx
    · exact ⟨_, (Option.some.inj hx).symm⟩
  obtain ⟨a, w1, w2, rfl, -, hp⟩ := loop_inv (n := vs.length)
    (fun i e => ∃ a w1 w2, e = [.int n, ints G, ints vs, .list a, ints ((vs.take i).filter fun v => groupOf G v.natAbs = 0), w1, w2] ∧
      (∀ v ∈ vs.take i, groupOf G v.natAbs ≠ 0 → Value.get a (groupOf G v.natAbs) = some (.bool true)) ∧
      (vs.take i).Pairwise (fun v u => groupOf G v.natAbs ≠ 0 → groupOf G v.natAbs ≠ groupOf G u.natAbs))
    h3 (by ev []) ⟨a, _, _, rfl, by simp, by simp⟩ (by
      rintro i e e' hi ⟨a, w1, w2, rfl, hs, hp⟩ h
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨x, hx, rfl⟩ := set_some h1
      have h0 : vs[i] = (vs[i].natAbs : Int) := by have := hv _ (List.getElem_mem hi); omega
      ev_at hx [get_ints hi]
      rw [h0] at hx
      have hx := group_some hx
      subst hx
      rw [List.take_succ_eq_append_getElem hi]
      rcases ite_some h with ⟨hq, h⟩ | ⟨hq, h⟩
      · ev_at hq []
        obtain ⟨x, hx, rfl⟩ := push_some h rfl
        ev_at hx [get_ints hi]
        subst hx
        refine ⟨a, .int i, .int (groupOf G vs[i].natAbs), ?_, fun v h h' => ?_, ?_⟩
        · rw [List.filter_append, List.filter_cons_of_pos (by simpa using hq), List.filter_nil, ints_snoc]; rfl
        · rcases List.mem_append.mp h with h | h
          · exact hs v h h'
          · cases List.mem_singleton.mp h; exact absurd hq h'
        · rw [List.pairwise_append]
          refine ⟨hp, by simp, fun v h u hu h' => ?_⟩
          cases List.mem_singleton.mp hu
          rw [hq]; exact h'
      · ev_at hq []
        obtain ⟨e1, h1, h⟩ := seq_some h
        obtain ⟨hn, rfl⟩ := require_some h1
        have hn := not_true hn
        ev_at hn []
        obtain ⟨v, j, b, hv', hj, hput, rfl⟩ := put_some h rfl
        cases hv'; cases hj
        refine ⟨b, .int i, .int (groupOf G vs[i].natAbs), ?_, fun v h h' => ?_, ?_⟩
        · rw [List.filter_append, List.filter_cons_of_neg (by simpa using hq), List.filter_nil, List.append_nil]; rfl
        · rw [hput.2]
          split
          · rfl
          · rename_i hne
            rcases List.mem_append.mp h with h | h
            · exact hs v h h'
            · cases List.mem_singleton.mp h; exact absurd rfl hne
        · rw [List.pairwise_append]
          refine ⟨hp, by simp, fun v h u hu h' e => ?_⟩
          cases List.mem_singleton.mp hu
          have := hs v h h'
          rw [e, hn] at this
          cases this)
  rw [List.take_length] at hp hr
  exact ⟨(Option.some.inj hr).symm, hp⟩

include hF hR in
theorem flips_ok : Keeps C arjun.flips arjun.flips.call := by
  intro args v ha h
  refine (reduced_iff hR).mpr ?_
  match args, ha with
  | [x, y, z, w], ha =>
  obtain ⟨hx, hy, hz, hw, -⟩ := ha
  obtain ⟨n, cs, ds, hc, hd, hf, rfl⟩ := (implied_iff hF).mp hx
  obtain ⟨n1, cs1, vs, rfl⟩ := problem_ok.mp hy
  obtain ⟨G, rfl⟩ := (ints_ok _).mp hz
  obtain ⟨by_, rfl⟩ := (ints_ok _).mp hw
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h3⟩ := seq_some h
  cases h1
  obtain ⟨hq, rfl⟩ := require_some h2
  obtain ⟨hq, q3⟩ := and_true hq
  obtain ⟨q1, q2⟩ := and_true hq
  obtain ⟨rfl, rfl⟩ := same_cnf (n := n) (cs := cs) q1 rfl rfl
  have hv := vars_some rfl q2 rfl
  rw [eval_call (run := arjun.flippable.call) rfl (vs := [.list #[cnfValue n cs1, cls ds], ints G, ints by_]) rfl] at q3
  have hflip := flippable_some hc hd q3
  obtain ⟨x, hx, rfl⟩ := set_some h3
  obtain ⟨rfl, hp⟩ := ungrouped_some (fun v h => by have := (hv v h).1; omega)
    ((eval_call (run := arjun.ungrouped.call) rfl (vs := [.int n, ints G, ints vs]) rfl).symm.trans hx)
  have hw : Components.Vars n (vs.filter fun v => groupOf G v.natAbs = 0) := fun v h => hv v (List.mem_filter.mp h).1
  have hle : (vs.filter fun v => groupOf G v.natAbs = 0).length ≤ vs.length := List.length_filter_le _ _
  refine ⟨n, cs1, vs, n, cs1, _, vs.length - (vs.filter fun v => groupOf G v.natAbs = 0).length, hc, hv, hc, hw, ?_, ?_⟩
  · have := projected_flips hc (fun w hw σ hσ => hflip σ (hf σ hσ) w hw hσ) vs [] hv (by simp) hp
    simpa using this
  · refine Option.some.inj (hr.symm.trans ?_)
    ev [arjun.flips, problemValue]
    omega

/-! `left`, `chain`, `back` -/

include hR in
theorem left_ok : Keeps C arjun.left arjun.left.call := by
  intro args v ha h
  match args, ha with
  | [x], ha =>
    obtain ⟨n, cs, vs, m, ds, ws, k, -, -, -, -, -, rfl⟩ := (reduced_iff hR).mp ha.1
    cases h
    exact problem_ok.mpr ⟨_, _, _, rfl⟩

include hR in
theorem chain_ok : Keeps C arjun.chain arjun.chain.call := by
  intro args v ha h
  refine (reduced_iff hR).mpr ?_
  obtain ⟨x, y, rfl, hx, hy⟩ := promised2 ha
  obtain ⟨n1, c1, v1, m1, d1, w1, k1, a1, a2, a3, a4, l1, rfl⟩ := (reduced_iff hR).mp hx
  obtain ⟨n2, c2, v2, m2, d2, w2, k2, b1, b2, b3, b4, l2, rfl⟩ := (reduced_iff hR).mp hy
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨hq, rfl⟩ := require_some h
  obtain ⟨e1, rfl, rfl⟩ := same_problem (n := m1) (cs := d1) (vs := w1) (m := n2) (ds := c2) (ws := v2) hq rfl rfl
  cases Int.ofNat.inj e1
  exact ⟨_, _, _, _, _, _, k1 + k2, a1, a2, b3, b4, by rw [l1, l2, Nat.pow_add, Nat.mul_assoc], (Option.some.inj hr).symm⟩

include hN hR in
theorem back_ok : Keeps C arjun.back arjun.back.call := by
  intro args v ha h
  refine (counted_iff hN).mpr ?_
  obtain ⟨x, y, rfl, hx, hy⟩ := promised2 ha
  obtain ⟨n1, c1, v1, m1, d1, w1, k, a1, a2, a3, a4, l1, rfl⟩ := (reduced_iff hR).mp hx
  obtain ⟨n2, c2, v2, -, -, rfl⟩ := (counted_iff hN).mp hy
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨hq, rfl⟩ := require_some h
  obtain ⟨e1, rfl, rfl⟩ := same_problem (n := n2) (cs := c2) (vs := v2) (m := m1) (ds := d1) (ws := w1) hq rfl rfl
  cases Int.ofNat.inj e1
  refine ⟨_, _, _, a1, a2, ?_⟩
  refine Option.some.inj (hr.symm.trans ?_)
  have hb : Op1.eval .bit (.int k) = some (.int (2 ^ k : Nat)) := op_bit _
  rw [l1, Int.natCast_mul]
  simp only [arjun.back, Expr.eval, List.cons_append, List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, op_get, get0, get1, get2,
    List.getElem?_toArray, op_push, hb, op_mul]
  rfl

theorem admitted : arjun.lib.Admitted := by
  intro i f run hf hr hc
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 27 | 28 | 29 | 30
  | 31 | 35 | 36 | 37 | 38 | 39 | 44 | 47 | 48 | 49 | 55 | 57 | 60 | 61 | 62 => cases hf; cases hc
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
  | _ + 67 => cases hf

end Cert.Arjun
