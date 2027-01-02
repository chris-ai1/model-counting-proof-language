import Diagrams.Proof.Admitted
import Horn.Proof.Facts
import Horn.Proof.Math
/-
What the helper functions of `horn.lib` compute: those that the invariant of `Horn` calls. `Rows.lean` has the least assignment
and the loop over all assignments.
-/
namespace Cert.Horn
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Diagrams

set_option linter.unusedSimpArgs false

load_library horn

variable {C : Calls}

/-! A loop with a value that each round changes -/

theorem range_fold_succ {β} (f : Nat → β → β) (b : β) (k : Nat) :
    (List.range (k + 1)).foldl (fun b k => f k b) b = f k ((List.range k).foldl (fun b k => f k b) b) := by
  rw [List.range_succ, List.foldl_append]; rfl

/-- As `loop_total`, where the rounds change a value in Lean, and `P` says how it is kept in the variables. -/
theorem loop_acc {β} (f : Nat → β → β) (P : β → Env → Prop) {s bound body env} {n : Nat} (b0 : β)
    (hb : bound.eval C env = some (.int n)) (h0 : P b0 env)
    (hs : ∀ k b e, k < n → P b e → ∃ e', body.exec C (e.set s (.int k)) = some e' ∧ P (f k b) e') :
    ∃ env', Stmt.exec C env (.loop s bound body) = some env' ∧ P ((List.range n).foldl (fun b k => f k b) b0) env' := by
  obtain ⟨env', h, hp⟩ := loop_total (C := C) (s := s) (body := body) (env := env)
    (fun k e => P ((List.range k).foldl (fun b k => f k b) b0) e) hb (by simpa using h0) (by
      intro k e hk hp
      obtain ⟨e', h1, h2⟩ := hs k _ e hk hp
      exact ⟨e', h1, by rw [range_fold_succ]; exact h2⟩)
  exact ⟨env', h, hp⟩

theorem fold_and (g : Nat → Bool) (n : Nat) (b : Bool) :
    (List.range n).foldl (fun b k => b && g k) b = (b && (List.range n).all g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range_fold_succ, ih, List.range_succ, List.all_append]
    simp [Bool.and_assoc]

theorem getD_eq {α} {xs : List α} {i : Nat} {d : α} (h : i < xs.length) : xs.getD i d = xs[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- Element `i` of a list of numbers, or 0. A definition of its own, so that `simp` leaves it as it is. -/
def iget (xs : List Int) (i : Nat) : Int := xs.getD i 0
/-- Element `i` of a list of lists, or the empty list. -/
def lget (xs : List (List Int)) (i : Nat) : List Int := xs.getD i []

theorem iget_eq {xs : List Int} {i : Nat} (h : i < xs.length) : iget xs i = xs[i] := getD_eq h
theorem lget_eq {xs : List (List Int)} {i : Nat} (h : i < xs.length) : lget xs i = xs[i] := getD_eq h

theorem get_ints' {c : List Int} {k : Nat} (h : k < c.length) : Op2.eval .get (ints c) (.int k) = some (.int (iget c k)) := by
  rw [get_ints h, iget_eq h]

theorem get_cls' {cs : List (List Int)} {k : Nat} (h : k < cs.length) : Op2.eval .get (cls cs) (.int k) = some (ints (lget cs k)) := by
  rw [get_cls h, lget_eq h]

/-! `gatesOk` -/

def gateB (G : Nat) (lit : List Int) (v : Nat) : Bool :=
  (decide (iget lit v = 0) || decide (iget lit v = v) || decide (iget lit v = -(v : Int))) &&
    decide (G.testBit v = !decide (iget lit v = 0))

def gatesOkB (n : Nat) (lit : List Int) (G : Nat) : Bool :=
  decide (lit.length = n + 1) && decide (G < 2 ^ (n + 1)) && decide (iget lit 0 = 0) && (List.range lit.length).all (gateB G lit)

theorem get0' {c : List Int} (h : 0 < c.length) : Op2.eval .get (ints c) (.int 0) = some (.int (iget c 0)) := get_ints' h

theorem ite_yes {c : Expr} {a b : Stmt} {env e} (hc : c.eval C env = some (.bool true)) (h : a.exec C env = some e) :
    (Stmt.ite c a b).exec C env = some e := by
  simp only [Stmt.exec, hc, h]

theorem ite_no {c : Expr} {a b : Stmt} {env e} (hc : c.eval C env = some (.bool false)) (h : b.exec C env = some e) :
    (Stmt.ite c a b).exec C env = some e := by
  simp only [Stmt.exec, hc, h]

theorem bit_succ (n : Nat) : Op1.eval .bit (.int ((n : Int) + 1)) = some (.int (2 ^ (n + 1) : Nat)) := by
  have := op_bit (n + 1); push_cast at this ⊢; exact this

theorem gatesOk_run (n : Nat) (lit : List Int) (G : Nat) :
    horn.gatesOk.call [.int n, ints lit, .int G] = some (.bool (gatesOkB n lit G)) := by
  have cHas : horn.gatesOk.calls[components.has.pos]? = some components.has.call := rfl
  by_cases hl : lit.length = n + 1 ∧ G < 2 ^ (n + 1)
  · have h0 : 0 < lit.length := by omega
    obtain ⟨env, h1, hp⟩ := loop_acc (C := horn.gatesOk.calls) (n := lit.length) (s := 4) (bound := .op1 .len (.var 1))
      (body := (((horn.gatesOk.body.nth 1).yes).nth 1).round)
      (env := [.int n, ints lit, .int G, .bool (decide (iget lit 0 = 0)), .int 0])
      (fun k b => b && gateB G lit k) (fun b e => ∃ w, e = [.int n, ints lit, .int G, .bool b, w]) _
      (by ev []) ⟨_, rfl⟩ (by
        rintro k b e hk ⟨w, rfl⟩
        refine ⟨_, ?_, .int k, rfl⟩
        ev [horn.gatesOk, Stmt.nth, Stmt.drop, Stmt.yes, Stmt.round, Stmt.exec, update, Value.put, get_ints' hk, cHas, has_run, gateB]
        simp [Bool.and_assoc])
    obtain ⟨w, rfl⟩ := hp
    have hG : (G : Int) < 2 ^ (n + 1) := by exact_mod_cast hl.2
    refine call_run (seq_run (e := [.int n, ints lit, .int G, .bool true, .int 0]) ?_ (ite_yes ?_ (seq_run ?_ h1))) ?_
    · rw [exec_put]; ev [horn.gatesOk, List.replicate, hl.1, bit_succ, hG]
    · rfl
    · rw [exec_put]; ev [get0' h0]
    · rw [fold_and]; ev [horn.gatesOk, gatesOkB, hl.1, hl.2]
  · refine call_run (seq_run (e := [.int n, ints lit, .int G, .bool false, .int 0]) ?_ (ite_no rfl rfl)) ?_
    · rw [exec_put]; ev [horn.gatesOk, List.replicate, bit_succ]
      intro h1; have : ¬ G < 2 ^ (n + 1) := fun h => hl ⟨by omega, h⟩
      exact_mod_cast Nat.le_of_not_lt this
    · ev [horn.gatesOk, gatesOkB, bit_succ]
      intro h1 h; exact absurd ⟨h1, h⟩ hl

/-! `forces` -/

/-- What `forces` checks for a literal `l` that is not the forced literal of `v`. -/
def otherB (lit : List Int) (forcing : List (List Int)) (place : List Int) (v : Nat) (l : Int) : Bool :=
  !decide (iget lit l.natAbs = l) &&
    (if !decide (iget lit l.natAbs = 0) && decide (0 < (lget forcing l.natAbs).length) then
      decide (iget place l.natAbs < iget place v) else true)

def forcesB (lit : List Int) (forcing : List (List Int)) (place : List Int) (v : Nat) (c : List Int) : Bool :=
  c.all (fun l => decide (l = iget lit v) || otherB lit forcing place v l) && c.any (fun l => decide (l = iget lit v))

theorem get_abs {xs : List Int} {l : Int} (h : l.natAbs < xs.length) :
    Op2.eval .get (ints xs) (.int (l.natAbs : Int)) = some (.int (iget xs l.natAbs)) := get_ints' h

theorem get_cls_abs {xs : List (List Int)} {l : Int} (h : l.natAbs < xs.length) :
    Op2.eval .get (cls xs) (.int (l.natAbs : Int)) = some (ints (lget xs l.natAbs)) := get_cls' h

theorem neg_abs {l : Int} (h : l < 0) : -l = (l.natAbs : Int) := by omega

theorem take_all_succ {α} (p : α → Bool) {xs : List α} {k : Nat} (h : k < xs.length) :
    (xs.take (k + 1)).all p = ((xs.take k).all p && p xs[k]) := by
  rw [List.take_succ_eq_append_getElem h, List.all_append]; simp

theorem take_any_succ {α} (p : α → Bool) {xs : List α} {k : Nat} (h : k < xs.length) :
    (xs.take (k + 1)).any p = ((xs.take k).any p || p xs[k]) := by
  rw [List.take_succ_eq_append_getElem h, List.any_append]; simp

theorem forces_run {n : Nat} {lit : List Int} {forcing : List (List Int)} {place : List Int} {v : Nat} {c : List Int}
    (hl : lit.length = n + 1) (hf : forcing.length = n + 1) (hp : place.length = n + 1) (hv : v ≤ n) (hc : Scope n c) :
    horn.forces.call [ints lit, cls forcing, ints place, .int v, ints c] = some (.bool (forcesB lit forcing place v c)) := by
  obtain ⟨env, h1, w7, w8, w9, rfl⟩ := loop_total (C := horn.forces.calls) (n := c.length) (s := 7) (bound := .op1 .len (.var 4))
    (body := (horn.forces.body.nth 2).round)
    (env := [ints lit, cls forcing, ints place, .int v, ints c, .bool true, .bool false, .int 0, .int 0, .int 0])
    (fun k e => ∃ w7 w8 w9, e = [ints lit, cls forcing, ints place, .int v, ints c,
      .bool ((c.take k).all (fun l => decide (l = iget lit v) || otherB lit forcing place v l)),
      .bool ((c.take k).any (fun l => decide (l = iget lit v))), w7, w8, w9])
    (by ev []) ⟨.int 0, .int 0, .int 0, by simp⟩ (by
      rintro k e hk ⟨w7, w8, w9, rfl⟩
      have hs := hc _ (List.getElem_mem hk)
      have ga := get_abs (xs := lit) (l := c[k]) (by omega)
      have gf := get_cls_abs (xs := forcing) (l := c[k]) (by omega)
      have gp := get_abs (xs := place) (l := c[k]) (by omega)
      have gv := get_ints' (c := lit) (k := v) (by omega)
      have gpv := get_ints' (c := place) (k := v) (by omega)
      refine ⟨_, ?_, .int k, .int c[k], .int c[k].natAbs, rfl⟩
      rw [take_all_succ _ hk, take_any_succ _ hk]
      generalize (c.take k).all (fun l => decide (l = iget lit v) || otherB lit forcing place v l) = ok
      generalize (c.take k).any (fun l => decide (l = iget lit v)) = found
      have gc := get_ints hk
      generalize c[k] = l at *
      have hu : (if l < 0 then 0 + -1 * l else l) = (l.natAbs : Int) := by split <;> omega
      by_cases hneg : l < 0
      · have e := neg_abs hneg
        by_cases hh : l = iget lit v
        · ev [horn.forces, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, update, Value.put, gc, hneg, e, hh.symm, ga, gf, gp, gv, gpv]
        · ev [horn.forces, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, update, Value.put, gc, hneg, e, hh, ga, gf, gp, gv, gpv, otherB]
          cases ok <;> by_cases h1 : iget lit l.natAbs = l <;> by_cases h2 : iget lit l.natAbs = 0 <;>
            by_cases h3 : 0 < (lget forcing l.natAbs).length <;> simp [h1, h2, h3]
      · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ l by omega)
        simp only [Int.natAbs_natCast] at ga gf gp
        by_cases hh : (m : Int) = iget lit v
        · ev [horn.forces, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, update, Value.put, gc, hneg, hh.symm, ga, gf, gp, gv, gpv]
        · ev [horn.forces, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, update, Value.put, gc, hneg, hh, ga, gf, gp, gv, gpv, otherB]
          cases ok <;> by_cases h1 : iget lit m = m <;> by_cases h2 : iget lit m = 0 <;>
            by_cases h3 : 0 < (lget forcing m).length <;> simp [h1, h2, h3])
  refine call_run (seq_run rfl (seq_run rfl h1)) ?_
  ev [horn.forces, forcesB]

/-! `forcedBy` and `forcingOk` -/

theorem get_int_cls {cs : List (List Int)} {j : Int} (h0 : 0 ≤ j) (h : j < cs.length) :
    Op2.eval .get (cls cs) (.int j) = some (ints (lget cs j.toNat)) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  exact get_cls' (by omega)

theorem get_int_ints {cs : List Int} {j : Int} (h0 : 0 ≤ j) (h : j < cs.length) :
    Op2.eval .get (ints cs) (.int j) = some (.int (iget cs j.toNat)) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  exact get_ints' (by omega)

/-- Clause number `j` of those of gate `v`. -/
def clauseOkB (cs : List (List Int)) (lit : List Int) (forcing : List (List Int)) (place : List Int) (v : Nat) (j : Int) : Bool :=
  if 0 ≤ j ∧ j < cs.length then forcesB lit forcing place v (lget cs j.toNat) else false

def placedB (order place : List Int) (v : Nat) : Bool :=
  if 0 ≤ iget place v ∧ iget place v < order.length then decide (iget order (iget place v).toNat = v) else false

def forcedByB (cs : List (List Int)) (lit : List Int) (forcing : List (List Int)) (order place : List Int) (v : Nat) : Bool :=
  if 0 < (lget forcing v).length then placedB order place v && (lget forcing v).all (clauseOkB cs lit forcing place v) else true

theorem forcedBy_run {n : Nat} {cs : List (List Int)} {lit : List Int} {forcing : List (List Int)} {order place : List Int} {v : Nat}
    (hc : InScope n cs) (hl : lit.length = n + 1) (hf : forcing.length = n + 1) (hp : place.length = n + 1) (hv : v ≤ n) :
    horn.forcedBy.call [cnfValue n cs, ints lit, cls forcing, ints order, ints place, .int v] =
      some (.bool (forcedByB cs lit forcing order place v)) := by
  have cForces : horn.forcedBy.calls[horn.forces.pos]? = some horn.forces.call := rfl
  have gf := get_cls' (cs := forcing) (k := v) (by omega)
  have gp := get_ints' (c := place) (k := v) (by omega)
  let E (a b c : Value) : Env := [cnfValue n cs, ints lit, cls forcing, ints order, ints place, .int v, ints (lget forcing v), a, b, c]
  by_cases h0 : 0 < (lget forcing v).length
  · -- the place of v
    have hpl : ∃ x, ∀ (rest : Stmt) e', rest.exec horn.forcedBy.calls (E (.bool true) (.bool (placedB order place v)) x) = some e' →
        (Stmt.seq (.set 8 noPath (.op2 .and (.op1 .not (.op2 .lt (.op2 .get (.var 4) (.var 5)) (.const (.int 0))))
          (.op2 .lt (.op2 .get (.var 4) (.var 5)) (.op1 .len (.var 3)))))
        (.seq (.ite (.var 8) (.set 8 noPath (.op2 .eq (.op2 .get (.var 3) (.op2 .get (.var 4) (.var 5))) (.var 5))) .skip) rest)).exec
          horn.forcedBy.calls (E (.bool true) (.int 0) (.int 0)) = some e' := by
      refine ⟨.int 0, fun rest e' hr' => ?_⟩
      by_cases hr : 0 ≤ iget place v ∧ iget place v < order.length
      · have go := get_int_ints (cs := order) hr.1 hr.2
        ev [E, Stmt.exec, noPath, update, Value.put, gp, go, placedB, hr, show ¬ iget place v < 0 by omega]
        simpa [E, placedB, hr] using hr'
      · have hb : (!decide (iget place v < 0) && decide (iget place v < (order.length : Int))) = false := by
          simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not]; omega
        ev [E, Stmt.exec, noPath, update, Value.put, gp, placedB, hr, hb]
        simpa [E, placedB, hr] using hr'
    obtain ⟨x, hpl⟩ := hpl
    by_cases hq : placedB order place v = true
    · obtain ⟨env, h1, a, b, rfl⟩ := loop_total (C := horn.forcedBy.calls) (n := (lget forcing v).length) (s := 9) (bound := .op1 .len (.var 6))
        (body := ((((horn.forcedBy.body.nth 2).yes).nth 3).yes).round)
        (env := E (.bool true) (.bool true) x)
        (fun k e => ∃ a b, e = E (.bool (((lget forcing v).take k).all (clauseOkB cs lit forcing place v))) a b)
        (by ev [E]) ⟨.bool true, x, by simp [E]⟩ (by
          rintro k e hk ⟨a, b, rfl⟩
          have gj := get_ints (c := lget forcing v) hk
          refine ⟨E (.bool (((lget forcing v).take (k + 1)).all (clauseOkB cs lit forcing place v)))
            (.bool (clauseOkB cs lit forcing place v (lget forcing v)[k])) (.int k), ?_, _, _, rfl⟩
          rw [take_all_succ _ hk]
          generalize ((lget forcing v).take k).all (clauseOkB cs lit forcing place v) = acc
          generalize (lget forcing v)[k] = j at *
          by_cases hr : 0 ≤ j ∧ j < cs.length
          · have gc := get_int_cls (cs := cs) hr.1 hr.2
            have hm : lget cs j.toNat ∈ cs := by rw [lget_eq (by omega)]; exact List.getElem_mem _
            ev [E, horn.forcedBy, Stmt.nth, Stmt.drop, Stmt.yes, Stmt.round, Stmt.exec, noPath, update, Value.put, gj, gc, cForces,
              forces_run hl hf hp hv (hc _ hm), clauseOkB, hr, show ¬ j < 0 by omega]
          · have hb : (!decide (j < 0) && decide (j < (cs.length : Int))) = false := by
              simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not]; omega
            ev [E, horn.forcedBy, Stmt.nth, Stmt.drop, Stmt.yes, Stmt.round, Stmt.exec, noPath, update, Value.put, gj, clauseOkB, hr, hb])
      refine call_run (seq_run (e := E (.int 0) (.int 0) (.int 0)) ?_ (seq_run (e := E (.bool true) (.int 0) (.int 0)) ?_
        (ite_yes ?_ (hpl _ _ (seq_run (e := E (.bool true) (.bool true) x) ?_ (ite_yes ?_ h1)))))) ?_
      · rw [exec_put]; ev [E, horn.forcedBy, List.replicate, gf]
      · rw [exec_put]; ev [E]
      · ev [E, gf, h0]
      · rw [exec_put]; ev [E, hq]
      · rfl
      · ev [E, horn.forcedBy, forcedByB, h0, hq]
    · have hq : placedB order place v = false := by simpa using hq
      refine call_run (seq_run (e := E (.int 0) (.int 0) (.int 0)) ?_ (seq_run (e := E (.bool true) (.int 0) (.int 0)) ?_
        (ite_yes ?_ (hpl _ _ (seq_run (e := E (.bool false) (.bool false) x) ?_ (ite_no ?_ rfl)))))) ?_
      · rw [exec_put]; ev [E, horn.forcedBy, List.replicate, gf]
      · rw [exec_put]; ev [E]
      · ev [E, gf, h0]
      · rw [exec_put]; ev [E, hq]
      · rfl
      · ev [E, horn.forcedBy, forcedByB, h0, hq]
  · refine call_run (seq_run (e := E (.int 0) (.int 0) (.int 0)) ?_ (seq_run (e := E (.bool true) (.int 0) (.int 0)) ?_
      (ite_no ?_ rfl))) ?_
    · rw [exec_put]; ev [E, horn.forcedBy, List.replicate, gf]
    · rw [exec_put]; ev [E]
    · ev [E, gf]; simpa using h0
    · ev [E, horn.forcedBy, forcedByB, h0]

def orderB (n : Nat) (lit order place : List Int) (k : Nat) : Bool :=
  if 0 < iget order k ∧ iget order k ≤ n then
    decide (iget place (iget order k).toNat = k) && !decide (iget lit (iget order k).toNat = 0)
  else false

def forcingOkB (n : Nat) (cs : List (List Int)) (lit : List Int) (forcing : List (List Int)) (order place : List Int) : Bool :=
  decide (lit.length = n + 1) && decide (forcing.length = n + 1) && decide (place.length = n + 1) &&
    (List.range order.length).all (orderB n lit order place) && (List.range forcing.length).all (forcedByB cs lit forcing order place)

theorem forcingOk_run {n : Nat} {cs : List (List Int)} (hc : InScope n cs) (lit : List Int) (forcing : List (List Int)) (order place : List Int) :
    horn.forcingOk.call [cnfValue n cs, ints lit, cls forcing, ints order, ints place] =
      some (.bool (forcingOkB n cs lit forcing order place)) := by
  have cForcedBy : horn.forcingOk.calls[horn.forcedBy.pos]? = some horn.forcedBy.call := rfl
  let E (a b c d : Value) : Env := [cnfValue n cs, ints lit, cls forcing, ints order, ints place, .int n, a, b, c, d]
  by_cases hl : lit.length = n + 1 ∧ forcing.length = n + 1 ∧ place.length = n + 1
  · obtain ⟨hl, hf, hp⟩ := hl
    obtain ⟨env, h1, hp1⟩ := loop_acc (C := horn.forcingOk.calls) (n := order.length) (s := 7) (bound := .op1 .len (.var 3))
      (body := (((horn.forcingOk.body.nth 2).yes).nth 0).round)
      (env := E (.bool true) (.int 0) (.int 0) (.int 0))
      (fun k b => b && orderB n lit order place k) (fun b e => ∃ x y z, e = E (.bool b) x y z) _
      (by ev [E]) ⟨_, _, _, rfl⟩ (by
        rintro k b e hk ⟨x, y, z, rfl⟩
        have go := get_ints' (c := order) hk
        refine ⟨_, ?_, .int k, .int (iget order k), .bool (orderB n lit order place k), rfl⟩
        by_cases hr : 0 < iget order k ∧ iget order k ≤ n
        · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ iget order k by omega)
          have gp := get_ints' (c := place) (k := m) (by omega)
          have gl := get_ints' (c := lit) (k := m) (by omega)
          rw [hm] at go hr ⊢
          ev [E, horn.forcingOk, Stmt.nth, Stmt.drop, Stmt.yes, Stmt.round, Stmt.exec, noPath, update, Value.put, go, gp, gl, orderB, hr,
            show ¬ (n : Int) < m by omega, show (0 : Int) < m by omega, show 0 < m by omega, hm, show (m : Int) ≤ n by omega]
        · have hb : (decide (0 < iget order k) && !decide ((n : Int) < iget order k)) = false := by
            simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not]; omega
          ev [E, horn.forcingOk, Stmt.nth, Stmt.drop, Stmt.yes, Stmt.round, Stmt.exec, noPath, update, Value.put, go, orderB, hr, hb])
    obtain ⟨x, y, z, rfl⟩ := hp1
    obtain ⟨env, h2, hp2⟩ := loop_acc (C := horn.forcingOk.calls) (n := forcing.length) (s := 8) (bound := .op1 .len (.var 2))
      (body := (((horn.forcingOk.body.nth 2).yes).nth 1).round)
      (env := E (.bool ((List.range order.length).foldl (fun b k => b && orderB n lit order place k) true)) x y z)
      (fun k b => b && forcedByB cs lit forcing order place k) (fun b e => ∃ x y z, e = E (.bool b) x y z) _
      (by ev [E]) ⟨_, _, _, rfl⟩ (by
        rintro k b e hk ⟨x, y, z, rfl⟩
        refine ⟨_, ?_, x, .int k, z, rfl⟩
        ev [E, horn.forcingOk, Stmt.nth, Stmt.drop, Stmt.yes, Stmt.round, Stmt.exec, noPath, update, Value.put, cForcedBy,
          forcedBy_run hc hl hf hp (show k ≤ n by omega)])
    obtain ⟨x', y', z', rfl⟩ := hp2
    refine call_run (seq_run (e := E (.int 0) (.int 0) (.int 0) (.int 0)) ?_ (seq_run (e := E (.bool true) (.int 0) (.int 0) (.int 0)) ?_
      (ite_yes ?_ (seq_run h1 h2)))) ?_
    · rw [exec_put]; ev [E, horn.forcingOk, List.replicate]
    · rw [exec_put]; ev [E, hl, hf, hp]
    · rfl
    · rw [fold_and, fold_and]; ev [E, horn.forcingOk, forcingOkB, hl, hf, hp]
  · have hb : (decide ((lit.length : Int) = n + 1) && decide ((forcing.length : Int) = n + 1) && decide ((place.length : Int) = n + 1)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    refine call_run (seq_run (e := E (.int 0) (.int 0) (.int 0) (.int 0)) ?_ (seq_run (e := E (.bool false) (.int 0) (.int 0) (.int 0)) ?_
      (ite_no rfl rfl))) ?_
    · rw [exec_put]; ev [E, horn.forcingOk, List.replicate]
    · rw [exec_put]; ev [E, hb]
    · ev [E, horn.forcingOk, forcingOkB]; omega

/-! The least assignment: `fires`, `stepGate`, `least` -/

def toGates (cs : List (List Int)) (lit : List Int) (forcing : List (List Int)) (order place : List Int) : Gates :=
  ⟨cs, fun v => iget lit v, fun v => (lget forcing v).map Int.toNat, order.map Int.toNat, fun v => (iget place v).toNat⟩

theorem fires_run {n : Nat} {c : List Int} {l : Int} {b : List Bool} (hb : b.length = n + 1) (hc : Scope n c) :
    horn.fires.call [ints c, .int l, rowValue b] = some (.bool (c.all fun m => decide (m = l) || !lit (ofRow b) m)) := by
  have cLitHolds : horn.fires.calls[cnf.litHolds.pos]? = some cnf.litHolds.call := rfl
  obtain ⟨env, h1, w, rfl⟩ := loop_total (C := horn.fires.calls) (n := c.length) (s := 4) (bound := .op1 .len (.var 0))
    (body := (horn.fires.body.nth 1).round)
    (env := [ints c, .int l, rowValue b, .bool true, .int 0])
    (fun k e => ∃ w, e = [ints c, .int l, rowValue b, .bool ((c.take k).all fun m => decide (m = l) || !lit (ofRow b) m), w])
    (by ev []) ⟨.int 0, by simp⟩ (by
      rintro k e hk ⟨w, rfl⟩
      refine ⟨_, ?_, .int k, rfl⟩
      rw [take_all_succ _ hk]
      have hl := litHolds_run (l := c[k]) hb (hc _ (List.getElem_mem hk)).2
      by_cases e : c[k] = l
      · ev [horn.fires, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, noPath, update, Value.put, get_ints hk, e]
      · ev [horn.fires, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, noPath, update, Value.put, get_ints hk, e, cLitHolds, hl])
  refine call_run (seq_run rfl h1) ?_
  ev [horn.fires]

theorem fire_eq (G : Gates) (τ : Assignment) (y : Nat) (c : List Int) :
    (c.all fun m => decide (m = G.forced y) || !lit τ m) = G.fire τ y c := rfl

variable {cs : List (List Int)} {lit : List Int} {forcing : List (List Int)} {order place : List Int}

theorem stepGate_run {n : Nat} (hc : InScope n cs) {cl : List Int} {v : Nat} {b : List Bool} (hb : b.length = n + 1) (hv : v ≤ n) (hlv : v < lit.length)
    (hcl : ∀ j ∈ cl, 0 ≤ j ∧ j < cs.length) :
    ∃ b', horn.stepGate.call [cnfValue n cs, ints lit, ints cl, .int v, rowValue b] = some (rowValue b') ∧ b'.length = n + 1 ∧
      ofRow b' = (cl.map Int.toNat).foldl ((toGates cs lit forcing order place).stepClause v) (ofRow b) := by
  have cFires : horn.stepGate.calls[horn.fires.pos]? = some horn.fires.call := rfl
  let G := toGates cs lit forcing order place
  obtain ⟨env, h1, w, b', rfl, hl, ho⟩ := loop_total (C := horn.stepGate.calls) (n := cl.length) (s := 5) (bound := .op1 .len (.var 2))
    (body := horn.stepGate.body.round)
    (env := [cnfValue n cs, ints lit, ints cl, .int v, rowValue b, .int 0])
    (fun k e => ∃ w b', e = [cnfValue n cs, ints lit, ints cl, .int v, rowValue b', w] ∧ b'.length = n + 1 ∧
      ofRow b' = ((cl.take k).map Int.toNat).foldl (G.stepClause v) (ofRow b))
    (by ev []) ⟨.int 0, b, by simp, hb, by simp⟩ (by
      rintro k e hk ⟨w, b', rfl, hl, ho⟩
      obtain ⟨h0, hlt⟩ := hcl _ (List.getElem_mem hk)
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h0
      have hm' : m < cs.length := by omega
      have gc := get_cls' (cs := cs) hm'
      have gl := get_ints' (c := lit) (k := v) hlv
      have hf := fires_run (c := lget cs m) (l := iget lit v) hl (hc _ (by rw [lget_eq hm']; exact List.getElem_mem _))
      have ecl : G.cl m = lget cs m := rfl
      have hs : ((cl.take (k + 1)).map Int.toNat).foldl (G.stepClause v) (ofRow b) = G.stepClause v (ofRow b') m := by
        rw [List.take_succ_eq_append_getElem hk, List.map_append, List.foldl_append, ← ho, hm]; simp
      replace hf : horn.fires.call [ints (lget cs m), .int (iget lit v), rowValue b'] = some (.bool (G.fire (ofRow b') v (lget cs m))) := hf
      cases hfire : G.fire (ofRow b') v (lget cs m)
      · refine ⟨_, ?_, .int k, b', rfl, hl, by rw [hs]; simp [Gates.stepClause, ecl, hfire]⟩
        rw [hfire] at hf
        ev [horn.stepGate, Stmt.round, Stmt.exec, noPath, update, Value.put, get_ints hk, hm, gc, cFires, hf, gl]
      · refine ⟨_, ?_, .int k, b'.set v (decide (0 < iget lit v)), rfl, by simpa using hl,
          by rw [hs, ofRow_set _ _ _ (by omega)]; simp [Gates.stepClause, ecl, hfire]; rfl⟩
        rw [hfire] at hf
        ev [horn.stepGate, Stmt.round, Stmt.exec, noPath, update, Value.put, get_ints hk, hm, gc, cFires, hf, gl,
          row_put _ (show v < b'.length by omega)])
  refine ⟨b', call_run h1 rfl, hl, by rw [ho, List.take_length]⟩

theorem least_run {n : Nat} (hc : InScope n cs) (hl : lit.length = n + 1) (hf : forcing.length = n + 1)
    (ho : ∀ k < order.length, 0 < iget order k ∧ iget order k ≤ n) (hcl : ∀ v ≤ n, ∀ j ∈ lget forcing v, 0 ≤ j ∧ j < cs.length)
    {a : List Bool} (ha : a.length = n + 1) :
    ∃ b, horn.least.call [cnfValue n cs, ints lit, cls forcing, ints order, rowValue a] = some (rowValue b) ∧ b.length = n + 1 ∧
      ofRow b = (toGates cs lit forcing order place).least (ofRow a) := by
  have cStepGate : horn.least.calls[horn.stepGate.pos]? = some horn.stepGate.call := rfl
  let G := toGates cs lit forcing order place
  let σ := ofRow a
  obtain ⟨env, h1, b1, w6, w7, rfl, hl1, hb1⟩ := loop_total (C := horn.least.calls) (n := lit.length) (s := 6) (bound := .op1 .len (.var 1))
    (body := (horn.least.body.nth 1).round)
    (env := [cnfValue n cs, ints lit, cls forcing, ints order, rowValue a, rowValue a, .int 0, .int 0])
    (fun k e => ∃ b w6 w7, e = [cnfValue n cs, ints lit, cls forcing, ints order, rowValue a, rowValue b, w6, w7] ∧
      b.length = n + 1 ∧ ∀ w, ofRow b w = if w < k then G.base σ w else σ w)
    (by ev []) ⟨a, .int 0, .int 0, rfl, ha, fun w => by simp; rfl⟩ (by
      rintro k e hk ⟨b, w6, w7, rfl, hlb, hb⟩
      have gl := get_ints' (c := lit) hk
      have gbase : G.base σ k = if 0 < iget lit k then false else if iget lit k < 0 then true else σ k := rfl
      by_cases hpos : 0 < iget lit k
      · refine ⟨_, ?_, b.set k false, .int k, w7, rfl, by simpa using hlb, fun w => ?_⟩
        · ev [horn.least, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, noPath, update, Value.put, gl, hpos,
            show ¬ iget lit k < 0 by omega, row_put _ (show k < b.length by omega)]
        · rw [ofRow_set _ _ _ (by omega)]
          unfold upd
          by_cases e : w = k
          · subst e; simp [gbase, hpos]
          · rw [ifn e, hb w]; by_cases h' : w < k <;> simp [h', show w < k + 1 ↔ w < k by omega]
      · by_cases hneg : iget lit k < 0
        · refine ⟨_, ?_, b.set k true, .int k, w7, rfl, by simpa using hlb, fun w => ?_⟩
          · ev [horn.least, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, noPath, update, Value.put, gl, hpos, hneg,
              row_put _ (show k < b.length by omega)]
          · rw [ofRow_set _ _ _ (by omega)]
            unfold upd
            by_cases e : w = k
            · subst e; simp [gbase, hpos, hneg]
            · rw [ifn e, hb w]; by_cases h' : w < k <;> simp [h', show w < k + 1 ↔ w < k by omega]
        · refine ⟨_, ?_, b, .int k, w7, rfl, hlb, fun w => ?_⟩
          · ev [horn.least, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, noPath, update, Value.put, gl, hpos, hneg]
          · rw [hb w]
            by_cases e : w = k
            · subst e; simp [gbase, hpos, hneg]
            · by_cases h' : w < k <;> simp [h', show w < k + 1 ↔ w < k by omega])
  have hbase : ofRow b1 = G.base σ := by
    funext w
    rw [hb1 w]
    split
    · rfl
    · have hw : lit.length ≤ w := by omega
      have e1 : iget lit w = 0 := by simp [iget, List.getD_eq_getElem?_getD, List.getElem?_eq_none hw]
      have e2 : σ w = false := by simp [σ, ofRow, List.getD_eq_getElem?_getD, List.getElem?_eq_none (show a.length ≤ w by omega)]
      show σ w = G.base σ w
      simp [Gates.base, G, toGates, e1]
  obtain ⟨env, h2, b2, w6, w7, rfl, hl2, hb2⟩ := loop_total (C := horn.least.calls) (n := order.length) (s := 7) (bound := .op1 .len (.var 3))
    (body := (horn.least.body.nth 2).round)
    (env := [cnfValue n cs, ints lit, cls forcing, ints order, rowValue a, rowValue b1, w6, w7])
    (fun k e => ∃ b w6 w7, e = [cnfValue n cs, ints lit, cls forcing, ints order, rowValue a, rowValue b, w6, w7] ∧
      b.length = n + 1 ∧ ofRow b = G.run ((order.take k).map Int.toNat) (G.base σ))
    (by ev []) ⟨b1, w6, w7, rfl, hl1, by simp [Gates.run, hbase]⟩ (by
      rintro k e hk ⟨b, w6, w7, rfl, hlb, hb⟩
      obtain ⟨h1, h2⟩ := ho k hk
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ iget order k by omega)
      have go := get_ints' (c := order) hk
      rw [hm] at go
      have gf := get_cls' (cs := forcing) (k := m) (by omega)
      obtain ⟨b', hs, hl', ho'⟩ := stepGate_run (lit := lit) (forcing := forcing) (order := order) (place := place) hc hlb
        (show m ≤ n by omega) (by omega) (hcl m (by omega))
      refine ⟨_, ?_, b', .int m, .int k, rfl, hl', ?_⟩
      · ev [horn.least, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, noPath, update, Value.put, go, gf, cStepGate, hs]
      · rw [ho', hb, List.take_succ_eq_append_getElem hk, List.map_append, Gates.run, Gates.run, List.foldl_append]
        have : order[k].toNat = m := by rw [← iget_eq hk, hm]; simp
        simp [this]; rfl)
  refine ⟨b2, call_run (seq_run rfl (seq_run h1 h2)) rfl, hl2, ?_⟩
  rw [hb2, List.take_length]; rfl

/-! Facts and parts as data -/

/-- A fact as it is written. -/
structure RFact where
  both : Bool
  a : Int
  b : Int
  v : Int
  r : Int
  lo : Int
  hi : Int

/-- A part as it is written. -/
structure RPart where
  vars : Int
  clauseSet : Int
  bad : Int

def factV (s : RFact) : Value := .list #[.bool s.both, .int s.a, .int s.b, .int s.v, .int s.r, .int s.lo, .int s.hi]
def factsV (fs : List RFact) : Value := .list (fs.map factV).toArray
def partV (q : RPart) : Value := .list #[.int q.vars, .int q.clauseSet, .int q.bad]
def partsV (ps : List RPart) : Value := .list (ps.map partV).toArray

def dfact : RFact := ⟨false, 0, 0, 0, 0, 0, 0⟩
def dpart : RPart := ⟨0, 0, 0⟩
def fget (fs : List RFact) (i : Nat) : RFact := fs.getD i dfact
def pget (ps : List RPart) (i : Nat) : RPart := ps.getD i dpart

theorem len_facts (fs : List RFact) : Op1.eval .len (factsV fs) = some (.int fs.length) := by simp [Op1.eval, factsV]
theorem len_parts (ps : List RPart) : Op1.eval .len (partsV ps) = some (.int ps.length) := by simp [Op1.eval, partsV]
theorem get_facts {fs : List RFact} {k : Nat} (h : k < fs.length) : Op2.eval .get (factsV fs) (.int k) = some (factV (fget fs k)) := by
  rw [factsV, op_get, get_map _ _ h, fget, getD_eq h]
theorem get_parts {ps : List RPart} {k : Nat} (h : k < ps.length) : Op2.eval .get (partsV ps) (.int k) = some (partV (pget ps k)) := by
  rw [partsV, op_get, get_map _ _ h, pget, getD_eq h]
theorem fact0 (s : RFact) : Op2.eval .get (factV s) (.int 0) = some (.bool s.both) := rfl
theorem fact1 (s : RFact) : Op2.eval .get (factV s) (.int 1) = some (.int s.a) := rfl
theorem fact2 (s : RFact) : Op2.eval .get (factV s) (.int 2) = some (.int s.b) := rfl
theorem fact3 (s : RFact) : Op2.eval .get (factV s) (.int 3) = some (.int s.v) := rfl
theorem fact4 (s : RFact) : Op2.eval .get (factV s) (.int 4) = some (.int s.r) := rfl
theorem fact5 (s : RFact) : Op2.eval .get (factV s) (.int 5) = some (.int s.lo) := rfl
theorem fact6 (s : RFact) : Op2.eval .get (factV s) (.int 6) = some (.int s.hi) := rfl
theorem part0 (q : RPart) : Op2.eval .get (partV q) (.int 0) = some (.int q.vars) := rfl
theorem part1 (q : RPart) : Op2.eval .get (partV q) (.int 1) = some (.int q.clauseSet) := rfl
theorem part2 (q : RPart) : Op2.eval .get (partV q) (.int 2) = some (.int q.bad) := rfl

theorem get_facts_int {fs : List RFact} {k : Int} (h0 : 0 ≤ k) (h : k < fs.length) :
    Op2.eval .get (factsV fs) (.int k) = some (factV (fget fs k.toNat)) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  exact get_facts (by omega)

theorem fact_ok (v : Value) : horn.Fact.Ok C v ↔ ∃ s, v = factV s := by
  constructor
  · rintro ⟨x1, _, rfl, ⟨a, rfl⟩, x2, _, e1, ⟨b, rfl⟩, x3, _, e2, ⟨c, rfl⟩, x4, _, e3, ⟨d, rfl⟩, x5, _, e4, ⟨e, rfl⟩, x6, _, e5, ⟨f, rfl⟩,
      x7, _, e6, ⟨g, rfl⟩, e7⟩
    cases e1; cases e2; cases e3; cases e4; cases e5; cases e6; cases e7
    exact ⟨⟨a, b, c, d, e, f, g⟩, rfl⟩
  · rintro ⟨⟨a, b, c, d, e, f, g⟩, rfl⟩
    exact ⟨_, _, rfl, ⟨a, rfl⟩, _, _, rfl, ⟨b, rfl⟩, _, _, rfl, ⟨c, rfl⟩, _, _, rfl, ⟨d, rfl⟩, _, _, rfl, ⟨e, rfl⟩, _, _, rfl, ⟨f, rfl⟩,
      _, _, rfl, ⟨g, rfl⟩, rfl⟩

theorem facts_ok (v : Value) : (Ty.list horn.Fact).Ok C v ↔ ∃ fs, v = factsV fs := list_ok fact_ok v

theorem part_ok (v : Value) : horn.Part.Ok C v ↔ ∃ q, v = partV q := by
  constructor
  · rintro ⟨x1, _, rfl, ⟨a, rfl⟩, x2, _, e1, ⟨b, rfl⟩, x3, _, e2, ⟨c, rfl⟩, e3⟩
    cases e1; cases e2; cases e3
    exact ⟨⟨a, b, c⟩, rfl⟩
  · rintro ⟨⟨a, b, c⟩, rfl⟩
    exact ⟨_, _, rfl, ⟨a, rfl⟩, _, _, rfl, ⟨b, rfl⟩, _, _, rfl, ⟨c, rfl⟩, rfl⟩

theorem parts_ok (v : Value) : (Ty.list horn.Part).Ok C v ↔ ∃ ps, v = partsV ps := list_ok part_ok v

/-! `nodesOk` -/

def rget (ds : List Raw) (i : Nat) : Raw := ds.getD i (0, 0, 0)

theorem get_nodes' {ds : List Raw} {k : Nat} (h : k < ds.length) : Op2.eval .get (nodesV ds) (.int k) = some (nodeV (rget ds k)) := by
  rw [get_nodes h, rget, getD_eq h]

def nodeOkB (n : Int) (lit : List Int) (i : Nat) (d : Raw) : Bool :=
  if i < 2 then decide (d.1 = 0)
  else if 0 < d.1 ∧ d.1 ≤ n ∧ 0 ≤ d.2.1 ∧ d.2.1 < i ∧ 0 ≤ d.2.2 ∧ d.2.2 < i then decide (iget lit d.1.toNat = 0) else false

/-- The nodes `ds`, which come at the place `start` of the list. -/
def nodesOkB (n : Int) (lit : List Int) (ds : List Raw) (start : Nat) : Bool :=
  (List.range ds.length).all fun j => nodeOkB n lit (start + j) (rget ds j)

theorem nodesOk_run {n : Nat} {lit : List Int} (hl : lit.length = n + 1) (ds : List Raw) (start : Nat) :
    horn.nodesOk.call [.int n, ints lit, nodesV ds, .int start] = some (.bool (nodesOkB n lit ds start)) := by
  obtain ⟨env, h1, hp⟩ := loop_acc (C := horn.nodesOk.calls) (n := ds.length) (s := 5)
    (bound := .op1 .len (.var 2))
    (body := (horn.nodesOk.body.nth 1).round)
    (env := [.int n, ints lit, nodesV ds, .int start, .bool true, .int 0, .int 0, .int 0, .int 0])
    (fun j b => b && nodeOkB n lit (start + j) (rget ds j)) (fun b e => ∃ x y z w, e = [.int n, ints lit, nodesV ds, .int start, .bool b, x, y, z, w]) _
    (by ev [len_nodes]) ⟨_, _, _, _, rfl⟩ (by
      rintro j b e hj ⟨x, y, z, w, rfl⟩
      have gd := get_nodes' hj
      obtain ⟨v, lo, hi', hd⟩ : ∃ v lo hi', rget ds j = (v, lo, hi') := ⟨_, _, _, rfl⟩
      rw [hd] at gd ⊢
      by_cases h2 : start + j < 2
      · refine ⟨_, ?_, .int j, .int ((start : Int) + j), nodeV (v, lo, hi'), w, rfl⟩
        have h2' : ((start : Int) + j) < 2 := by omega
        ev [horn.nodesOk, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, noPath, update, Value.put, gd, node0, node1, node2, h2, h2',
          nodeOkB]
      · have h2' : ¬ ((start : Int) + j) < 2 := by omega
        by_cases hc : 0 < v ∧ v ≤ n ∧ 0 ≤ lo ∧ lo < (start : Int) + j ∧ 0 ≤ hi' ∧ hi' < (start : Int) + j
        · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ v by omega)
          have gl := get_ints' (c := lit) (k := m) (by omega)
          subst hm
          refine ⟨_, ?_, .int j, .int ((start : Int) + j), nodeV ((m : Int), lo, hi'), .bool (nodeOkB n lit (start + j) ((m : Int), lo, hi')), rfl⟩
          have q1 : 0 < m := by omega
          have q2 : ¬ n < m := by omega
          have q3 : ¬ lo < 0 := by omega
          have q4 : lo < (start : Int) + j := by omega
          have q5 : ¬ hi' < 0 := by omega
          have q6 : hi' < (start : Int) + j := by omega
          ev [horn.nodesOk, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, noPath, update, Value.put, gd, node0, node1, node2, h2, h2',
            nodeOkB, gl, q1, q2, q3, q4, q5, q6, hc]
        · refine ⟨_, ?_, .int j, .int ((start : Int) + j), nodeV (v, lo, hi'), .bool false, rfl⟩
          have hb : (decide (0 < v) && !decide ((n : Int) < v) && !decide (lo < 0) && decide (lo < (start : Int) + j) &&
              !decide (hi' < 0) && decide (hi' < (start : Int) + j)) = false := by
            simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not]; omega
          ev [horn.nodesOk, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, noPath, update, Value.put, gd, node0, node1, node2, h2, h2',
            nodeOkB, hb, hc])
  obtain ⟨x, y, z, w, rfl⟩ := hp
  refine call_run (seq_run rfl h1) ?_
  rw [fold_and]; ev [horn.nodesOk, nodesOkB]

/-! `factOk` and `factsOk` -/

theorem nn (m : Nat) : ((m : Int) < 0) = False := by simp

def plainB (s : RFact) : Bool :=
  if s.both then
    (decide (s.a = 0) || decide (s.b = 0)) && decide (s.r = 0) || decide (s.a = 1) && decide (s.r = s.b) ||
      decide (s.b = 1) && decide (s.r = s.a) || decide (s.a = s.b) && decide (s.r = s.a)
  else
    (decide (s.a = 1) || decide (s.b = 1)) && decide (s.r = 1) || decide (s.a = 0) && decide (s.r = s.b) ||
      decide (s.b = 0) && decide (s.r = s.a) || decide (s.a = s.b) && decide (s.r = s.a)

/-- Fact `l` is the one for what `s` becomes once its variable has the value `t`. -/
def sideB (ds : List Raw) (s l : RFact) (t : Bool) : Bool :=
  decide (l.both = s.both) &&
    (decide (l.a = belowI ds s.a.toNat s.v t) && decide (l.b = belowI ds s.b.toNat s.v t) ||
      decide (l.a = belowI ds s.b.toNat s.v t) && decide (l.b = belowI ds s.a.toNat s.v t)) &&
    decide (l.r = belowI ds s.r.toNat s.v t)

def factOkB (ds : List Raw) (fs : List RFact) (k : Nat) : Bool :=
  let s := fget fs k
  if 0 ≤ s.a ∧ s.a < ds.length ∧ 0 ≤ s.b ∧ s.b < ds.length ∧ 0 ≤ s.r ∧ s.r < ds.length then
    if s.v = 0 then plainB s
    else if 0 ≤ s.lo ∧ s.lo < k ∧ 0 ≤ s.hi ∧ s.hi < k then
      sideB ds s (fget fs s.lo.toNat) false && sideB ds s (fget fs s.hi.toNat) true
    else false
  else false

theorem factOk_run {ds : List Raw} {fs : List RFact} {k : Nat} (hk : k < fs.length) :
    horn.factOk.call [nodesV ds, factsV fs, .int k] = some (.bool (factOkB ds fs k)) := by
  have cBelow : horn.factOk.calls[diagrams.below.pos]? = some diagrams.below.call := rfl
  have gs := get_facts hk
  obtain ⟨both, a, b, v, r, lo, hi, hs⟩ : ∃ both a b v r lo hi, fget fs k = ⟨both, a, b, v, r, lo, hi⟩ := ⟨_, _, _, _, _, _, _, rfl⟩
  rw [hs] at gs
  unfold horn.factOk.call Fn.run
  by_cases hr : 0 ≤ a ∧ a < ds.length ∧ 0 ≤ b ∧ b < ds.length ∧ 0 ≤ r ∧ r < ds.length
  · obtain ⟨A, rfl⟩ := Int.eq_ofNat_of_zero_le hr.1
    obtain ⟨B, rfl⟩ := Int.eq_ofNat_of_zero_le hr.2.2.1
    obtain ⟨R, rfl⟩ := Int.eq_ofNat_of_zero_le hr.2.2.2.2.1
    have hA : A < ds.length := by omega
    have hB : B < ds.length := by omega
    have hR : R < ds.length := by omega
    by_cases hv : v = 0
    · subst hv
      cases both
      · ev [horn.factOk, Stmt.exec, noPath, update, Value.put, List.replicate, len_nodes, nn, gs, fact0, fact1, fact2, fact3, fact4, fact5, fact6,
          factOkB, hs, hA, hB, hR, plainB]
      · ev [horn.factOk, Stmt.exec, noPath, update, Value.put, List.replicate, len_nodes, nn, gs, fact0, fact1, fact2, fact3, fact4, fact5, fact6,
          factOkB, hs, hA, hB, hR, plainB]
    · by_cases hl : 0 ≤ lo ∧ lo < k ∧ 0 ≤ hi ∧ hi < k
      · obtain ⟨L, rfl⟩ := Int.eq_ofNat_of_zero_le hl.1
        obtain ⟨H, rfl⟩ := Int.eq_ofNat_of_zero_le hl.2.2.1
        have gl := get_facts (fs := fs) (k := L) (by omega)
        have gh := get_facts (fs := fs) (k := H) (by omega)
        have hL : L < k := by omega
        have hH : H < k := by omega
        ev [horn.factOk, Stmt.exec, noPath, update, Value.put, List.replicate, len_nodes, nn, gs, fact0, fact1, fact2, fact3, fact4, fact5, fact6,
          factOkB, hs, hA, hB, hR, hv, hL, hH, gl, gh, cBelow, below_run _ _ hA, below_run _ _ hB, below_run _ _ hR, sideB]
        simp [Bool.and_assoc]
      · have hb : (!decide (lo < 0) && decide (lo < (k : Int)) && !decide (hi < 0) && decide (hi < (k : Int))) = false := by
          simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not]; omega
        ev [horn.factOk, Stmt.exec, noPath, update, Value.put, List.replicate, len_nodes, nn, gs, fact0, fact1, fact2, fact3, fact4, fact5, fact6,
          factOkB, hs, hA, hB, hR, hv, hb, hl]
  · have hb : (!decide (a < 0) && decide (a < (ds.length : Int)) && !decide (b < 0) && decide (b < (ds.length : Int)) &&
        !decide (r < 0) && decide (r < (ds.length : Int))) = false := by
      simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not]; omega
    ev [horn.factOk, Stmt.exec, noPath, update, Value.put, List.replicate, len_nodes, gs, fact0, fact1, fact2, fact3, fact4, fact5, fact6,
      factOkB, hs, hb, hr]

def factsOkB (ds : List Raw) (fs : List RFact) (start : Nat) : Bool :=
  (List.range (fs.length - start)).all fun j => factOkB ds fs (start + j)

theorem factsOk_run {ds : List Raw} {fs : List RFact} {start : Nat} (hs : start ≤ fs.length) :
    horn.factsOk.call [nodesV ds, factsV fs, .int start] = some (.bool (factsOkB ds fs start)) := by
  have cFactOk : horn.factsOk.calls[horn.factOk.pos]? = some horn.factOk.call := rfl
  obtain ⟨env, h1, hp⟩ := loop_acc (C := horn.factsOk.calls) (n := fs.length - start) (s := 4)
    (bound := .op2 .add (.op1 .len (.var 1)) (.op2 .mul (.const (.int (-1))) (.var 2)))
    (body := (horn.factsOk.body.nth 1).round)
    (env := [nodesV ds, factsV fs, .int start, .bool true, .int 0])
    (fun j b => b && factOkB ds fs (start + j)) (fun b e => ∃ w, e = [nodesV ds, factsV fs, .int start, .bool b, w]) _
    (by ev [len_facts]; omega) ⟨_, rfl⟩ (by
      rintro j b e hj ⟨w, rfl⟩
      have := factOk_run (ds := ds) (fs := fs) (k := start + j) (by omega)
      push_cast at this
      refine ⟨_, ?_, .int j, rfl⟩
      ev [horn.factsOk, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, noPath, update, Value.put, cFactOk, this])
  obtain ⟨w, rfl⟩ := hp
  refine call_run (seq_run rfl h1) ?_
  rw [fold_and]; ev [horn.factsOk, factsOkB]

/-! `gateShaped` -/

def funcB (lit fix func up : List Int) (size : Nat) (v : Nat) : Bool :=
  !decide (iget func v < 0) && decide (iget func v < size) && !decide (iget up v < 0) && decide (iget up v < size) &&
    (decide (iget fix v = 0) || (decide (iget fix v = v) || decide (iget fix v = -(v : Int))) && decide (iget lit v = 0))

def partB (size : Nat) (q : RPart) : Bool :=
  !decide (q.vars < 0) && !decide (q.clauseSet < 0) && !decide (q.bad < 0) && decide (q.bad < size)

def gateShapedB (n : Nat) (lit fix : List Int) (out : Nat) (func up : List Int) (size : Nat) (ps : List RPart) : Bool :=
  decide (lit.length = n + 1) && decide (fix.length = n + 1) && decide (func.length = n + 1) && decide (up.length = n + 1) &&
    decide (2 ≤ size) && decide (out < size) && (List.range func.length).all (funcB lit fix func up size) &&
    (List.range ps.length).all fun p => partB size (pget ps p)

theorem gateShaped_run (n : Nat) (lit fix : List Int) (out K : Nat) (func up : List Int) (size : Nat) (ps : List RPart) :
    horn.gateShaped.call [.int n, ints lit, ints fix, .int out, .int K, ints func, ints up, .int size, partsV ps] =
      some (.bool (gateShapedB n lit fix out func up size ps)) := by
  let E (a b c d : Value) : Env := [.int n, ints lit, ints fix, .int out, .int K, ints func, ints up, .int size, partsV ps, a, b, c, d]
  by_cases hl : lit.length = n + 1 ∧ fix.length = n + 1 ∧ func.length = n + 1 ∧ up.length = n + 1 ∧ 2 ≤ size ∧ out < size
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hl
    obtain ⟨env, e1, hp1⟩ := loop_acc (C := horn.gateShaped.calls) (n := func.length) (s := 10) (bound := .op1 .len (.var 5))
      (body := (((horn.gateShaped.body.nth 1).yes).nth 0).round)
      (env := E (.bool true) (.int 0) (.int 0) (.int 0))
      (fun k b => b && funcB lit fix func up size k) (fun b e => ∃ x y z, e = E (.bool b) x y z) _
      (by ev [E]) ⟨_, _, _, rfl⟩ (by
        rintro k b e hk ⟨x, y, z, rfl⟩
        refine ⟨_, ?_, .int k, y, z, rfl⟩
        ev [E, horn.gateShaped, Stmt.nth, Stmt.drop, Stmt.yes, Stmt.round, Stmt.exec, noPath, update, Value.put, funcB,
          get_ints' hk, get_ints' (show k < fix.length by omega), get_ints' (show k < up.length by omega), get_ints' (show k < lit.length by omega)]
        simp [Bool.and_assoc])
    obtain ⟨x, y, z, rfl⟩ := hp1
    obtain ⟨env, e2, hp2⟩ := loop_acc (C := horn.gateShaped.calls) (n := ps.length) (s := 11) (bound := .op1 .len (.var 8))
      (body := (((horn.gateShaped.body.nth 1).yes).nth 1).round)
      (env := E (.bool ((List.range func.length).foldl (fun b k => b && funcB lit fix func up size k) true)) x y z)
      (fun k b => b && partB size (pget ps k)) (fun b e => ∃ x y z, e = E (.bool b) x y z) _
      (by ev [E, len_parts]) ⟨_, _, _, rfl⟩ (by
        rintro k b e hk ⟨x, y, z, rfl⟩
        refine ⟨_, ?_, x, .int k, partV (pget ps k), rfl⟩
        ev [E, horn.gateShaped, Stmt.nth, Stmt.drop, Stmt.yes, Stmt.round, Stmt.exec, noPath, update, Value.put, partB,
          get_parts hk, part0, part1, part2]
        simp [Bool.and_assoc])
    obtain ⟨x', y', z', rfl⟩ := hp2
    refine call_run (seq_run (e := E (.bool true) (.int 0) (.int 0) (.int 0)) ?_ (ite_yes rfl (seq_run e1 e2))) ?_
    · rw [exec_put]; ev [E, horn.gateShaped, List.replicate, h1, h2, h3, h4, nn]; omega
    · rw [fold_and, fold_and]; ev [E, horn.gateShaped, gateShapedB, h1, h2, h3, h4, h5, h6]
  · refine call_run (seq_run (e := E (.bool false) (.int 0) (.int 0) (.int 0)) ?_ (ite_no rfl rfl)) ?_
    · rw [exec_put]; ev [E, horn.gateShaped, List.replicate, nn]; omega
    · ev [E, horn.gateShaped, gateShapedB]; omega

end Cert.Horn
