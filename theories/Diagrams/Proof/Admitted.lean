import Diagrams.Proof.Ok
/-
The proof of `diagrams.lib`: every function keeps the invariants. Those of `components.lib` are not proven again.
-/
namespace Cert.Diagrams
open Cert Cert.Count Cert.Cnf Cert.Components

set_option linter.unusedSimpArgs false

/-! Steps, as data -/

abbrev RawStep := Int × Int × Int × Int × Int × Int
abbrev RawMove := Int × Int × Int × Int

def stepV (s : RawStep) : Value := .list #[.int s.1, .int s.2.1, .int s.2.2.1, .int s.2.2.2.1, .int s.2.2.2.2.1, .int s.2.2.2.2.2]
def stepsV (ss : List RawStep) : Value := .list (ss.map stepV).toArray
def moveV (s : RawMove) : Value := .list #[.int s.1, .int s.2.1, .int s.2.2.1, .int s.2.2.2]
def movesV (ss : List RawMove) : Value := .list (ss.map moveV).toArray

theorem len_steps (ss : List RawStep) : Op1.eval .len (stepsV ss) = some (.int ss.length) := by simp [Op1.eval, stepsV]
theorem len_moves (ss : List RawMove) : Op1.eval .len (movesV ss) = some (.int ss.length) := by simp [Op1.eval, movesV]
theorem get_steps {ss : List RawStep} {k : Nat} (h : k < ss.length) : Op2.eval .get (stepsV ss) (.int k) = some (stepV ss[k]) := get_map _ _ h
theorem get_moves {ss : List RawMove} {k : Nat} (h : k < ss.length) : Op2.eval .get (movesV ss) (.int k) = some (moveV ss[k]) := get_map _ _ h
theorem step0 (s : RawStep) : Op2.eval .get (stepV s) (.int 0) = some (.int s.1) := rfl
theorem step1 (s : RawStep) : Op2.eval .get (stepV s) (.int 1) = some (.int s.2.1) := rfl
theorem step2 (s : RawStep) : Op2.eval .get (stepV s) (.int 2) = some (.int s.2.2.1) := rfl
theorem step3 (s : RawStep) : Op2.eval .get (stepV s) (.int 3) = some (.int s.2.2.2.1) := rfl
theorem step4 (s : RawStep) : Op2.eval .get (stepV s) (.int 4) = some (.int s.2.2.2.2.1) := rfl
theorem step5 (s : RawStep) : Op2.eval .get (stepV s) (.int 5) = some (.int s.2.2.2.2.2) := rfl
theorem move0 (s : RawMove) : Op2.eval .get (moveV s) (.int 0) = some (.int s.1) := rfl
theorem move1 (s : RawMove) : Op2.eval .get (moveV s) (.int 1) = some (.int s.2.1) := rfl
theorem move2 (s : RawMove) : Op2.eval .get (moveV s) (.int 2) = some (.int s.2.2.1) := rfl
theorem move3 (s : RawMove) : Op2.eval .get (moveV s) (.int 3) = some (.int s.2.2.2) := rfl

/-- Reading a list of data of one form -/
theorem map_get {α} {f : α → Value} {xs : List α} {i v} (h : Op2.eval .get (.list (xs.map f).toArray) i = some v) :
    ∃ m : Nat, i = .int m ∧ ∃ x, xs[m]? = some x ∧ v = f x := by
  obtain ⟨ys, m, e, rfl, h⟩ := get_some h
  cases e
  rw [List.getElem?_toArray, List.getElem?_map] at h
  cases hb : xs[m]? with
  | none => rw [hb] at h; cases h
  | some b => rw [hb] at h; cases h; exact ⟨m, rfl, b, hb, rfl⟩

variable {C : Calls}

theorem step_ok (v : Value) : diagrams.Step.Ok C v ↔ ∃ s, v = stepV s := by
  constructor
  · rintro ⟨x1, _, rfl, ⟨a, rfl⟩, x2, _, e1, ⟨b, rfl⟩, x3, _, e2, ⟨c, rfl⟩, x4, _, e3, ⟨d, rfl⟩, x5, _, e4, ⟨e, rfl⟩, x6, _, e5, ⟨f, rfl⟩, e6⟩
    cases e1; cases e2; cases e3; cases e4; cases e5; cases e6
    exact ⟨(a, b, c, d, e, f), rfl⟩
  · rintro ⟨⟨a, b, c, d, e, f⟩, rfl⟩
    exact ⟨_, _, rfl, ⟨a, rfl⟩, _, _, rfl, ⟨b, rfl⟩, _, _, rfl, ⟨c, rfl⟩, _, _, rfl, ⟨d, rfl⟩, _, _, rfl, ⟨e, rfl⟩, _, _, rfl, ⟨f, rfl⟩, rfl⟩

theorem steps_ok (v : Value) : (Ty.list diagrams.Step).Ok C v ↔ ∃ ss, v = stepsV ss := list_ok step_ok v

theorem move_ok (v : Value) : diagrams.Move.Ok C v ↔ ∃ s, v = moveV s := by
  constructor
  · rintro ⟨x1, _, rfl, ⟨a, rfl⟩, x2, _, e1, ⟨b, rfl⟩, x3, _, e2, ⟨c, rfl⟩, x4, _, e3, ⟨d, rfl⟩, e4⟩
    cases e1; cases e2; cases e3; cases e4
    exact ⟨(a, b, c, d), rfl⟩
  · rintro ⟨⟨a, b, c, d⟩, rfl⟩
    exact ⟨_, _, rfl, ⟨a, rfl⟩, _, _, rfl, ⟨b, rfl⟩, _, _, rfl, ⟨c, rfl⟩, _, _, rfl, ⟨d, rfl⟩, rfl⟩

theorem moves_ok (v : Value) : (Ty.list diagrams.Move).Ok C v ↔ ∃ ss, v = movesV ss := list_ok move_ok v

/-! `below` -/

/-- What `below` of the library gives, on the numbers as they are written. -/
def belowI (ds : List Raw) (a : Nat) (v : Int) (b : Bool) : Int :=
  if (ds.getD a (0, 0, 0)).1 = v then (if b then (ds.getD a (0, 0, 0)).2.2 else (ds.getD a (0, 0, 0)).2.1) else a

theorem below_run {ds : List Raw} {a : Nat} (v : Int) (b : Bool) (h : a < ds.length) :
    diagrams.below.call [nodesV ds, .int a, .int v, .bool b] = some (.int (belowI ds a v b)) := by
  have hg : ds.getD a (0, 0, 0) = ds[a] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  unfold diagrams.below.call Fn.run diagrams.below belowI
  rw [hg]
  by_cases e : ds[a].1 = v
  · cases b <;> ev [Stmt.exec, List.replicate, update, Value.put, get_nodes h, node0, node1, node2, e]
  · cases b <;> ev [Stmt.exec, List.replicate, update, Value.put, get_nodes h, node0, node1, node2, e]

theorem below_some {ds : List Raw} {a v : Int} {b : Bool} {x : Value} (h : diagrams.below.call [nodesV ds, .int a, .int v, .bool b] = some x) :
    ∃ a' : Nat, a = a' ∧ a' < ds.length ∧ x = .int (belowI ds a' v b) := by
  obtain ⟨env, h1, -⟩ := call_some h
  obtain ⟨e1, h1, -⟩ := seq_some h1
  obtain ⟨y, hy, -⟩ := set_some h1
  obtain ⟨p, q, hp, hq, hg⟩ := op2_some hy
  cases hp; cases hq
  obtain ⟨m, hm, d, hd, -⟩ := map_get hg
  cases hm
  have hl : m < ds.length := by
    by_cases hl : m < ds.length
    · exact hl
    · rw [List.getElem?_eq_none (by omega)] at hd; cases hd
  exact ⟨m, rfl, hl, Option.some.inj (h.symm.trans (below_run v b hl))⟩

/-- The variable of a step, as a natural number. One below 0 is no variable of a diagram, and so is `n + 1`. -/
def varN (n : Nat) (v : Int) : Nat := if v = 0 then 0 else if 0 < v then v.toNat else n + 1

theorem varN_zero {n : Nat} {v : Int} : varN n v = 0 ↔ v = 0 := by
  unfold varN
  split
  · simp [*]
  · split <;> omega

theorem belowI_eq {n : Nat} {ds : List Raw} {a : Nat} {v : Int} (b : Bool) (hs : shapedB n ds = true) (ha : a < ds.length) (hv : v ≠ 0) :
    belowI ds a v b = ((below (nds ds) a (varN n v) b : Nat) : Int) := by
  have hg : ds.getD a (0, 0, 0) = ds[a] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]
  have hg' : (nds ds).getD a (0, 0, 0) = (ds[a].1.toNat, ds[a].2.1.toNat, ds[a].2.2.toNat) := by
    simp [List.getD_eq_getElem?_getD, nds, List.getElem?_eq_getElem ha]
  unfold belowI below
  rw [hg, hg']
  by_cases h2 : 2 ≤ a
  · obtain ⟨w, lo, hi, e, hw, hwn, -, -⟩ := shapedB_inner hs ha h2
    rw [e]
    simp only [Int.toNat_natCast]
    have : (w : Int) = v ↔ w = varN n v := by
      unfold varN
      split
      · omega
      · split <;> omega
    by_cases e' : (w : Int) = v
    · rw [ifp e', ifp (this.mp e')]; cases b <;> rfl
    · rw [ifn e', ifn fun h => e' (this.mpr h)]
  · have := shapedB_node hs ha
    simp only [nodeB, show a < 2 by omega, ite_true, decide_eq_true_eq] at this
    have e' : ¬ ds[a].1 = v := by omega
    have e'' : ¬ ds[a].1.toNat = varN n v := by rw [this]; exact fun h => hv (varN_zero.mp h.symm)
    rw [ifn e', ifn e'']

theorem below_eq (hc : C[55]? = some diagrams.below.call) {ds : List Raw} {lhs args : Expr} {env : Env} {a v x : Int} {b : Bool}
    (h : (Expr.op2 .eq lhs (.call 55 args)).eval C env = some (.bool true)) (hl : lhs.eval C env = some (.int x))
    (ha : args.eval C env = some (.list ⟨[nodesV ds, .int a, .int v, .bool b]⟩)) :
    ∃ a' : Nat, a = a' ∧ a' < ds.length ∧ x = belowI ds a' v b := by
  obtain ⟨z, h1, h2⟩ := eq_true h
  rw [eval_call hc ha] at h2
  obtain ⟨a', e, hl', rfl⟩ := below_some h2
  exact ⟨a', e, hl', Value.int.inj (Option.some.inj (hl.symm.trans h1))⟩

/-! `combines` -/

/-- A step as the proofs see it. -/
def toSt (n : Nat) (s : RawStep) : St := ⟨s.1.toNat, s.2.1.toNat, varN n s.2.2.1, s.2.2.2.1.toNat, s.2.2.2.2.1.toNat, s.2.2.2.2.2.toNat⟩

theorem getElem?_lt {α} {xs : List α} {i : Nat} {x : α} (h : xs[i]? = some x) : ∃ hi : i < xs.length, xs[i] = x := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp h
  exact ⟨hi, e⟩

theorem combines_some {n : Nat} {xs ys ds : List Raw} {rx ry : Nat} {ss : List RawStep} {both : Bool} {v : Value}
    (hx : shapedB n xs = true) (hy : shapedB n ys = true)
    (h : diagrams.combines.call [.int n, nodesV xs, .int rx, nodesV ys, .int ry, nodesV ds, stepsV ss, .bool both] = some v) :
    ∃ root : Nat, v = .int root ∧ shapedB n ds = true ∧ root < ds.length ∧
      ∀ σ, ev (nds ds) σ root = op both (ev (nds xs) σ rx) (ev (nds ys) σ ry) := by
  have c47 : diagrams.combines.calls[47]? = some diagrams.shaped.call := rfl
  have c55 : diagrams.combines.calls[55]? = some diagrams.below.call := rfl
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  rw [eval_call c47 (vs := [.int n, nodesV ds]) rfl, shaped_run] at hq
  have hs := Value.bool.inj (Option.some.inj hq)
  have hl2 : 2 ≤ ds.length := by simpa using ((Bool.and_eq_true _ _).mp hs).1
  obtain ⟨e2, h1, h⟩ := seq_some h
  let E (w8 w9 w10 w11 w12 : Value) : Env :=
    [.int n, nodesV xs, .int rx, nodesV ys, .int ry, nodesV ds, stepsV ss, .bool both, w8, w9, w10, w11, w12]
  let P (j : Nat) (s : RawStep) : Prop :=
    StepOk both (nds xs) (nds ys) (nds ds) (ss.map (toSt n)) j (toSt n s) ∧ 0 ≤ s.2.2.2.1 ∧ s.2.2.2.1.toNat < ds.length
  obtain ⟨⟨w8, w9, w10, w11, w12, rfl⟩, hall⟩ := loop_inv (n := ss.length)
    (fun k e => (∃ w8 w9 w10 w11 w12, e = E w8 w9 w10 w11 w12) ∧ ∀ j (hj : j < ss.length), j < k → P j ss[j])
    h1 (by ev [len_steps]) ⟨⟨_, _, _, _, _, rfl⟩, fun j _ h => absurd h (Nat.not_lt_zero j)⟩ (by
      rintro k e e' hk ⟨⟨w8, w9, w10, w11, w12, rfl⟩, ih⟩ h
      suffices hgoal : (∃ w8 w9 w10 w11 w12, e' = E w8 w9 w10 w11 w12) ∧ P k ss[k] by
        refine ⟨hgoal.1, fun j hj hjk => ?_⟩
        by_cases e : j = k
        · subst e; exact hgoal.2
        · exact ih j hj (by omega)
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨x, hx', rfl⟩ := set_some h1
      obtain rfl : x = stepV ss[k] := Option.some.inj (hx'.symm.trans (by ev [E, get_steps hk]))
      obtain ⟨a, b, v, r, lo, hi, hsk⟩ : ∃ a b v r lo hi, ss[k] = (a, b, v, r, lo, hi) := ⟨_, _, _, _, _, _, rfl⟩
      rw [hsk] at h ⊢
      rcases ite_some h with ⟨hc, h⟩ | ⟨hc, h⟩
      · have hv : v = 0 := by ev_at hc [E, step2]; exact hc
        subst hv
        rcases ite_some h with ⟨hb, h⟩ | ⟨hb, h⟩
        · have : both = true := by ev_at hb [E]; exact hb
          subst this
          obtain ⟨hq, rfl⟩ := require_some h
          refine ⟨⟨.int k, stepV (a, b, 0, r, lo, hi), w10, w11, w12, by simp [E]⟩, ?_⟩
          ev_at hq [E, step0, step1, step3]
          simp only [P, StepOk, toSt, varN, ite_true]
          omega
        · have : both = false := by ev_at hb [E]; exact hb
          subst this
          obtain ⟨hq, rfl⟩ := require_some h
          refine ⟨⟨.int k, stepV (a, b, 0, r, lo, hi), w10, w11, w12, by simp [E]⟩, ?_⟩
          ev_at hq [E, step0, step1, step3]
          simp only [P, StepOk, toSt, varN, ite_true, Bool.false_eq_true, ite_false]
          omega
      · have hv : v ≠ 0 := by ev_at hc [E, step2]; exact hc
        obtain ⟨e2, h1, h⟩ := seq_some h
        obtain ⟨hq, rfl⟩ := require_some h1
        have hlt : lo < k ∧ hi < k := by ev_at hq [E, step4, step5]; exact hq
        obtain ⟨e3, h1, h⟩ := seq_some h
        obtain ⟨y, hy', rfl⟩ := set_some h1
        obtain ⟨p, q, hp, hq', hg⟩ := op2_some hy'
        obtain rfl : p = stepsV ss := Option.some.inj (hp.symm.trans (by ev [E]))
        obtain rfl : q = .int lo := Option.some.inj (hq'.symm.trans (by ev [E, step4]))
        obtain ⟨lo, hm, l, hl, rfl⟩ := map_get hg
        cases hm
        obtain ⟨hlo, rfl⟩ := getElem?_lt hl
        obtain ⟨e4, h1, h⟩ := seq_some h
        obtain ⟨y, hy', rfl⟩ := set_some h1
        obtain ⟨p, q, hp, hq', hg⟩ := op2_some hy'
        obtain rfl : p = stepsV ss := Option.some.inj (hp.symm.trans (by ev [E]))
        obtain rfl : q = .int hi := Option.some.inj (hq'.symm.trans (by ev [E, step5]))
        obtain ⟨hi, hm, l', hl', rfl⟩ := map_get hg
        cases hm
        obtain ⟨hhi, rfl⟩ := getElem?_lt hl'
        obtain ⟨e5, h1, h⟩ := seq_some h
        obtain ⟨hq1, rfl⟩ := require_some h1
        obtain ⟨hq2, rfl⟩ := require_some h
        obtain ⟨hq1, q3⟩ := and_true hq1
        obtain ⟨q1, q2⟩ := and_true hq1
        obtain ⟨hq2, q6⟩ := and_true hq2
        obtain ⟨q4, q5⟩ := and_true hq2
        obtain ⟨a, rfl, ha, ea⟩ := below_eq c55 q1 (x := ss[lo].1) (ds := xs) (a := a) (v := v) (b := false) (by ev [E, step0]) (by ev [E, step0, step2])
        obtain ⟨b, rfl, hb, eb⟩ := below_eq c55 q2 (x := ss[lo].2.1) (ds := ys) (a := b) (v := v) (b := false) (by ev [E, step1]) (by ev [E, step1, step2])
        obtain ⟨r, rfl, hr', er⟩ := below_eq c55 q3 (x := ss[lo].2.2.2.1) (ds := ds) (a := r) (v := v) (b := false) (by ev [E, step3]) (by ev [E, step3, step2])
        obtain ⟨a', e1, -, ea'⟩ := below_eq c55 q4 (x := ss[hi].1) (ds := xs) (a := a) (v := v) (b := true) (by ev [E, step0]) (by ev [E, step0, step2])
        obtain ⟨b', e2, -, eb'⟩ := below_eq c55 q5 (x := ss[hi].2.1) (ds := ys) (a := b) (v := v) (b := true) (by ev [E, step1]) (by ev [E, step1, step2])
        obtain ⟨r', e3, -, er'⟩ := below_eq c55 q6 (x := ss[hi].2.2.2.1) (ds := ds) (a := r) (v := v) (b := true) (by ev [E, step3]) (by ev [E, step3, step2])
        cases Int.ofNat.inj e1; cases Int.ofNat.inj e2; cases Int.ofNat.inj e3
        refine ⟨⟨.int k, stepV ((a : Int), (b : Int), v, (r : Int), (lo : Int), (hi : Int)), stepV ss[lo], stepV ss[hi], w12, by simp [E]⟩, ?_,
          Int.natCast_nonneg _, by simpa using hr'⟩
        simp only [StepOk, toSt, Int.toNat_natCast]
        have hv' : ¬ varN n v = 0 := fun h => hv (varN_zero.mp h)
        simp only [hv', ↓reduceIte]
        refine ⟨by simpa using ha, by simpa using hb, by simpa using hr', fun t => ?_⟩
        cases t
        · refine ⟨lo, by simpa using hlo, by omega, ?_, ?_, ?_⟩
          · simp only [List.getElem_map, toSt]; rw [ea, belowI_eq false hx ha hv]; simp
          · simp only [List.getElem_map, toSt]; rw [eb, belowI_eq false hy hb hv]; simp
          · simp only [List.getElem_map, toSt]; rw [er, belowI_eq false hs hr' hv]; simp
        · refine ⟨hi, by simpa using hhi, by omega, ?_, ?_, ?_⟩
          · simp only [List.getElem_map, toSt]; rw [ea', belowI_eq true hx ha hv]; simp
          · simp only [List.getElem_map, toSt]; rw [eb', belowI_eq true hy hb hv]; simp
          · simp only [List.getElem_map, toSt]; rw [er', belowI_eq true hs hr' hv]; simp)
  obtain ⟨e3, h1, h⟩ := seq_some h
  obtain ⟨y, hy', rfl⟩ := set_some h1
  obtain ⟨p, q, hp, hq', hg⟩ := op2_some hy'
  obtain rfl : p = stepsV ss := Option.some.inj (hp.symm.trans (by ev [E]))
  obtain ⟨m, -, last, hl, rfl⟩ := map_get hg
  obtain ⟨hm, rfl⟩ := getElem?_lt hl
  obtain ⟨hq, rfl⟩ := require_some h
  have hab : ss[m].1 = rx ∧ ss[m].2.1 = ry := by ev_at hq [E, step0, step1]; exact hq
  obtain ⟨hok, h0, hlt⟩ := hall m hm hm
  refine ⟨ss[m].2.2.2.1.toNat, ?_, hs, hlt, fun σ => ?_⟩
  · rw [Int.toNat_of_nonneg h0]
    exact Option.some.inj (hr.symm.trans (by ev [diagrams.combines, E, step3]))
  · have := combine_sound (shapedB_in hx).1 (shapedB_in hy).1 (shapedB_in hs).1 (ss := ss.map (toSt n)) (both := both)
      (fun k hk => by simpa using (hall k (by simpa using hk) (by simpa using hk)).1) σ m (by simpa using hm)
    simpa [toSt, hab.1, hab.2] using this

/-! The functions that return a relation -/

theorem get5 (a : Array Value) : Value.get a 5 = a[5]? := rfl
theorem get6 (a : Array Value) : Value.get a 6 = a[6]? := rfl
theorem get7 (a : Array Value) : Value.get a 7 = a[7]? := rfl

theorem promised4 {C : Calls} {t1 t2 t3 t4 : Ty} {args : List Value} (h : Promised C [t1, t2, t3, t4] args) :
    ∃ a b c d, args = [a, b, c, d] ∧ t1.Ok C a ∧ t2.Ok C b ∧ t3.Ok C c ∧ t4.Ok C d := by
  match args, h with
  | [a, b, c, d], h => exact ⟨a, b, c, d, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem join_pow (a v : Nat) : Op2.eval .or (.int a) (.int (2 ^ v)) = some (.int (a ||| 2 ^ v : Nat)) := by
  have := op_join a (2 ^ v)
  simpa using this

theorem same_val {a b : Expr} {env : Env} {x y : Value} (h : (Expr.op2 .eq a b).eval C env = some (.bool true))
    (ha : a.eval C env = some x) (hb : b.eval C env = some y) : x = y := by
  obtain ⟨z, h1, h2⟩ := eq_true h
  exact Option.some.inj ((ha.symm.trans h1).trans (h2.symm.trans hb))

theorem val_of {a : Expr} {env : Env} {x y : Value} (h : a.eval C env = some x) (ha : a.eval C env = some y) : y = x :=
  Option.some.inj (ha.symm.trans h)

theorem zero_meet {a b : Expr} {env : Env} {A B : Nat} (h : (Expr.op2 .eq (.op2 .and a b) (.const (.int 0))).eval C env = some (.bool true))
    (ha : a.eval C env = some (.int A)) (hb : b.eval C env = some (.int B)) : A &&& B = 0 := by
  obtain ⟨z, h1, h2⟩ := eq_true h
  rw [eval_op2 ha hb, op_meet] at h1
  rw [eval_const, ← h1] at h2
  have := Value.int.inj (Option.some.inj h2)
  omega

theorem or_full {n H H' : Nat} (h : H &&& full n = H) (h' : H' &&& full n = H') : (H ||| H') &&& full n = H ||| H' := by
  rw [Nat.and_or_distrib_right, h, h']

theorem bit_full {n v : Nat} (h1 : 1 ≤ v) (hn : v ≤ n) : 2 ^ v &&& full n = 2 ^ v := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, full_bit, Nat.testBit_two_pow]
  by_cases e : v = i
  · subst e; simp [h1, hn]
  · simp [e]

variable (hF : C[8]? = some components.Implied.invariant.call) (hP : C[20]? = some components.Component.invariant.call)
  (hR : C[51]? = some diagrams.Relation.invariant.call) (hCo : C[59]? = some diagrams.Cofactor.invariant.call)

include hF hR in
theorem ddTrue_keeps : Keeps C diagrams.ddTrue diagrams.ddTrue.call := by
  intro args v ha h
  refine (relation_iff hR).mpr ?_
  match args, ha with
  | [D, s, o, vs], ha =>
    obtain ⟨hD, ⟨S, rfl⟩, ⟨O, rfl⟩, hvs, -⟩ := ha
    obtain ⟨n, cs, ds, hc, -, -, rfl⟩ := (implied_iff hF).mp hD
    obtain ⟨vs, rfl⟩ := (ints_ok _).mp hvs
    obtain ⟨env, h, hr⟩ := call_some h
    obtain ⟨hq, rfl⟩ := require_some h
    obtain ⟨hq, h3⟩ := and_true hq
    obtain ⟨h1, h2⟩ := and_true hq
    obtain ⟨S, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h1)
    obtain ⟨O, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h2)
    have hSO := subset_some h3 rfl rfl
    have c16 : diagrams.ddTrue.calls[16]? = some components.setOf.call := rfl
    cases hset : components.setOf.call [.int n, ints vs] with
    | none => ev_at hr [diagrams.ddTrue, c16, hset, cnfValue]
    | some z =>
      obtain ⟨hv, rfl⟩ := setOf_some hset
      refine ⟨n, cs, S, O, setN vs, 0, 0, base.map raw, 1, hc, hSO, by simp, shapedB_of (base_shaped n), by simp [base],
        RelOk.top (by rw [nds_raw]; exact (base_shaped n).1), ?_⟩
      refine Option.some.inj (hr.symm.trans ?_)
      ev [diagrams.ddTrue, c16, hset, cnfValue, relV, nodesV, nodeV, base, raw]

include hR in
theorem ddAnd_keeps : Keeps C diagrams.ddAnd diagrams.ddAnd.call := by
  intro args v ha h
  refine (relation_iff hR).mpr ?_
  obtain ⟨x, y, nodes, steps, rfl, hx, hy, hn, hst⟩ := promised4 ha
  · obtain ⟨n, cs, S, O, V, K, H, xs, rx, hc, hSO, hH, hxs, hrx, hrel, rfl⟩ := (relation_iff hR).mp hx
    obtain ⟨n', cs', S', O', W, K', H', ys, ry, -, -, hH', hys, hry, hrel', rfl⟩ := (relation_iff hR).mp hy
    obtain ⟨ds, rfl⟩ := (nodes_ok _).mp hn
    obtain ⟨ss, rfl⟩ := (steps_ok _).mp hst
    obtain ⟨env, h, hr⟩ := call_some h
    obtain ⟨e1, h1, h⟩ := seq_some h
    obtain ⟨hq, rfl⟩ := require_some h1
    obtain ⟨hq, q3⟩ := and_true hq
    obtain ⟨q1, q2⟩ := and_true hq
    obtain ⟨e, e'⟩ := same_cnf (n := n) (cs := cs) (m := n') (ds := cs') q1 (by ev [relV]) (by ev [relV])
    have e' := e'.symm
    subst e'
    have e := (Int.ofNat.inj e).symm
    subst e
    have e : S = S' := Int.ofNat.inj (same_int (a := S) (b := S') q2 (by ev [relV]) (by ev [relV]))
    subst e
    have e : O = O' := Int.ofNat.inj (same_int (a := O) (b := O') q3 (by ev [relV]) (by ev [relV]))
    subst e
    obtain ⟨e1, h1, h⟩ := seq_some h
    obtain ⟨hq, rfl⟩ := require_some h1
    obtain ⟨q1, q2⟩ := and_true hq
    have d1 : H &&& W = 0 := zero_meet q1 (by ev [relV, get5]) (by ev [relV])
    have d2 : H' &&& V = 0 := zero_meet q2 (by ev [relV, get5]) (by ev [relV])
    obtain ⟨z, hz, rfl⟩ := set_some h
    rw [eval_call (show diagrams.ddAnd.calls[56]? = some diagrams.combines.call from rfl)
      (vs := [.int n, nodesV xs, .int rx, nodesV ys, .int ry, nodesV ds, stepsV ss, .bool true]) (by ev [relV, cnfValue, get5, get6, get7])] at hz
    obtain ⟨root, rfl, hs, hroot, hev⟩ := combines_some hxs hys hz
    refine ⟨n, cs, S, O, V ||| W, K ||| K', H ||| H', ds, root, hc, hSO, or_full hH hH', hs, hroot,
      hrel.and hrel' d1 d2 (fun σ => by simpa [op] using hev σ), ?_⟩
    refine Option.some.inj (hr.symm.trans ?_)
    ev [diagrams.ddAnd, relV, get5, get6, get7]

include hR hCo in
theorem ddExists_keeps : Keeps C diagrams.ddExists diagrams.ddExists.call := by
  intro args v ha h
  refine (relation_iff hR).mpr ?_
  obtain ⟨x, lo, hi, nodes, steps, rfl, hx, hlo, hhi, hn, hst⟩ := promised5 ha
  obtain ⟨n, cs, S, O, V, K, H, xs, rx, hc, hSO, hH, hxs, hrx, hrel, rfl⟩ := (relation_iff hR).mp hx
  obtain ⟨n1, x1, a1, v1, b1, d1, r1, hx1, hd1, ha1, hr1, hv1, hvn1, hco1, rfl⟩ := (cofactor_iff hCo).mp hlo
  obtain ⟨n2, x2, a2, v2, b2, d2, r2, hx2, hd2, ha2, hr2, hv2, hvn2, hco2, rfl⟩ := (cofactor_iff hCo).mp hhi
  obtain ⟨ds, rfl⟩ := (nodes_ok _).mp hn
  obtain ⟨ss, rfl⟩ := (steps_ok _).mp hst
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  obtain rfl : z = .int n := Option.some.inj (hz.symm.trans (by ev [relV, cnfValue]))
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  obtain ⟨hq, q6⟩ := and_true hq
  obtain ⟨hq, q5⟩ := and_true hq
  obtain ⟨hq, q4⟩ := and_true hq
  obtain ⟨hq, q3⟩ := and_true hq
  obtain ⟨q1, q2⟩ := and_true hq
  cases same_val (x := .int n1) (y := .int n) q1 (by ev [relV, cofV]) (by ev [diagrams.ddExists])
  cases same_val (x := .int n2) (y := .int n) q2 (by ev [relV, cofV]) (by ev [diagrams.ddExists])
  cases nodesV_inj (same_val (x := nodesV x1) (y := nodesV xs) q3 (by ev [relV, cofV]) (by ev [relV, cofV, get6]))
  cases nodesV_inj (same_val (x := nodesV x2) (y := nodesV xs) q4 (by ev [relV, cofV]) (by ev [relV, cofV, get6]))
  cases same_val (x := .int a1) (y := .int rx) q5 (by ev [relV, cofV]) (by ev [relV, cofV, get7])
  cases same_val (x := .int a2) (y := .int rx) q6 (by ev [relV, cofV]) (by ev [relV, cofV, get7])
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  obtain ⟨hq, q3⟩ := and_true hq
  obtain ⟨q1, q2⟩ := and_true hq
  cases same_val (x := .int v1) (y := .int v2) q1 (by ev [relV, cofV]) (by ev [relV, cofV])
  cases val_of (not_true q2) (y := .bool b1) (by ev [relV, cofV])
  cases val_of q3 (y := .bool b2) (by ev [relV, cofV])
  obtain ⟨z, hz, rfl⟩ := set_some h
  rw [eval_call (show diagrams.ddExists.calls[56]? = some diagrams.combines.call from rfl)
    (vs := [.int n, nodesV d1, .int r1, nodesV d2, .int r2, nodesV ds, stepsV ss, .bool false]) (by ev [diagrams.ddExists, relV, cofV, cnfValue, get5, get6, get7])] at hz
  obtain ⟨root, rfl, hs, hroot, hev⟩ := combines_some hd1 hd2 hz
  refine ⟨n, cs, S, O, V, K, H ||| 2 ^ v1, ds, root, hc, hSO, or_full hH (bit_full hv1 hvn1), hs, hroot,
    hrel.hide (fun σ => by rw [hev, hco1, hco2]; rfl), ?_⟩
  refine Option.some.inj (hr.symm.trans ?_)
  ev [diagrams.ddExists, relV, cofV, get5, get6, get7, join_pow]

/-! `ddCofactor` -/

/-- A move as the proofs see it. -/
def toMv (s : RawMove) : Mv := ⟨s.1.toNat, s.2.1.toNat, s.2.2.1.toNat, s.2.2.2.toNat⟩

theorem varN_pos {n w : Nat} (h : 0 < w) : varN n (w : Int) = w := by
  unfold varN
  rw [ifn (by omega), ifp (by omega)]
  simp

include hR hCo in
theorem ddCofactor_keeps : Keeps C diagrams.ddCofactor diagrams.ddCofactor.call := by
  intro args v ha h
  refine (cofactor_iff hCo).mpr ?_
  obtain ⟨x, w, b, nodes, steps, rfl, hx, ⟨w, rfl⟩, ⟨b, rfl⟩, hn, hst⟩ := promised5 ha
  obtain ⟨n, cs, S, O, V, K, H, xs, rx, hc, hSO, hH, hxs, hrx, hrel, rfl⟩ := (relation_iff hR).mp hx
  obtain ⟨ds, rfl⟩ := (nodes_ok _).mp hn
  obtain ⟨ss, rfl⟩ := (moves_ok _).mp hst
  have c47 : diagrams.ddCofactor.calls[47]? = some diagrams.shaped.call := rfl
  have c55 : diagrams.ddCofactor.calls[55]? = some diagrams.below.call := rfl
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  obtain rfl : z = .int n := Option.some.inj (hz.symm.trans (by ev [relV, cnfValue]))
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  obtain ⟨hq, q3⟩ := and_true hq
  obtain ⟨q1, q2⟩ := and_true hq
  have hw0 : 0 < w := by ev_at q1 [diagrams.ddCofactor]; exact q1
  have hwn : w ≤ n := by ev_at q2 [diagrams.ddCofactor]; omega
  rw [eval_call c47 (vs := [.int n, nodesV ds]) (by ev [diagrams.ddCofactor]), shaped_run] at q3
  have hs := Value.bool.inj (Option.some.inj q3)
  have hl2 : 2 ≤ ds.length := by simpa using ((Bool.and_eq_true _ _).mp hs).1
  obtain ⟨w, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt hw0)
  obtain ⟨e2, h1, h⟩ := seq_some h
  let E (w6 w7 w8 w9 w10 w11 : Value) : Env :=
    [relV n cs S O V K H xs rx, .int w, .bool b, nodesV ds, movesV ss, .int n, w6, w7, w8, w9, w10, w11]
  let P (j : Nat) (s : RawMove) : Prop :=
    MoveOk (nds xs) (nds ds) w b (ss.map toMv) j (toMv s) ∧ 0 ≤ s.1 ∧ 0 ≤ s.2.1 ∧ s.2.1.toNat < ds.length
  obtain ⟨⟨w6, w7, w8, w9, w10, w11, rfl⟩, hall⟩ := loop_inv (n := ss.length)
    (fun k e => (∃ w6 w7 w8 w9 w10 w11, e = E w6 w7 w8 w9 w10 w11) ∧ ∀ j (hj : j < ss.length), j < k → P j ss[j])
    h1 (by ev [len_moves, diagrams.ddCofactor]) ⟨⟨_, _, _, _, _, _, rfl⟩, fun j _ h => absurd h (Nat.not_lt_zero j)⟩ (by
      rintro k e e' hk ⟨⟨w6, w7, w8, w9, w10, w11, rfl⟩, ih⟩ h
      suffices hgoal : (∃ w6 w7 w8 w9 w10 w11, e' = E w6 w7 w8 w9 w10 w11) ∧ P k ss[k] by
        refine ⟨hgoal.1, fun j hj hjk => ?_⟩
        by_cases e : j = k
        · subst e; exact hgoal.2
        · exact ih j hj (by omega)
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨x, hx', rfl⟩ := set_some h1
      obtain rfl : x = moveV ss[k] := Option.some.inj (hx'.symm.trans (by ev [E, get_moves hk]))
      obtain ⟨a, r, lo, hi, hsk⟩ : ∃ a r lo hi, ss[k] = (a, r, lo, hi) := ⟨_, _, _, _, rfl⟩
      rw [hsk] at h ⊢
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨hq, rfl⟩ := require_some h1
      have ha0 : 0 ≤ a := by ev_at hq [E, move0]; exact hq
      rcases ite_some h with ⟨hc, h⟩ | ⟨hc, h⟩
      · have ha2 : a < 2 := by ev_at hc [E, move0]; exact hc
        obtain ⟨hq, rfl⟩ := require_some h
        have hra : r = a := by ev_at hq [E, move0, move1]; exact hq
        refine ⟨⟨.int k, moveV (a, r, lo, hi), w8, w9, w10, w11, by simp [E]⟩, ?_, ha0, by show 0 ≤ r; omega, by show r.toNat < ds.length; omega⟩
        simp only [MoveOk, toMv]
        simp only [show a.toNat < 2 by omega, ↓reduceIte]
        omega
      · have ha2 : ¬ a < 2 := by ev_at hc [E, move0]; omega
        obtain ⟨e2, h1, h⟩ := seq_some h
        obtain ⟨y, hy', rfl⟩ := set_some h1
        obtain ⟨p, q, hp, hq', hg⟩ := op2_some hy'
        obtain rfl : p = nodesV xs := Option.some.inj (hp.symm.trans (by ev [E, relV, get6]))
        obtain rfl : q = .int a := Option.some.inj (hq'.symm.trans (by ev [E, move0]))
        obtain ⟨a, hm, d, hd, rfl⟩ := map_get hg
        cases hm
        obtain ⟨hax, rfl⟩ := getElem?_lt hd
        obtain ⟨u, elo, ehi, hd, hu0, hun, -, -⟩ := shapedB_inner hxs hax (by omega)
        rw [hd] at h
        obtain ⟨e3, h1, h⟩ := seq_some h
        obtain ⟨hq, rfl⟩ := require_some h1
        have hlt : lo < k ∧ hi < k := by ev_at hq [E, move2, move3]; exact hq
        obtain ⟨e3, h1, h⟩ := seq_some h
        obtain ⟨y, hy', rfl⟩ := set_some h1
        obtain ⟨p, q, hp, hq', hg⟩ := op2_some hy'
        obtain rfl : p = movesV ss := Option.some.inj (hp.symm.trans (by ev [E]))
        obtain rfl : q = .int lo := Option.some.inj (hq'.symm.trans (by ev [E, move2]))
        obtain ⟨lo, hm, l, hl, rfl⟩ := map_get hg
        cases hm
        obtain ⟨hlo, rfl⟩ := getElem?_lt hl
        obtain ⟨e3, h1, h⟩ := seq_some h
        obtain ⟨y, hy', rfl⟩ := set_some h1
        obtain ⟨p, q, hp, hq', hg⟩ := op2_some hy'
        obtain rfl : p = movesV ss := Option.some.inj (hp.symm.trans (by ev [E]))
        obtain rfl : q = .int hi := Option.some.inj (hq'.symm.trans (by ev [E, move3]))
        obtain ⟨hi, hm, l', hl', rfl⟩ := map_get hg
        cases hm
        obtain ⟨hhi, rfl⟩ := getElem?_lt hl'
        have ihl := ih lo hlo (by omega)
        have ihh := ih hi hhi (by omega)
        have hnd : (nds xs)[a]'(by simpa using hax) = (u, elo, ehi) := by rw [nds_get hax, hd]; simp
        have hu : (u : Int) ≠ 0 := by omega
        rcases ite_some h with ⟨hc, h⟩ | ⟨hc, h⟩
        · have huw : u = w := by ev_at hc [E, node0]; omega
          rcases ite_some h with ⟨hb', h⟩ | ⟨hb', h⟩
          · have : b = true := by ev_at hb' [E]; exact hb'
            subst this
            obtain ⟨hq, rfl⟩ := require_some h
            obtain ⟨q1, q2⟩ := and_true hq
            have e1 : ss[hi].1 = ehi := same_int q1 (by ev [E, move0]) (by ev [E, node2])
            have e2 : r = ss[hi].2.1 := same_int q2 (by ev [E, move1]) (by ev [E, move1])
            refine ⟨⟨.int k, moveV ((a : Int), r, (lo : Int), (hi : Int)), nodeV ((u : Int), (elo : Int), (ehi : Int)), moveV ss[lo], moveV ss[hi], w11, by simp [E]⟩, ?_, ha0, e2 ▸ ihh.2.2.1, e2 ▸ ihh.2.2.2⟩
            simp only [MoveOk, toMv, Int.toNat_natCast]
            simp only [show ¬ a < 2 by omega, ↓reduceIte]
            refine ⟨by simpa using hax, lo, hi, by simpa using hlo, by simpa using hhi, by omega, by omega, ?_⟩
            simp [hnd, huw, toMv, e1, e2]
          · have : b = false := by ev_at hb' [E]; exact hb'
            subst this
            obtain ⟨hq, rfl⟩ := require_some h
            obtain ⟨q1, q2⟩ := and_true hq
            have e1 : ss[lo].1 = elo := same_int q1 (by ev [E, move0]) (by ev [E, node1])
            have e2 : r = ss[lo].2.1 := same_int q2 (by ev [E, move1]) (by ev [E, move1])
            refine ⟨⟨.int k, moveV ((a : Int), r, (lo : Int), (hi : Int)), nodeV ((u : Int), (elo : Int), (ehi : Int)), moveV ss[lo], moveV ss[hi], w11, by simp [E]⟩, ?_, ha0, e2 ▸ ihl.2.2.1, e2 ▸ ihl.2.2.2⟩
            simp only [MoveOk, toMv, Int.toNat_natCast]
            simp only [show ¬ a < 2 by omega, ↓reduceIte]
            refine ⟨by simpa using hax, lo, hi, by simpa using hlo, by simpa using hhi, by omega, by omega, ?_⟩
            simp [hnd, huw, toMv, e1, e2]
        · have huw : ¬ u = w := by ev_at hc [E, node0]; omega
          obtain ⟨hq, rfl⟩ := require_some h
          obtain ⟨hq, q4⟩ := and_true hq
          obtain ⟨hq, q3⟩ := and_true hq
          obtain ⟨q1, q2⟩ := and_true hq
          have e1 : ss[lo].1 = elo := same_int q1 (by ev [E, move0]) (by ev [E, node1])
          obtain ⟨r, rfl, hr', er⟩ := below_eq c55 q2 (x := ss[lo].2.1) (ds := ds) (a := r) (v := u) (b := false) (by ev [E, move1]) (by ev [E, move1, node0])
          have e3 : ss[hi].1 = ehi := same_int q3 (by ev [E, move0]) (by ev [E, node2])
          obtain ⟨r', e', -, er'⟩ := below_eq c55 q4 (x := ss[hi].2.1) (ds := ds) (a := r) (v := u) (b := true) (by ev [E, move1]) (by ev [E, move1, node0])
          cases Int.ofNat.inj e'
          refine ⟨⟨.int k, moveV ((a : Int), (r : Int), (lo : Int), (hi : Int)), nodeV ((u : Int), (elo : Int), (ehi : Int)), moveV ss[lo], moveV ss[hi], w11, by simp [E]⟩, ?_, ha0, Int.natCast_nonneg _, by simpa using hr'⟩
          simp only [MoveOk, toMv, Int.toNat_natCast]
          simp only [show ¬ a < 2 by omega, ↓reduceIte]
          refine ⟨by simpa using hax, lo, hi, by simpa using hlo, by simpa using hhi, by omega, by omega, ?_⟩
          simp [hnd, huw, toMv, e1, e3, er, er', belowI_eq false hs hr' hu, belowI_eq true hs hr' hu, varN_pos hu0, hr'])
  obtain ⟨e3, h1, h⟩ := seq_some h
  obtain ⟨y, hy', rfl⟩ := set_some h1
  obtain ⟨p, q, hp, hq', hg⟩ := op2_some hy'
  obtain rfl : p = movesV ss := Option.some.inj (hp.symm.trans (by ev [E]))
  obtain ⟨m, -, last, hl, rfl⟩ := map_get hg
  obtain ⟨hm, rfl⟩ := getElem?_lt hl
  obtain ⟨hq, rfl⟩ := require_some h
  have hab : ss[m].1 = rx := same_int hq (by ev [E, move0]) (by ev [E, relV, get7])
  obtain ⟨hok, h0, h0r, hlt⟩ := hall m hm hm
  refine ⟨n, xs, rx, w, b, ds, ss[m].2.1.toNat, hxs, hs, hrx, hlt, by omega, by omega, fun σ => ?_, ?_⟩
  · have := cofactor_sound (shapedB_in hxs).1 (shapedB_in hs).1 (ss := ss.map toMv) (v := w) (b := b)
      (fun k hk => by simpa using (hall k (by simpa using hk) (by simpa using hk)).1) σ m (by simpa using hm)
    simpa [toMv, hab] using this
  · rw [Int.toNat_of_nonneg h0r]
    exact Option.some.inj (hr.symm.trans (by ev [diagrams.ddCofactor, E, move1, relV, cofV, get6, get7]))

/-! `ddClause` -/

theorem promised6 {C : Calls} {t1 t2 t3 t4 t5 t6 : Ty} {args : List Value} (h : Promised C [t1, t2, t3, t4, t5, t6] args) :
    ∃ a b c d e f, args = [a, b, c, d, e, f] ∧ t1.Ok C a ∧ t2.Ok C b ∧ t3.Ok C c ∧ t4.Ok C d ∧ t5.Ok C e ∧ t6.Ok C f := by
  match args, h with
  | [a, b, c, d, e, f], h => exact ⟨a, b, c, d, e, f, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- `covers` says yes: each place is in the order. -/
theorem covers_some {L : Nat} {order inv : List Int} (h : diagrams.covers.call [.int L, ints order, ints inv] = some (.bool true)) :
    ∀ p, p < L → ∃ m : Nat, order[m]? = some (p : Int) := by
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  obtain ⟨w3, w4, rfl, hall⟩ := loop_inv (n := L)
    (fun k e => ∃ w3 w4, e = [.int L, ints order, ints inv, w3, w4] ∧ (w3 = .bool true → ∀ p, p < k → ∃ m : Nat, order[m]? = some (p : Int)))
    h (by ev [diagrams.covers]) ⟨_, _, rfl, fun _ p hp => absurd hp (Nat.not_lt_zero p)⟩ (by
      rintro k e e' hk ⟨w3, w4, rfl, ih⟩ h
      obtain ⟨z, hz, rfl⟩ := set_some h
      refine ⟨z, .int k, by simp, fun hz' p hp => ?_⟩
      subst hz'
      obtain ⟨q1, q2⟩ := and_true hz
      have e3 : w3 = .bool true := val_of q1 (by ev [])
      by_cases e : p = k
      · subst e
        obtain ⟨x, hx1, hx2⟩ := eq_true q2
        cases val_of hx2 (y := .int p) (by ev [])
        obtain ⟨p', q', hp', -, hg⟩ := op2_some hx1
        cases val_of hp' (y := ints order) (by ev [])
        obtain ⟨m, -, o, ho, e⟩ := map_get (f := Value.int) hg
        cases e
        exact ⟨m, ho⟩
      · exact ih e3 p (by omega))
  exact hall (val_of hr (by ev [diagrams.covers]))

/-- The chain for these literals. -/
def G (ls : List Int) : List Nd × Nat := ls.foldl grow (base, 0)

theorem G_snoc (ls : List Int) (l : Int) : G (ls ++ [l]) = grow (G ls) l := by simp [G]

theorem G_len (ls : List Int) : (G ls).1.length = ls.length + 2 := by
  have : ∀ (ls : List Int) (p : List Nd × Nat), (ls.foldl grow p).1.length = p.1.length + ls.length := by
    intro ls
    induction ls with
    | nil => intro p; rfl
    | cons l ls ih => intro p; rw [List.foldl_cons, ih]; simp [grow]; omega
  rw [G, this]; simp [base]; omega

include hF hR in
theorem ddClause_keeps : Keeps C diagrams.ddClause diagrams.ddClause.call := by
  intro args v ha h
  refine (relation_iff hR).mpr ?_
  obtain ⟨D, s, o, i, order, inv, rfl, hD, ⟨S, rfl⟩, ⟨O, rfl⟩, ⟨i, rfl⟩, hord, hinv⟩ := promised6 ha
  obtain ⟨n, cs, dsI, hc, -, -, rfl⟩ := (implied_iff hF).mp hD
  obtain ⟨order, rfl⟩ := (ints_ok _).mp hord
  obtain ⟨inv, rfl⟩ := (ints_ok _).mp hinv
  have c52 : diagrams.ddClause.calls[52]? = some diagrams.covers.call := rfl
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  cases val_of hz (y := cnfValue n cs) (by ev [diagrams.ddClause, impliedValue])
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  obtain ⟨p, q, hp, hq', hg⟩ := op2_some hz
  cases val_of hp (y := cls cs) (by ev [diagrams.ddClause, cnfValue])
  cases val_of hq' (y := .int i) (by ev [diagrams.ddClause])
  obtain ⟨i, hm, c, hci, rfl⟩ := map_get (f := ints) hg
  cases hm
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  obtain ⟨hq, q3⟩ := and_true hq
  obtain ⟨q1, q2⟩ := and_true hq
  obtain ⟨S, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some (x := S) (y := 0) q1 (by ev [diagrams.ddClause]) (by ev []))
  obtain ⟨O, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some (x := O) (y := 0) q2 (by ev [diagrams.ddClause]) (by ev []))
  have hSO := subset_some q3 (S := S) (O := O) (by ev [diagrams.ddClause]) (by ev [diagrams.ddClause])
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  rw [eval_call c52 (vs := [.int c.length, ints order, ints inv]) (by ev [diagrams.ddClause, len_ints])] at hq
  have hcov := covers_some hq
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  cases val_of hz (y := ndsV base) (by ev [diagrams.ddClause, ndsV, nodesV, nodeV, base, raw])
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  cases val_of hz (y := .int 0) (by ev [diagrams.ddClause])
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  cases val_of hz (y := .int 0) (by ev [diagrams.ddClause])
  have hsc : Scope n c := hc c (List.mem_of_getElem? hci)
  let E (ls : List Int) (w11 w12 : Value) : Env :=
    [impliedValue n cs dsI, .int S, .int O, .int i, ints order, ints inv, cnfValue n cs, ints c, ndsV (G ls).1, .int (setN ls),
      .int (G ls).2, w11, w12]
  obtain ⟨ls, w11, w12, rfl, hlen, hget⟩ := loop_inv (n := order.length)
    (fun k e => ∃ ls w11 w12, e = E ls w11 w12 ∧ ls.length = k ∧
      ∀ j, j < k → ∃ p : Nat, order[order.length - 1 - j]? = some (p : Int) ∧ c[p]? = ls[j]?)
    h (by ev [len_ints, diagrams.ddClause]) ⟨[], _, _, rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩ (by
      rintro k e e' hk ⟨ls, w11, w12, rfl, hlen, ih⟩ h
      subst hlen
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨x, hx', rfl⟩ := set_some h1
      obtain ⟨p, q, hp, hq', hg⟩ := op2_some hx'
      cases val_of hp (y := ints c) (by ev [E])
      obtain ⟨p2, q2, hp2, hq2, hg2⟩ := op2_some hq'
      cases val_of hp2 (y := ints order) (by ev [E])
      cases val_of hq2 (y := .int (order.length - 1 - ls.length : Nat)) (by ev [E, len_ints]; omega)
      obtain ⟨m, hm, o, ho, rfl⟩ := map_get (f := Value.int) hg2
      cases hm
      obtain ⟨pp, hm, l, hl, rfl⟩ := map_get (f := Value.int) hg
      cases hm
      obtain ⟨hl0, hln⟩ := hsc l (List.mem_of_getElem? hl)
      obtain ⟨e2, h1, h⟩ := seq_some h
      obtain ⟨z, hz, rfl⟩ := set_some h
      have hG := G_len ls
      have he2 : e2 = [impliedValue n cs dsI, .int S, .int O, .int i, ints order, ints inv, cnfValue n cs, ints c, ndsV (G (ls ++ [l])).1,
          .int (setN (ls ++ [l])), .int (G ls).2, .int ls.length, .int l] := by
        rcases ite_some h1 with ⟨hc', h1⟩ | ⟨hc', h1⟩
        · have hneg : l < 0 := by ev_at hc' [E]; exact hc'
          obtain ⟨m, rfl⟩ : ∃ m : Nat, l = -(m : Int) := ⟨l.natAbs, by omega⟩
          have hm0 : 0 < m := by omega
          obtain ⟨e3, h2, h3⟩ := seq_some h1
          obtain ⟨y1, hy1, rfl⟩ := set_some h2
          obtain ⟨y2, hy2, rfl⟩ := set_some h3
          cases val_of hy1 (y := ndsV (G (ls ++ [-(m : Int)])).1) (by
            rw [G_snoc]; ev [E, ndsV, nodesV, nodeV, raw, grow, litNode, hneg, hm0])
          cases val_of hy2 (y := .int (setN (ls ++ [-(m : Int)]))) (by ev [E, setN_snoc, join_pow])
          simp [E]
        · have hpos : ¬ l < 0 := by ev_at hc' [E]; omega
          obtain ⟨m, rfl⟩ : ∃ m : Nat, l = (m : Int) := ⟨l.natAbs, by omega⟩
          obtain ⟨e3, h2, h3⟩ := seq_some h1
          obtain ⟨y1, hy1, rfl⟩ := set_some h2
          obtain ⟨y2, hy2, rfl⟩ := set_some h3
          cases val_of hy1 (y := ndsV (G (ls ++ [(m : Int)])).1) (by
            rw [G_snoc]; ev [E, ndsV, nodesV, nodeV, raw, grow, litNode, hpos])
          cases val_of hy2 (y := .int (setN (ls ++ [(m : Int)]))) (by ev [E, setN_snoc, join_pow])
          simp [E]
      subst he2
      cases val_of hz (y := .int ((ls.length : Int) + 2)) (by ev [])
      have hroot : ((G (ls ++ [l])).2 : Int) = (ls.length : Int) + 2 := by rw [G_snoc]; simp [grow, hG]
      refine ⟨ls ++ [l], .int ls.length, .int l, by simp [E, hroot], by simp, fun j hj => ?_⟩
      by_cases e : j = ls.length
      · subst e; exact ⟨pp, ho, by rw [hl]; simp⟩
      · obtain ⟨p, h1, h2⟩ := ih j (by omega)
        exact ⟨p, h1, by rw [h2, List.getElem?_append_left (by omega)]⟩)
  have hmem1 : ∀ l ∈ ls, l ∈ c := by
    intro l hl
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    obtain ⟨p, -, h2⟩ := hget j (by omega)
    rw [List.getElem?_eq_getElem hj] at h2
    exact List.mem_of_getElem? h2
  have hmem2 : ∀ l ∈ c, l ∈ ls := by
    intro l hl
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hl
    obtain ⟨m, hm⟩ := hcov p hp
    obtain ⟨hmlt, -⟩ := getElem?_lt hm
    obtain ⟨p', h1, h2⟩ := hget (order.length - 1 - m) (by omega)
    rw [show order.length - 1 - (order.length - 1 - m) = m by omega, hm] at h1
    cases Int.ofNat.inj (Option.some.inj h1)
    rw [List.getElem?_eq_getElem hp] at h2
    exact List.mem_of_getElem? h2.symm
  obtain ⟨g1, g2, g3⟩ := chain_ok (n := n) ls (base, 0) (base_shaped n) (by simp [base]) fun l hl => hsc l (hmem1 l hl)
  refine ⟨n, cs, S, O, setN ls, 2 ^ i, 0, (G ls).1.map raw, (G ls).2, hc, hSO, by simp, shapedB_of g1, by rw [List.length_map]; exact g2, ?_, ?_⟩
  · rw [nds_raw]
    refine RelOk.clause hci (fun l hl => ⟨by have := (hsc l hl).1; omega, (hsc l hl).2, setN_bit.mpr ⟨l, hmem2 l hl, rfl⟩⟩) fun σ => ?_
    refine (g3 σ).trans ?_
    show (ev base σ 0 || ls.any (lit σ)) = _
    rw [ev_zero (base_shaped n).1, Bool.false_or, Cnf.clause, Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    exact ⟨fun ⟨l, h1, h2⟩ => ⟨l, hmem1 l h1, h2⟩, fun ⟨l, h1, h2⟩ => ⟨l, hmem2 l h1, h2⟩⟩
  · exact Option.some.inj (hr.symm.trans (by ev [diagrams.ddClause, E, relV, ndsV, op_bit]))

/-! `ddCount` -/

theorem ints_nil : ints [] = .list #[] := rfl

theorem has_run' (V k : Nat) : components.has.call [.int V, .int ((k : Int) + 1)] = some (.bool (V.testBit (k + 1))) := has_run V (k + 1)

theorem getD_get {xs : List Int} {i : Nat} (h : i < xs.length) : xs.getD i 0 = xs[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem rank_lt {R a b : Expr} {env : Env} {rankL : List Int} {i j : Int}
    (h : (Expr.op2 .lt (.op2 .get R a) (.op2 .get R b)).eval C env = some (.bool true))
    (hR : R.eval C env = some (ints rankL)) (ha : a.eval C env = some (.int i)) (hb : b.eval C env = some (.int j)) :
    rankL.getD i.toNat 0 < rankL.getD j.toNat 0 := by
  obtain ⟨x, y, hx, hy, h⟩ := op2_some h
  obtain ⟨p, q, hp, hq, hg⟩ := op2_some hx
  cases val_of hp hR
  cases val_of hq ha
  obtain ⟨m, hm, r1, h1, rfl⟩ := map_get (f := Value.int) hg
  cases hm
  obtain ⟨p, q, hp, hq, hg⟩ := op2_some hy
  cases val_of hp hR
  cases val_of hq hb
  obtain ⟨k, hm, r2, h2, rfl⟩ := map_get (f := Value.int) hg
  cases hm
  rw [op_lt] at h
  simp only [Int.toNat_natCast, List.getD_eq_getElem?_getD, h1, h2, Option.getD_some]
  simpa using h

include hP hR in
theorem ddCount_keeps : Keeps C diagrams.ddCount diagrams.ddCount.call := by
  intro args v ha h
  refine (component_iff hP).mpr ?_
  obtain ⟨x, rank, counts, rfl, hx, hrk, hcn⟩ := promised3 ha
  obtain ⟨n, cs, S, O, V, K, H, ds, root, hc, hSO, hH, hs, hroot, hrel, rfl⟩ := (relation_iff hR).mp hx
  obtain ⟨rankL, rfl⟩ := (ints_ok _).mp hrk
  obtain ⟨counts, rfl⟩ := (ints_ok _).mp hcn
  have c9 : diagrams.ddCount.calls[9]? = some components.has.call := rfl
  have hl2 : 2 ≤ ds.length := by simpa using ((Bool.and_eq_true _ _).mp hs).1
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  cases val_of hz (y := .int n) (by ev [diagrams.ddCount, relV, cnfValue])
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  cases val_of hz (y := .int (V &&& S : Nat)) (by ev [diagrams.ddCount, relV])
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  have hHW : H &&& (V &&& S) = 0 := zero_meet hq (by ev [diagrams.ddCount, relV, get5]) (by ev [diagrams.ddCount])
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  cases val_of hz (y := .int 0) (by ev [diagrams.ddCount])
  obtain ⟨e1, h1, h⟩ := seq_some h
  let g (v : Nat) : Bool := (V &&& S).testBit (v + 1)
  let E (a w6 w7 w8 : Value) : Env :=
    [relV n cs S O V K H ds root, ints rankL, ints counts, .int n, .int (V &&& S : Nat), a, w6, w7, w8]
  obtain ⟨w6, rfl⟩ := loop_inv (n := n) (fun k e => ∃ w6, e = E (.int ((List.range k).countP g : Nat)) w6 (.int 0) (.int 0))
    h1 (by ev [diagrams.ddCount]) ⟨_, rfl⟩ (by
      rintro k e e' hk ⟨w6, rfl⟩ h
      rcases ite_some h with ⟨hc', h⟩ | ⟨hc', h⟩
      · rw [eval_call c9 (vs := [.int (V &&& S : Nat), .int ((k : Int) + 1)]) (by ev [E]), has_run'] at hc'
        have hg : g k = true := Value.bool.inj (Option.some.inj hc')
        obtain ⟨z, hz, rfl⟩ := set_some h
        cases val_of hz (y := .int (((List.range k).countP g : Nat) + 1)) (by ev [E])
        exact ⟨.int k, by simp [E, List.range_succ, List.countP_append, hg]⟩
      · rw [eval_call c9 (vs := [.int (V &&& S : Nat), .int ((k : Int) + 1)]) (by ev [E]), has_run'] at hc'
        have hg : g k = false := Value.bool.inj (Option.some.inj hc')
        rw [Stmt.exec] at h
        cases h
        exact ⟨.int k, by simp [E, List.range_succ, List.countP_append, hg]⟩)
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  obtain ⟨hq, q3⟩ := and_true hq
  obtain ⟨q1, q2⟩ := and_true hq
  have hcl : counts.length = ds.length :=
    Int.ofNat.inj (same_int (a := counts.length) (b := ds.length) q1 (by ev [E, len_ints]) (by ev [E, relV, get6, len_nodes]))
  have g0 : Op2.eval .get (ints counts) (.int 0) = some (.int (counts[0]'(by omega))) := get_ints (k := 0) (by omega)
  have g1 : Op2.eval .get (ints counts) (.int 1) = some (.int (counts[1]'(by omega))) := get_ints (k := 1) (by omega)
  have h0 : counts[0]'(by omega) = 0 := same_int q2 (by ev [E, g0]) (by ev [])
  have h1' : counts[1]'(by omega) = ((2 ^ (List.range n).countP g : Nat) : Int) :=
    same_int q3 (by ev [E, g1]) (by ev [E, op_bit])
  let rk (v : Nat) : Int := rankL.getD v 0
  let cnt (i : Nat) : Int := counts.getD i 0
  let F (j : Nat) : Prop := ∀ hj : j < ds.length, (V &&& S).testBit ((nds ds)[j]'(by simpa using hj)).1 = true ∧
    (((nds ds)[j]'(by simpa using hj)).2.1 < 2 ∨
      rk ((nds ds)[j]'(by simpa using hj)).1 < rk ((nds ds).getD ((nds ds)[j]'(by simpa using hj)).2.1 (0, 0, 0)).1) ∧
    (((nds ds)[j]'(by simpa using hj)).2.2 < 2 ∨
      rk ((nds ds)[j]'(by simpa using hj)).1 < rk ((nds ds).getD ((nds ds)[j]'(by simpa using hj)).2.2 (0, 0, 0)).1) ∧
    2 * cnt j = cnt ((nds ds)[j]'(by simpa using hj)).2.1 + cnt ((nds ds)[j]'(by simpa using hj)).2.2
  obtain ⟨⟨w7, w8, rfl⟩, hall⟩ := loop_inv (n := ds.length)
    (fun k e => (∃ w7 w8, e = E (.int ((List.range n).countP g : Nat)) w6 w7 w8) ∧ ∀ j, j < k → 2 ≤ j → F j)
    h (by ev [E, relV, get6, len_nodes]) ⟨⟨_, _, rfl⟩, fun j hj => absurd hj (Nat.not_lt_zero j)⟩ (by
      rintro k e e' hk ⟨⟨w7, w8, rfl⟩, ih⟩ h
      suffices hgoal : (∃ w7 w8, e' = E (.int ((List.range n).countP g : Nat)) w6 w7 w8) ∧ (2 ≤ k → F k) by
        refine ⟨hgoal.1, fun j hj h2 => ?_⟩
        by_cases e : j = k
        · subst e; exact hgoal.2 h2
        · exact ih j (by omega) h2
      rcases ite_some h with ⟨hc', h⟩ | ⟨hc', h⟩
      · have h2 : 2 ≤ k := by ev_at hc' [E]; omega
        obtain ⟨u, lo, hi, hd, hu0, hun, hlo, hhi⟩ := shapedB_inner hs hk h2
        have hlo' : lo < ds.length := by omega
        have hhi' : hi < ds.length := by omega
        obtain ⟨e1, h1, h⟩ := seq_some h
        obtain ⟨z, hz, rfl⟩ := set_some h1
        cases val_of hz (y := nodeV ((u : Int), (lo : Int), (hi : Int))) (by ev [E, relV, get6, get_nodes hk, hd])
        obtain ⟨e1, h1, h⟩ := seq_some h
        obtain ⟨hq, rfl⟩ := require_some h1
        rw [eval_call c9 (vs := [.int (V &&& S : Nat), .int u]) (by ev [E, node0]), has_run] at hq
        have hbit : (V &&& S).testBit u = true := Value.bool.inj (Option.some.inj hq)
        obtain ⟨e1, h1, h⟩ := seq_some h
        obtain ⟨hq1, rfl⟩ := require_some h1
        obtain ⟨e1, h1, h⟩ := seq_some h
        obtain ⟨hq2, rfl⟩ := require_some h1
        obtain ⟨hq3, rfl⟩ := require_some h
        have r1 : lo < 2 ∨ rk u < rk ds[lo].1.toNat := by
          rcases or_true hq1 with q | q
          · left; ev_at q [E, node1]; omega
          · right
            have := rank_lt (rankL := rankL) (i := u) (j := ds[lo].1) q (by ev [E]) (by ev [E, node0])
              (by ev [E, relV, get6, node1, get_nodes hlo', node0])
            simpa [rk, List.getD_eq_getElem?_getD] using this
        have r2 : hi < 2 ∨ rk u < rk ds[hi].1.toNat := by
          rcases or_true hq2 with q | q
          · left; ev_at q [E, node2]; omega
          · right
            have := rank_lt (rankL := rankL) (i := u) (j := ds[hi].1) q (by ev [E]) (by ev [E, node0])
              (by ev [E, relV, get6, node2, get_nodes hhi', node0])
            simpa [rk, List.getD_eq_getElem?_getD] using this
        have r3 : 2 * counts[k]'(by omega) = counts[lo]'(by omega) + counts[hi]'(by omega) :=
          same_int hq3 (by ev [E, get_ints (show k < counts.length by omega)])
            (by ev [E, node1, node2, get_ints (show lo < counts.length by omega), get_ints (show hi < counts.length by omega)])
        refine ⟨⟨.int k, nodeV ((u : Int), (lo : Int), (hi : Int)), by simp [E]⟩, fun _ hj => ?_⟩
        have hnd : (nds ds)[k]'(by simpa using hj) = (u, lo, hi) := by rw [nds_get hk, hd]; simp
        have gl : (nds ds).getD lo (0, 0, 0) = (ds[lo].1.toNat, ds[lo].2.1.toNat, ds[lo].2.2.toNat) := by
          simp [List.getD_eq_getElem?_getD, nds, List.getElem?_eq_getElem hlo']
        have gh : (nds ds).getD hi (0, 0, 0) = (ds[hi].1.toNat, ds[hi].2.1.toNat, ds[hi].2.2.toNat) := by
          simp [List.getD_eq_getElem?_getD, nds, List.getElem?_eq_getElem hhi']
        rw [hnd]
        refine ⟨hbit, by rw [gl]; exact r1, by rw [gh]; exact r2, ?_⟩
        show 2 * counts.getD k 0 = counts.getD lo 0 + counts.getD hi 0
        rw [getD_get, getD_get, getD_get]
        exact r3
      · have h2 : ¬ 2 ≤ k := by ev_at hc' [E]; omega
        rw [Stmt.exec] at h
        cases h
        exact ⟨⟨.int k, w8, by simp [E]⟩, fun h => absurd h h2⟩)
  let xs : List Nat := ((List.range n).filter g).map (· + 1)
  have hxs : ∀ v, v ∈ xs ↔ In n (V &&& S) v := by
    intro v
    simp only [xs, List.mem_map, List.mem_filter, List.mem_range, In]
    constructor
    · rintro ⟨a, ⟨ha, hg⟩, rfl⟩
      exact ⟨by omega, by omega, hg⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨v - 1, ⟨by omega, by show (V &&& S).testBit (v - 1 + 1) = true; rw [show v - 1 + 1 = v by omega]; exact h3⟩, by omega⟩
  have hd : xs.Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun hab h => hab (by omega)) (List.Pairwise.filter _ List.nodup_range))
  have hlen : xs.length = (List.range n).countP g := by simp [xs, List.countP_eq_length_filter]
  have hsh := (shapedB_in hs).1
  have hv : ∀ i (h : i < (nds ds).length), 2 ≤ i → (nds ds)[i].1 ∈ xs := fun i hi h2 =>
    (hxs _).mpr ⟨((hsh.2 i hi).2 h2).1, by
      have hi' : i < ds.length := by simpa using hi
      obtain ⟨u, lo, hi'', hd, -, hun, -, -⟩ := shapedB_inner hs hi' h2
      rw [nds_get hi', hd]; simp; omega, (hall i (by simpa using hi) h2 (by simpa using hi)).1⟩
  have hcount := counts_eq hsh hd (rank := rk) (cnt := cnt) (fun _ => false) hv
    (fun i hi h2 => ⟨(hall i (by simpa using hi) h2 (by simpa using hi)).2.1, (hall i (by simpa using hi) h2 (by simpa using hi)).2.2.1⟩)
    (by show counts.getD 0 0 = 0; rw [getD_get (by omega)]; exact h0)
    (by show counts.getD 1 0 = _; rw [getD_get (by omega), hlen]; exact h1')
    (fun i hi h2 => (hall i (by simpa using hi) h2 (by simpa using hi)).2.2.2) root (by simpa using hroot)
  have hok := count_ok hrel hsh (by simpa using hroot) hSO hHW hxs hd hv
  refine ⟨n, cs, S, O, V, [], K, _, hc, fun l hl => by simp at hl, hSO, hok, ?_⟩
  refine Option.some.inj (hr.symm.trans ?_)
  have hroot' : root < counts.length := by omega
  have : counts[root] = _ := (getD_get hroot').symm.trans hcount
  ev [diagrams.ddCount, E, relV, get5, get6, get7, componentValue, get_ints hroot', this, ints_nil]

theorem admitted : diagrams.lib.Admitted := by
  intro i f run hf hr hc
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 27 | 28 | 29 | 30
  | 31 | 35 | 36 | 37 | 38 | 39 | 44 | 47 | 48 | 49 | 50 | 51 | 52 | 55 | 56 | 58 | 59 => cases hf; cases hc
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
  | 53 => cases hf; cases hr; exact ddClause_keeps rfl rfl
  | 54 => cases hf; cases hr; exact ddTrue_keeps rfl rfl
  | 57 => cases hf; cases hr; exact ddAnd_keeps rfl
  | 60 => cases hf; cases hr; exact ddCofactor_keeps rfl rfl
  | 61 => cases hf; cases hr; exact ddExists_keeps rfl rfl
  | 62 => cases hf; cases hr; exact ddCount_keeps rfl rfl
  | _ + 63 => cases hf

end Cert.Diagrams
