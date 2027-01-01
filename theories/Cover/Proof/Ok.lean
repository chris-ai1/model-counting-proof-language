import Cover.Proof.Math
import Arjun.Proof.Admitted
/-
The data of `cover.lib`, and what the functions that it calls give.
-/
namespace Cert.Cover
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Arjun

set_option linter.unusedSimpArgs false

load_library cover

abbrev RawHit := Int × Int
abbrev RawDrop := Int × Int × List RawHit
abbrev RawWhy := Int × Int × Int × Int

def hitV (h : RawHit) : Value := .list #[.int h.1, .int h.2]
def hitsV (hs : List RawHit) : Value := .list (hs.map hitV).toArray
def dropV (d : RawDrop) : Value := .list #[.int d.1, .int d.2.1, hitsV d.2.2]
def dropsV (ds : List RawDrop) : Value := .list (ds.map dropV).toArray
def whyV (y : RawWhy) : Value := .list #[.int y.1, .int y.2.1, .int y.2.2.1, .int y.2.2.2]
def whysV (ys : List RawWhy) : Value := .list (ys.map whyV).toArray

theorem len_hits (hs : List RawHit) : Op1.eval .len (hitsV hs) = some (.int hs.length) := by simp [Op1.eval, hitsV]
theorem len_drops (ds : List RawDrop) : Op1.eval .len (dropsV ds) = some (.int ds.length) := by simp [Op1.eval, dropsV]
theorem len_whys (ys : List RawWhy) : Op1.eval .len (whysV ys) = some (.int ys.length) := by simp [Op1.eval, whysV]
theorem get_hits {hs : List RawHit} {k : Nat} (h : k < hs.length) : Op2.eval .get (hitsV hs) (.int k) = some (hitV hs[k]) := get_map _ _ h
theorem get_drops {ds : List RawDrop} {k : Nat} (h : k < ds.length) : Op2.eval .get (dropsV ds) (.int k) = some (dropV ds[k]) := get_map _ _ h
theorem get_whys {ys : List RawWhy} {k : Nat} (h : k < ys.length) : Op2.eval .get (whysV ys) (.int k) = some (whyV ys[k]) := get_map _ _ h
theorem hit0 (h : RawHit) : Op2.eval .get (hitV h) (.int 0) = some (.int h.1) := rfl
theorem hit1 (h : RawHit) : Op2.eval .get (hitV h) (.int 1) = some (.int h.2) := rfl
theorem drop0 (d : RawDrop) : Op2.eval .get (dropV d) (.int 0) = some (.int d.1) := rfl
theorem drop1 (d : RawDrop) : Op2.eval .get (dropV d) (.int 1) = some (.int d.2.1) := rfl
theorem drop2 (d : RawDrop) : Op2.eval .get (dropV d) (.int 2) = some (hitsV d.2.2) := rfl
theorem why0 (y : RawWhy) : Op2.eval .get (whyV y) (.int 0) = some (.int y.1) := rfl
theorem why1 (y : RawWhy) : Op2.eval .get (whyV y) (.int 1) = some (.int y.2.1) := rfl
theorem why2 (y : RawWhy) : Op2.eval .get (whyV y) (.int 2) = some (.int y.2.2.1) := rfl
theorem why3 (y : RawWhy) : Op2.eval .get (whyV y) (.int 3) = some (.int y.2.2.2) := rfl

/-- What is at a place of a list that is made from a list of values. -/
theorem map_get {α} {f : α → Value} {xs : List α} {i v} (h : Op2.eval .get (.list (xs.map f).toArray) i = some v) :
    ∃ m : Nat, i = .int m ∧ ∃ x, xs[m]? = some x ∧ v = f x := by
  obtain ⟨ys, m, e, rfl, h⟩ := get_some h
  cases e
  rw [List.getElem?_toArray, List.getElem?_map] at h
  cases hb : xs[m]? with
  | none => rw [hb] at h; cases h
  | some b => rw [hb] at h; cases h; exact ⟨m, rfl, b, hb, rfl⟩

variable {C : Calls}

theorem hit_ok (v : Value) : cover.Hit.Ok C v ↔ ∃ h, v = hitV h := by
  constructor
  · rintro ⟨x1, _, rfl, ⟨a, rfl⟩, x2, _, e1, ⟨b, rfl⟩, e2⟩
    cases e1; cases e2
    exact ⟨(a, b), rfl⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    exact ⟨_, _, rfl, ⟨a, rfl⟩, _, _, rfl, ⟨b, rfl⟩, rfl⟩

theorem hits_ok (v : Value) : (Ty.list cover.Hit).Ok C v ↔ ∃ hs, v = hitsV hs := list_ok hit_ok v

theorem drop_ok (v : Value) : cover.Drop.Ok C v ↔ ∃ d, v = dropV d := by
  constructor
  · rintro ⟨x1, _, rfl, ⟨a, rfl⟩, x2, _, e1, ⟨b, rfl⟩, x3, _, e2, h3, e3⟩
    cases e1; cases e2; cases e3
    obtain ⟨hs, rfl⟩ := (hits_ok _).mp h3
    exact ⟨(a, b, hs), rfl⟩
  · rintro ⟨⟨a, b, hs⟩, rfl⟩
    exact ⟨_, _, rfl, ⟨a, rfl⟩, _, _, rfl, ⟨b, rfl⟩, _, _, rfl, (hits_ok _).mpr ⟨hs, rfl⟩, rfl⟩

theorem drops_ok (v : Value) : (Ty.list cover.Drop).Ok C v ↔ ∃ ds, v = dropsV ds := list_ok drop_ok v

theorem why_ok (v : Value) : cover.Why.Ok C v ↔ ∃ y, v = whyV y := by
  constructor
  · rintro ⟨x1, _, rfl, ⟨a, rfl⟩, x2, _, e1, ⟨b, rfl⟩, x3, _, e2, ⟨c, rfl⟩, x4, _, e3, ⟨d, rfl⟩, e4⟩
    cases e1; cases e2; cases e3; cases e4
    exact ⟨(a, b, c, d), rfl⟩
  · rintro ⟨⟨a, b, c, d⟩, rfl⟩
    exact ⟨_, _, rfl, ⟨a, rfl⟩, _, _, rfl, ⟨b, rfl⟩, _, _, rfl, ⟨c, rfl⟩, _, _, rfl, ⟨d, rfl⟩, rfl⟩

theorem whys_ok (v : Value) : (Ty.list cover.Why).Ok C v ↔ ∃ ys, v = whysV ys := list_ok why_ok v

theorem val_of {a : Expr} {env : Env} {x y : Value} (h : a.eval C env = some x) (ha : a.eval C env = some y) : y = x :=
  Option.some.inj (ha.symm.trans h)

theorem join_pow (a v : Nat) : Op2.eval .or (.int a) (.int (2 ^ v)) = some (.int (a ||| 2 ^ v : Nat)) := by
  have := op_join a (2 ^ v)
  simpa using this

/-! A place in a list of lists -/

theorem put_cons {v i : Value} {path : List Value} {t new : Value} (h : Value.put v (i :: path) t = some new) :
    ∃ (k : Int) (a : Array Value) (old x : Value) (a' : Array Value), i = .int k ∧ t = .list a ∧ Value.get a k = some old ∧
      Value.put v path old = some x ∧ Put a k x a' ∧ new = .list a' := by
  match i, t with
  | .bool _, _ => first | cases h | simp [Value.put] at h
  | .list _, _ => first | cases h | simp [Value.put] at h
  | .int _, .int _ => first | cases h | simp [Value.put] at h
  | .int _, .bool _ => first | cases h | simp [Value.put] at h
  | .int k, .list a =>
    unfold Value.put at h
    split at h <;> try contradiction
    rename_i h0
    have h0 : 0 ≤ k := by omega
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rw [Int.toNat_natCast] at h
    split at h <;> try contradiction
    rename_i old ho
    split at h <;> try contradiction
    rename_i x hx
    cases h
    have hl := (Array.getElem?_eq_some_iff.mp ho).1
    have neg {b : Array Value} {j : Int} (hj : j < 0) : Value.get b j = none := by simp [Value.get, hj]
    refine ⟨_, a, old, x, _, rfl, rfl, by rw [get_nat]; exact ho, hx, ⟨h0, fun j => ?_⟩, rfl⟩
    by_cases hj : j < 0
    · rw [neg hj, neg hj, ite_eq_right (by omega)]
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j)
      rw [get_nat, get_nat, Array.getElem?_setIfInBounds]
      by_cases e : m = j
      · subst e; simp [hl]
      · rw [ite_eq_right e, ite_eq_right (by omega)]

/-- `s[i1][i2] := e` -/
theorem put2_some {p1 p2 : Expr} {s e env env'} {a : Array Value}
    (h : (Stmt.set s (.op2 .push (.op2 .push (.const (.list #[])) p1) p2) e).exec C env = some env') (hs : env[s]? = some (.list a)) :
    ∃ (v : Value) (i1 i2 : Int) (row b a' : Array Value), e.eval C env = some v ∧ p1.eval C env = some (.int i1) ∧
      p2.eval C env = some (.int i2) ∧ Value.get a i1 = some (.list row) ∧ Put row i2 v b ∧ Put a i1 (.list b) a' ∧
      env' = env.set s (.list a') := by
  unfold Stmt.exec at h
  split at h <;> try contradiction
  rename_i v is hv hp
  obtain ⟨x, j2, hx, hj2, h1⟩ := op2_some hp
  obtain ⟨x0, j1, hx0, hj1, h0⟩ := op2_some hx
  cases hx0
  rw [op_push] at h0
  cases h0
  rw [op_push] at h1
  cases h1
  simp only [update, hs] at h
  split at h <;> try contradiction
  rename_i new hn
  cases h
  have hn : Value.put v [j1, j2] (.list a) = some new := hn
  obtain ⟨k1, a1, old, x, a', rfl, e1, hg1, hput, hp1, rfl⟩ := put_cons hn
  cases e1
  obtain ⟨k2, row, old2, x2, b, rfl, rfl, hg2, hput2, hp2, rfl⟩ := put_cons hput
  have : x2 = v := by simp [Value.put] at hput2; exact hput2.symm
  subst this
  exact ⟨_, k1, k2, row, b, a', hv, hj1, hj2, hg1, hp2, hp1, rfl⟩

/-! Sets of clauses -/

/-- A clause that is in the set leaves it. The others stay. -/
theorem clear_bit {A i j : Nat} (h : A.testBit i = true) (hj : A.testBit j = true) (hne : j ≠ i) : (A - 2 ^ i).testBit j = true := by
  have hge := Nat.ge_two_pow_of_testBit h
  rw [Nat.testBit_eq_decide_div_mod_eq] at hj ⊢
  rw [decide_eq_true_eq] at hj ⊢
  by_cases hlt : i < j
  · have hr : 2 ^ i ≤ A % 2 ^ j := Nat.ge_two_pow_of_testBit (by rw [Nat.testBit_mod_two_pow]; simp [hlt, h])
    have hr' : A % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
    have hA := Nat.div_add_mod A (2 ^ j)
    have e : A - 2 ^ i = 2 ^ j * (A / 2 ^ j) + (A % 2 ^ j - 2 ^ i) := by omega
    have q : (A - 2 ^ i) / 2 ^ j = A / 2 ^ j := by
      rw [e, Nat.mul_add_div (Nat.two_pow_pos j), Nat.div_eq_of_lt (a := A % 2 ^ j - 2 ^ i) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hr'),
        Nat.add_zero]
    rw [q]
    exact hj
  · have hji : j < i := by omega
    obtain ⟨d, rfl⟩ : ∃ d, i = j + (d + 1) := ⟨i - j - 1, by omega⟩
    have e : 2 ^ (j + (d + 1)) = 2 ^ j * (2 * 2 ^ d) := by rw [Nat.pow_add, Nat.pow_succ, Nat.mul_comm (2 ^ d) 2]
    rw [e] at hge ⊢
    rw [Nat.sub_mul_div_of_le _ _ _ hge]
    have : 2 * 2 ^ d ≤ A / 2 ^ j := (Nat.le_div_iff_mul_le (Nat.two_pow_pos j)).mpr (by rw [Nat.mul_comm]; exact hge)
    omega

/-! `occurrences` has all clauses -/

/-- At place `n + l` is a set with all of the first `k` clauses that have the literal `l`. -/
def OccAll (n : Nat) (cs : List (List Int)) (k : Nat) (a : Array Value) : Prop :=
  (∀ j : Int, 0 ≤ j → j < 2 * n + 1 → ∃ s : Nat, Value.get a j = some (.int s)) ∧
  ∀ i c, i < k → cs[i]? = some c → ∀ l ∈ c, ∃ s : Nat, Value.get a (n + l) = some (.int s) ∧ s.testBit i = true

theorem put_or {a b : Array Value} {j : Int} {s i : Nat} (hp : Put a j (.int (s ||| 2 ^ i : Nat)) b) (ha : Value.get a j = some (.int s))
    {j' : Int} {s' i' : Nat} (h : Value.get a j' = some (.int s')) (ht : s'.testBit i' = true) :
    ∃ t : Nat, Value.get b j' = some (.int t) ∧ t.testBit i' = true := by
  rw [hp.2]
  by_cases e : j' = j
  · subst e
    rw [if_pos rfl]
    cases ha.symm.trans h
    exact ⟨_, rfl, by simp [Nat.testBit_or, ht]⟩
  · rw [if_neg e]
    exact ⟨_, h, ht⟩

theorem occurrences_full {n : Nat} {cs : List (List Int)} {v} (hc : InScope n cs)
    (h : components.occurrences.call [cnfValue n cs] = some v) : ∃ a, v = .list a ∧ OccAll n cs cs.length a := by
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h2⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  have hx : x = .list (Array.replicate (2 * n + 1) (.int 0)) := by
    rw [eval_op2 (x := .int (2 * n + 1 : Nat)) (y := .int 0) (by ev [components.occurrences]) rfl, op_fill] at hx
    exact (Option.some.inj hx).symm
  subst hx
  obtain ⟨a, w1, w2, w3, rfl, ha⟩ := loop_inv (n := cs.length)
    (fun i e => ∃ a w1 w2 w3, e = [cnfValue n cs, .list a, w1, w2, w3] ∧ OccAll n cs i a)
    h2 (by ev []) ⟨_, _, _, _, rfl, fun j h0 hj => by
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      exact ⟨0, by rw [get_nat, Array.getElem?_replicate, if_pos (by omega)]; rfl⟩, fun i c hi => absurd hi (Nat.not_lt_zero i)⟩ (by
      rintro i e e' hi ⟨a, w1, w2, w3, rfl, ha⟩ h
      obtain ⟨e1, h1, h2⟩ := seq_some h
      obtain ⟨x, hx, rfl⟩ := set_some h1
      ev_at hx [get_cls hi]
      subst hx
      obtain ⟨a', w, rfl, hall, hold, hnew⟩ := loop_inv (n := cs[i].length)
        (fun k e => ∃ a' w, e = [cnfValue n cs, .list a', .int i, ints cs[i], w] ∧
          (∀ j : Int, 0 ≤ j → j < 2 * n + 1 → ∃ s : Nat, Value.get a' j = some (.int s)) ∧
          (∀ i' c, i' < i → cs[i']? = some c → ∀ l ∈ c, ∃ s : Nat, Value.get a' (n + l) = some (.int s) ∧ s.testBit i' = true) ∧
          ∀ k', (hk' : k' < cs[i].length) → k' < k → ∃ s : Nat, Value.get a' (n + cs[i][k']) = some (.int s) ∧ s.testBit i = true)
        h2 (by ev [len_ints]) ⟨a, _, rfl, ha.1, ha.2, fun k' _ h => absurd h (Nat.not_lt_zero k')⟩ (by
          rintro k e e' hk ⟨a', w, rfl, hall, hold, hnew⟩ h
          obtain ⟨v, j, b, hv, hj, hp, rfl⟩ := put_some h (by rfl)
          have hsc := hc _ (List.getElem_mem hi) _ (List.getElem_mem hk)
          ev_at hj [get_ints hk]
          subst hj
          obtain ⟨x, y, hx, hy, hv⟩ := op2_some hv
          ev_at hx [get_ints hk]
          obtain ⟨s, hs⟩ := hall (n + cs[i][k]) (by omega) (by omega)
          cases hs.symm.trans hx
          have hy : y = .int (2 ^ i : Nat) := (Option.some.inj ((eval_op1 rfl).trans (op_bit i) |>.symm.trans hy)).symm
          subst hy
          rw [op_join] at hv
          cases hv
          refine ⟨b, .int k, by simp, fun j h0 hjn => ?_, fun i' c hi' hc' l hl => ?_, fun k' hk' hlt => ?_⟩
          · rw [hp.2]
            by_cases e : j = n + cs[i][k]
            · exact ⟨_, by rw [if_pos e]⟩
            · rw [if_neg e]; exact hall j h0 hjn
          · obtain ⟨s', h1, h2⟩ := hold i' c hi' hc' l hl
            exact put_or hp hs h1 h2
          · by_cases e : k' = k
            · subst e; exact ⟨_, by rw [hp.2, if_pos rfl], by simp [Nat.testBit_or]⟩
            · obtain ⟨s', h1, h2⟩ := hnew k' hk' (by omega)
              exact put_or hp hs h1 h2)
      refine ⟨a', _, _, _, rfl, hall, fun i' c hi' hc' l hl => ?_⟩
      by_cases e : i' = i
      · subst e
        rw [List.getElem?_eq_getElem hi] at hc'
        cases hc'
        obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hl
        exact hnew k' hk' hk'
      · exact hold i' c (by omega) hc' l hl)
  cases hr
  exact ⟨a, rfl, ha⟩

end Cert.Cover
