import Arjun.Proof.Math
import ProofKit.Frame
/-
What the variables of `reduce` hold, and its unit propagation.
-/
namespace Cert.Arjun
open Cert Cert.Count Cert.Cnf Cert.Components

set_option linter.unusedSimpArgs false

load_library arjun

variable {C : Calls}

/-! The lists that `reduce` changes in place -/

/-- At place `n + l` is the number `T l`. -/
def Tab (n : Nat) (a : Array Value) (T : Int → Int) : Prop := ∀ l v, Value.get a (n + l) = some v → l.natAbs ≤ n ∧ v = .int (T l)

/-- At place `v` is: is `v` in `xs`? -/
def Used (n : Nat) (xs : List Nat) (a : Array Value) : Prop :=
  ∀ i v, Value.get a i = some v → ∃ m : Nat, i = m ∧ m ≤ n ∧ v = .bool (decide (m ∈ xs))

theorem Tab.congr {n a T T'} (h : Tab n a T) (e : ∀ l, T l = T' l) : Tab n a T' := by
  rwa [show T' = T from (funext e).symm]

theorem Tab.put {n a T b v w} {m d : Int} (h : Tab n a T) (hg : Value.get a (n + m) = some w) (hv : v = .int (T m + d))
    (hp : Put a (n + m) v b) : Tab n b (fun l => T l + if m = l then d else 0) := by
  intro l u hl
  rw [hp.2] at hl
  by_cases e : l = m
  · subst e
    rw [ite_eq_left rfl] at hl
    cases hl
    exact ⟨(h _ _ hg).1, by simp [hv]⟩
  · rw [ite_eq_right (by omega)] at hl
    obtain ⟨h1, h2⟩ := h l u hl
    exact ⟨h1, by simp [h2, Ne.symm e]⟩

theorem Used.put {n xs xs' a b} {v : Nat} (h : Used n xs a) (hv : v ≤ n) (hp : Put a v (.bool (decide (v ∈ xs'))) b)
    (hx : ∀ w, w ≠ v → (w ∈ xs ↔ w ∈ xs')) : Used n xs' b := by
  intro i u hi
  rw [hp.2] at hi
  by_cases e : i = v
  · subst e
    rw [ite_eq_left rfl] at hi
    exact ⟨v, rfl, hv, (Option.some.inj hi).symm⟩
  · rw [ite_eq_right e] at hi
    obtain ⟨m, rfl, hm, rfl⟩ := h i u hi
    exact ⟨m, rfl, hm, by simp only [hx m fun e' => e (by rw [e'])]⟩

theorem Used.get {n xs a} {v : Int} {b} (h : Used n xs a) (hg : Value.get a v = some (.bool b)) :
    ∃ m : Nat, v = m ∧ m ≤ n ∧ (b = true ↔ m ∈ xs) := by
  obtain ⟨m, e, hm, hb⟩ := h v _ hg
  cases hb
  exact ⟨m, e, hm, by simp⟩

theorem count_take {c : List Int} {k : Nat} (h : k < c.length) (l : Int) :
    (c.take (k + 1)).count l = (c.take k).count l + if c[k] = l then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem h, List.count_append, List.count_singleton]; simp

/-! The variables that matter. `T` is what `num` holds. -/

structure Regs (n : Nat) (cs : List (List Int)) (bs : List Bool) (T : Int → Int) (xs : List Nat) (k : Nat) (e : Env) : Prop where
  len : e.length = 40
  top : e[4]? = some (.int n)
  cs : e[5]? = some (cls cs)
  live : e[6]? = some (rowValue bs)
  num : ∃ a, e[7]? = some (.list a) ∧ Tab n a T
  used : ∃ a, e[10]? = some (.list a) ∧ Used n xs a
  factor : e[12]? = some (.int k)
  no : ∃ a t, e[13]? = some (.list a) ∧ e[14]? = some (.int t) ∧ Before (t + 1) a

/-- Statements that change none of these. -/
def aside (s : Stmt) : Bool :=
  s.keeps 4 && s.keeps 5 && s.keeps 6 && s.keeps 7 && s.keeps 10 && s.keeps 12 && s.keeps 13 && s.keeps 14

section
variable {n : Nat} {cs : List (List Int)} {bs : List Bool} {T : Int → Int} {xs : List Nat} {k : Nat} {e e' : Env}

theorem Regs.same (r : Regs n cs bs T xs k e) (hl : e'.length = e.length)
    (h : ∀ i, i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 10 ∨ i = 12 ∨ i = 13 ∨ i = 14 → e'[i]? = e[i]?) : Regs n cs bs T xs k e' where
  len := hl.trans r.len
  top := (h 4 (by simp)).trans r.top
  cs := (h 5 (by simp)).trans r.cs
  live := (h 6 (by simp)).trans r.live
  num := by rw [h 7 (by simp)]; exact r.num
  used := by rw [h 10 (by simp)]; exact r.used
  factor := (h 12 (by simp)).trans r.factor
  no := by rw [h 13 (by simp), h 14 (by simp)]; exact r.no

theorem Regs.aside {s : Stmt} (r : Regs n cs bs T xs k e) (h : s.exec C e = some e') (ha : aside s = true) : Regs n cs bs T xs k e' := by
  obtain ⟨hl, hk⟩ := exec_keeps h
  simp only [Arjun.aside, Bool.and_eq_true] at ha
  refine r.same hl fun i hi => hk i ?_
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ha]

theorem Regs.set_other {s v} (r : Regs n cs bs T xs k e)
    (h : s ≠ 4 ∧ s ≠ 5 ∧ s ≠ 6 ∧ s ≠ 7 ∧ s ≠ 10 ∧ s ≠ 12 ∧ s ≠ 13 ∧ s ≠ 14) : Regs n cs bs T xs k (e.set s v) :=
  r.same (by simp) fun i hi => List.getElem?_set_ne (by omega)

macro "regs" r:term : tactic => `(tactic| (
  have hl := Regs.len $r
  constructor <;> simp only [List.length_set, hl, List.getElem?_set, Nat.reduceEqDiff, Nat.reduceLT, ite_true, ite_false] <;>
    first | exact Regs.top $r | exact Regs.cs $r | exact Regs.live $r | exact Regs.num $r | exact Regs.used $r | exact Regs.factor $r | exact Regs.no $r | skip))

theorem Regs.setCs (r : Regs n cs bs T xs k e) (cs') : Regs n cs' bs T xs k (e.set 5 (cls cs')) := by regs r
theorem Regs.setLive (r : Regs n cs bs T xs k e) (bs') : Regs n cs bs' T xs k (e.set 6 (rowValue bs')) := by regs r
theorem Regs.setNum (r : Regs n cs bs T xs k e) {a T'} (h : Tab n a T') : Regs n cs bs T' xs k (e.set 7 (.list a)) := by
  regs r; exact ⟨a, rfl, h⟩
theorem Regs.setUsed (r : Regs n cs bs T xs k e) {a xs'} (h : Used n xs' a) : Regs n cs bs T xs' k (e.set 10 (.list a)) := by
  regs r; exact ⟨a, rfl, h⟩
theorem Regs.setFactor (r : Regs n cs bs T xs k e) (k' : Nat) : Regs n cs bs T xs k' (e.set 12 (.int k')) := by regs r

theorem Regs.congr {T'} (r : Regs n cs bs T xs k e) (h : ∀ l, T l = T' l) : Regs n cs bs T' xs k e := by
  rwa [show T' = T from (funext h).symm]

/-- `cs := push(cs, c)` -/
theorem Regs.pushCs {x : Expr} {c : List Int} (r : Regs n cs bs T xs k e) (hx : x.eval C e = some (ints c))
    (h : (Stmt.set 5 (.op2 .push (.const (.list #[])) (.op1 .len (.var 5))) x).exec C e = some e') : Regs n (cs ++ [c]) bs T xs k e' := by
  obtain ⟨v, hv, rfl⟩ := push_some h r.cs
  cases hx.symm.trans hv
  have := r.setCs (cs ++ [c])
  simpa [cls] using this

/-- `live := push(live, true)` -/
theorem Regs.pushLive (r : Regs n cs bs T xs k e)
    (h : (Stmt.set 6 (.op2 .push (.const (.list #[])) (.op1 .len (.var 6))) (.const (.bool true))).exec C e = some e') :
    Regs n cs (bs ++ [true]) T xs k e' := by
  obtain ⟨v, hv, rfl⟩ := push_some h r.live
  cases hv
  have := r.setLive (bs ++ [true])
  simpa [rowValue] using this

/-- `num[n + m] := num[n + m] + d` -/
theorem Regs.addNum (r : Regs n cs bs T xs k e) {p : Expr} {y : Expr} {m d : Int}
    (h : (Stmt.set 7 (.op2 .push (.const (.list #[])) p) (.op2 .add (.op2 .get (.var 7) p) y)).exec C e = some e')
    (hp : p.eval C e = some (.int (n + m))) (hy : y.eval C e = some (.int d)) :
    Regs n cs bs (fun l => T l + if m = l then d else 0) xs k e' := by
  obtain ⟨a, ha, ht⟩ := r.num
  obtain ⟨v, i, b, hv, hi, hput, rfl⟩ := put_some h ha
  cases hp.symm.trans hi
  obtain ⟨x, y', hx, hy', hv⟩ := op2_some hv
  cases hy.symm.trans hy'
  rw [eval_op2 ((eval_var _ _).trans ha) hp] at hx
  obtain ⟨-, rfl⟩ := ht _ _ hx
  exact r.setNum (ht.put hx (Option.some.inj hv).symm hput)

/-- `used[v] := b` -/
theorem Regs.putUsed (r : Regs n cs bs T xs k e) {p : Expr} {v : Nat} {b : Bool} {xs' : List Nat}
    (h : (Stmt.set 10 (.op2 .push (.const (.list #[])) p) (.const (.bool b))).exec C e = some e')
    (hp : p.eval C e = some (.int v)) (hv : v ≤ n) (hb : b = true ↔ v ∈ xs') (hx : ∀ w, w ≠ v → (w ∈ xs ↔ w ∈ xs')) :
    Regs n cs bs T xs' k e' := by
  obtain ⟨a, ha, hu⟩ := r.used
  obtain ⟨u, i, c, hu', hi, hput, rfl⟩ := put_some h ha
  cases hp.symm.trans hi
  cases hu'
  refine r.setUsed (hu.put hv ?_ hx)
  rwa [show decide (v ∈ xs') = b by cases b <;> simp_all]

/-- `used[v]` -/
theorem Regs.getUsed (r : Regs n cs bs T xs k e) {p : Expr} {v : Int} {b : Bool}
    (h : (Expr.op2 .get (.var 10) p).eval C e = some (.bool b)) (hp : p.eval C e = some (.int v)) :
    ∃ m : Nat, v = m ∧ m ≤ n ∧ (b = true ↔ m ∈ xs) := by
  obtain ⟨a, ha, hu⟩ := r.used
  rw [eval_op2 ((eval_var _ _).trans ha) hp] at h
  exact hu.get h

/-- `num[n + m]` -/
theorem Regs.getNum (r : Regs n cs bs T xs k e) {p : Expr} {m : Int} {v}
    (h : (Expr.op2 .get (.var 7) p).eval C e = some v) (hp : p.eval C e = some (.int (n + m))) :
    m.natAbs ≤ n ∧ v = .int (T m) := by
  obtain ⟨a, ha, ht⟩ := r.num
  rw [eval_op2 ((eval_var _ _).trans ha) hp] at h
  exact ht _ _ h
end

/-! Unit propagation. The literals on `x` count as false, and so does 0; `x` itself is 0 if there is no such variable. -/

def value (x : Int) (σ : Assignment) (l : Int) : Bool := litNot x σ l && !decide (l = 0)

theorem value_iff {x : Int} {σ : Assignment} {l : Int} : value x σ l = true ↔ lit σ l = true ∧ l ≠ x ∧ l ≠ -x ∧ l ≠ 0 := by
  simp [value, litNot_iff, and_assoc]

/-- The assignments that satisfy `L` and not `c` -/
def Bad (x : Int) (L : List (List Int)) (c : List Int) (σ : Assignment) : Prop :=
  (∀ d ∈ L, ∃ l ∈ d, value x σ l = true) ∧ ∀ l ∈ c, value x σ l = false

def False' (x : Int) (L : List (List Int)) (c : List Int) (l : Int) : Prop := ∀ σ, Bad x L c σ → value x σ l = false

/-- What `no` says in check `t` -/
def Said (n : Nat) (t x : Int) (L : List (List Int)) (c : List Int) (e : Env) : Prop :=
  e[14]? = some (.int t) ∧ ∃ a, e[13]? = some (.list a) ∧ Before (t + 1) a ∧ Known n (.int t) (False' x L c) a

theorem Said.keep {n t x L c} {e e' : Env} {s : Stmt} (h : Said n t x L c e) (hx : s.exec C e = some e')
    (h1 : s.keeps 13 = true) (h2 : s.keeps 14 = true) : Said n t x L c e' := by
  have k := (exec_keeps hx).2
  unfold Said; rw [k 13 h1, k 14 h2]; exact h

/-- `no[n + m] := t` -/
theorem Said.put {n t x L c} {e e' : Env} {p : Expr} {m : Int} (h : Said n t x L c e)
    (hx : (Stmt.set 13 (.op2 .push (.const (.list #[])) p) (.var 14)).exec C e = some e') (hl : 14 < e.length)
    (hp : p.eval C e = some (.int (n + m))) (hm : m ≠ 0 → False' x L c m) : Said n t x L c e' := by
  obtain ⟨h14, a, ha, hb, hk⟩ := h
  obtain ⟨v, i, b, hv, hi, hput, rfl⟩ := put_some hx ha
  cases hp.symm.trans hi
  cases (eval_var e 14).symm.trans hv |>.symm.trans h14 |> Option.some.inj
  exact ⟨by rw [List.getElem?_set_ne (by omega)]; exact h14, b, List.getElem?_set_self (by omega), hb.put (by omega) hput, hk.put hput hm⟩

/-- `no[n + m] == t` -/
theorem Said.get {n t x L c} {e : Env} {p : Expr} {m : Int} (h : Said n t x L c e) (hp : p.eval C e = some (.int (n + m)))
    (ht : (Expr.op2 .eq (.op2 .get (.var 13) p) (.var 14)).eval C e = some (.bool true)) : False' x L c m := by
  obtain ⟨h14, a, ha, -, hk⟩ := h
  obtain ⟨z, h1, h2⟩ := eq_true ht
  rw [eval_var, h14] at h2
  cases h2
  rw [eval_op2 ((eval_var _ _).trans ha) hp] at h1
  by_cases h0 : m = 0
  · intro σ _; subst h0; simp [value]
  · exact hk m h0 h1

/-- A new check: nothing is said yet. -/
theorem Said.start {n x L c} {e e' : Env} {a t} (h1 : e[13]? = some (.list a)) (h2 : e[14]? = some (.int t)) (hb : Before (t + 1) a)
    (hl : 14 < e.length) (h : (Stmt.set 14 noPath (.op2 .add (.var 14) (.const (.int 1)))).exec C e = some e') :
    Said n (t + 1) x L c e' := by
  obtain ⟨v, hv, rfl⟩ := set_some h
  rw [eval_op2 ((eval_var _ _).trans h2) (eval_const _ _), op_add] at hv
  cases hv
  refine ⟨List.getElem?_set_self (by omega), a, by rw [List.getElem?_set_ne (by omega)]; exact h1, fun j v hv => ?_, fun l _ hv => ?_⟩
  · obtain ⟨z, rfl, hz⟩ := hb j v hv; exact ⟨z, rfl, by omega⟩
  · obtain ⟨z, e, hz⟩ := hb _ _ hv; cases e; omega

/-- The round of the function, and what comes after a clause was found for a hint. -/
def roundBody : Stmt := (arjun.reduce.body.nth 11).round
def stepBody : Stmt := (roundBody.nth 2).round
def unitBody : Stmt := (stepBody.nth 6).round.drop 2

/-- Clause `d` is true. Either all of its literals but one are false, and then that one is true; or all are, and we are done. -/
theorem unit_some {n : Nat} {t x : Int} {L : List (List Int)} {c d : List Int} {e e' : Env} {done : Bool} (hl : e.length = 40)
    (h : unitBody.exec C e = some e') (h4 : e[4]? = some (.int n)) (hs : Said n t x L c e) (h26 : e[26]? = some (ints d))
    (h24 : e[24]? = some (.bool done)) (hd : ∀ σ, Bad x L c σ → ∃ l ∈ d, value x σ l = true) :
    Said n t x L c e' ∧ ∃ done', e'[24]? = some (.bool done') ∧ (done' = true → done = true ∨ ∀ σ, ¬ Bad x L c σ) := by
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨e3, h3, h5⟩ := seq_some h
  obtain ⟨l1, k1⟩ := exec_keeps h1
  obtain ⟨l2, k2⟩ := exec_keeps h2
  obtain ⟨l3, k3⟩ := exec_keeps h3
  have s1 := hs.keep h1 rfl rfl
  have s2 := s1.keep h2 rfl rfl
  have s3 := s2.keep h3 rfl rfl
  have h27 : e1[27]? = some (.int 0) := by
    obtain ⟨v, hv, rfl⟩ := set_some h1; cases hv; exact List.getElem?_set_self (by omega)
  have u := loop_keeps (n := d.length) (fun j e => ∃ u, e[27]? = some (.int u) ∧
      ∀ i (h : i < d.length), i < j → (d[i] = u ∧ u ≠ 0) ∨ False' x L c d[i]) h2
    (by rw [eval_op1 ((eval_var _ _).trans ((k1 26 rfl).trans h26)), len_ints]) (by omega) ⟨0, h27, fun j _ hj => absurd hj (Nat.not_lt_zero j)⟩ (by
      rintro j e e' hj hle hk h9 ⟨e0, ⟨u, hu, ih⟩, h0⟩ h
      have hu : e[27]? = some (.int u) := (h0 27 (by decide)).trans hu
      have h4' : e[4]? = some (.int n) := (hk 4 rfl).trans ((k1 4 rfl).trans h4)
      have h26' : e[26]? = some (ints d) := (hk 26 rfl).trans ((k1 26 rfl).trans h26)
      have hs' : Said n t x L c e := by unfold Said; rw [hk 13 rfl, hk 14 rfl]; exact s1
      have item : (Expr.op2 .get (.var 26) (.var 9)).eval C e = some (.int d[j]) := by
        rw [eval_op2 ((eval_var _ _).trans h26') ((eval_var _ _).trans h9), get_ints hj]
      rcases ite_some h with ⟨h1, h⟩ | ⟨h1, h⟩
      · obtain ⟨e1, h2, h6⟩ := seq_some h
        obtain ⟨h3, rfl⟩ := require_some h2
        obtain ⟨y, hy, hy'⟩ := eq_true h3
        cases hy'
        rw [eval_var, hu] at hy
        cases hy
        obtain ⟨v, hv, rfl⟩ := set_some h6
        cases item.symm.trans hv
        refine ⟨_, List.getElem?_set_self (by omega), fun i hi hij => ?_⟩
        by_cases e : i = j
        · subst e
          by_cases h0 : d[i] = 0
          · right; intro σ _; simp [value, h0]
          · exact .inl ⟨rfl, h0⟩
        · exact .inr ((ih i hi (by omega)).resolve_left fun h => h.2 rfl)
      · cases h
        refine ⟨u, hu, fun i hi hij => ?_⟩
        by_cases e : i = j
        · subst e
          right
          obtain ⟨y, hy, h⟩ := op1_some h1
          have : y = .bool true := by
            match y with
            | .bool true => rfl
            | .bool false => cases h
            | .int _ => cases h
            | .list _ => cases h
          subst this
          exact hs'.get ((eval_op2 ((eval_var _ _).trans h4') item).trans (op_add _ _)) hy
        · exact ih i hi (by omega))
  obtain ⟨u, hu, hall⟩ := u
  have key (σ) (hσ : Bad x L c σ) : u ≠ 0 ∧ value x σ u = true := by
    obtain ⟨m, hm, e⟩ := hd σ hσ
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    rcases hall i hi hi with ⟨h1, h0⟩ | h
    · exact ⟨h0, h1 ▸ e⟩
    · rw [h σ hσ] at e; cases e
  have h27' : e3[27]? = some (.int u) := (k3 27 rfl).trans hu
  have h4' : e3[4]? = some (.int n) := (k3 4 rfl).trans ((k2 4 rfl).trans ((k1 4 rfl).trans h4))
  have h24' : e2[24]? = some (.bool done) := (k2 24 rfl).trans ((k1 24 rfl).trans h24)
  refine ⟨s3.put h5 (by omega) (m := -u) ?_ ?_, ?_⟩
  · ev [h4', h27']
  · intro _ σ hσ
    obtain ⟨h0, e⟩ := key σ hσ
    have := (value_iff.mp e).1
    apply Bool.eq_false_iff.mpr
    intro e'
    have h1 := (value_iff.mp e').1
    rw [lit_neg h0, this] at h1; cases h1
  · rw [(exec_keeps h5).2 24 rfl]
    rcases ite_some h3 with ⟨h, h3⟩ | ⟨-, h3⟩
    · obtain ⟨v, hv, rfl⟩ := set_some h3
      cases hv
      refine ⟨true, List.getElem?_set_self (by omega), fun _ => .inr fun σ hσ => (key σ hσ).1 ?_⟩
      obtain ⟨y, hy, hy'⟩ := eq_true h
      cases hy'
      rw [eval_var, hu] at hy
      cases hy; rfl
    · cases h3; exact ⟨done, h24', .inl⟩

end Cert.Arjun
