import ProofKit.CountMath
/-
Decision diagrams as mathematics: the value of a node, and why the steps of `ddAnd`, `ddExists` and `ddCofactor` are right.
This is the part of the proof of `diagrams.lib` that does not depend on how the library is written. What is missing is in the README.
-/
namespace Cert.Diagrams
open Cert

theorem ifp {α} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by simp [h]
theorem ifn {α} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) : (if c then a else b) = b := by simp [h]

/-- A node: its variable, and the nodes for false and for true. -/
abbrev Nd := Nat × Nat × Nat

/-- Nodes 0 and 1 are there and have the variable 0. Each other node has a variable, and names nodes before it. -/
def Shaped (ns : List Nd) : Prop :=
  2 ≤ ns.length ∧ ∀ i (h : i < ns.length), (i < 2 → ns[i].1 = 0) ∧ (2 ≤ i → 0 < ns[i].1 ∧ ns[i].2.1 < i ∧ ns[i].2.2 < i)

/-- The values of the nodes so far, and that of the next one. -/
def next (σ : Assignment) (acc : List Bool) (d : Nd) : List Bool :=
  acc ++ [if acc.length < 2 then decide (acc.length = 1) else if σ d.1 then acc.getD d.2.2 false else acc.getD d.2.1 false]

/-- The value of each node, as `values` of the library computes it. -/
def vals (ns : List Nd) (σ : Assignment) : List Bool := ns.foldl (next σ) []

/-- The value of node `i`. -/
def ev (ns : List Nd) (σ : Assignment) (i : Nat) : Bool := (vals ns σ).getD i false

theorem foldl_length (σ : Assignment) : ∀ (ns : List Nd) (acc : List Bool), (ns.foldl (next σ) acc).length = acc.length + ns.length := by
  intro ns
  induction ns with
  | nil => intro acc; rfl
  | cons d ns ih => intro acc; rw [List.foldl_cons, ih]; simp [next]; omega

theorem foldl_get (σ : Assignment) : ∀ (ns : List Nd) (acc : List Bool) (i : Nat), i < acc.length →
    (ns.foldl (next σ) acc).getD i false = acc.getD i false := by
  intro ns
  induction ns with
  | nil => intro acc i _; rfl
  | cons d ns ih =>
    intro acc i h
    rw [List.foldl_cons, ih _ i (by simp [next]; omega)]
    simp [next, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem take_length {ns : List Nd} (σ : Assignment) {i : Nat} (h : i < ns.length) : ((ns.take i).foldl (next σ) []).length = i := by
  rw [foldl_length]; simp; omega

theorem ev_key {ns : List Nd} (σ : Assignment) {i : Nat} (h : i < ns.length) {c : Nat} (hc : c < i + 1) :
    ev ns σ c = (next σ ((ns.take i).foldl (next σ) []) ns[i]).getD c false := by
  have e : ns = ns.take i ++ ns[i] :: ns.drop (i + 1) := by rw [List.getElem_cons_drop, List.take_append_drop]
  have hl := take_length σ h
  rw [ev, vals]
  conv => lhs; rw [e]
  rw [List.foldl_append, List.foldl_cons, foldl_get _ _ _ _ (by simp [next]; omega)]

theorem ev_low {ns : List Nd} (σ : Assignment) {i : Nat} (h : i < ns.length) {c : Nat} (hc : c < i) :
    ev ns σ c = ((ns.take i).foldl (next σ) []).getD c false := by
  rw [ev_key σ h (by omega)]
  simp only [next, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by rw [take_length σ h]; exact hc)]

theorem ev_same {ns : List Nd} (σ : Assignment) {i : Nat} (h : i < ns.length) :
    ev ns σ i = if i < 2 then decide (i = 1) else if σ ns[i].1 then ((ns.take i).foldl (next σ) []).getD ns[i].2.2 false
      else ((ns.take i).foldl (next σ) []).getD ns[i].2.1 false := by
  rw [ev_key σ h (Nat.lt_succ_self i)]
  simp only [next, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [take_length σ h]; exact Nat.le_refl i)]
  simp [take_length σ h]

theorem ev_zero {ns : List Nd} (hs : Shaped ns) (σ : Assignment) : ev ns σ 0 = false := by
  rw [ev_same σ (show 0 < ns.length by have := hs.1; omega)]; rfl

theorem ev_one {ns : List Nd} (hs : Shaped ns) (σ : Assignment) : ev ns σ 1 = true := by
  rw [ev_same σ (show 1 < ns.length by have := hs.1; omega)]; rfl

/-- The value of a node follows from the two below it. -/
theorem ev_node {ns : List Nd} (hs : Shaped ns) (σ : Assignment) {i : Nat} (h : i < ns.length) (h2 : 2 ≤ i) :
    ev ns σ i = if σ ns[i].1 then ev ns σ ns[i].2.2 else ev ns σ ns[i].2.1 := by
  obtain ⟨-, hlo, hhi⟩ := (hs.2 i h).2 h2
  rw [ev_same σ h, ev_low σ h hlo, ev_low σ h hhi, ifn (by omega)]

/-- The node that `a` becomes once `v` has the value `b`. -/
def below (ns : List Nd) (a v : Nat) (b : Bool) : Nat :=
  if (ns.getD a (0, 0, 0)).1 = v then (if b then (ns.getD a (0, 0, 0)).2.2 else (ns.getD a (0, 0, 0)).2.1) else a

theorem ev_below {ns : List Nd} (hs : Shaped ns) (σ : Assignment) {a v : Nat} (ha : a < ns.length) (hv : v ≠ 0) :
    ev ns σ (below ns a v (σ v)) = ev ns σ a := by
  have e : ns.getD a (0, 0, 0) = ns[a] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
  rw [below, e]
  by_cases hva : ns[a].1 = v
  · have h2 : 2 ≤ a := Nat.le_of_not_lt fun h => hv (hva.symm.trans ((hs.2 a ha).1 h))
    rw [ifp hva, ev_node hs σ ha h2, hva]
    cases σ v <;> rfl
  · rw [ifn hva]

/-! `and` and `or` of two diagrams -/

/-- A step: node `r` of the new diagram stands for node `a` of one diagram with node `b` of the other. -/
structure St where
  a : Nat
  b : Nat
  v : Nat
  r : Nat
  lo : Nat
  hi : Nat

def op (both : Bool) (p q : Bool) : Bool := if both then p && q else p || q

/-- What `combines` of the library checks for step `k`. -/
def StepOk (both : Bool) (xs ys ns : List Nd) (ss : List St) (k : Nat) (s : St) : Prop :=
  if s.v = 0 then
    (if both then (s.a = 0 ∨ s.b = 0) ∧ s.r = 0 ∨ s.a = 1 ∧ s.b = 1 ∧ s.r = 1 else s.a = 0 ∧ s.b = 0 ∧ s.r = 0 ∨ (s.a = 1 ∨ s.b = 1) ∧ s.r = 1)
  else s.a < xs.length ∧ s.b < ys.length ∧ s.r < ns.length ∧ ∀ t : Bool, ∃ (j : Nat) (hj : j < ss.length), j < k ∧
    ss[j].a = below xs s.a s.v t ∧ ss[j].b = below ys s.b s.v t ∧ ss[j].r = below ns s.r s.v t

/-- Each step is right: its node of the new diagram is the `and`, or the `or`, of the two nodes that it stands for. -/
theorem combine_sound {both : Bool} {xs ys ns : List Nd} {ss : List St} (hx : Shaped xs) (hy : Shaped ys) (hn : Shaped ns)
    (h : ∀ k (hk : k < ss.length), StepOk both xs ys ns ss k ss[k]) (σ : Assignment) :
    ∀ k (hk : k < ss.length), ev ns σ ss[k].r = op both (ev xs σ ss[k].a) (ev ys σ ss[k].b) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro hk
    have hs := h k hk
    unfold StepOk at hs
    by_cases hv : ss[k].v = 0
    · rw [ifp hv] at hs
      cases both
      · rcases hs with ⟨ha, hb, hr⟩ | ⟨hab, hr⟩
        · rw [ha, hb, hr, ev_zero hx, ev_zero hy, ev_zero hn]; rfl
        · rw [hr, ev_one hn]
          rcases hab with ha | hb
          · rw [ha, ev_one hx]; rfl
          · rw [hb, ev_one hy]; simp [op]
      · rcases hs with ⟨hab, hr⟩ | ⟨ha, hb, hr⟩
        · rw [hr, ev_zero hn]
          rcases hab with ha | hb
          · rw [ha, ev_zero hx]; rfl
          · rw [hb, ev_zero hy]; simp [op]
        · rw [ha, hb, hr, ev_one hx, ev_one hy, ev_one hn]; rfl
    · rw [ifn hv] at hs
      obtain ⟨ha, hb, hr, hs⟩ := hs
      obtain ⟨j, hj, hjk, e1, e2, e3⟩ := hs (σ ss[k].v)
      rw [← ev_below hn σ hr hv, ← ev_below hx σ ha hv, ← ev_below hy σ hb hv, ← e1, ← e2, ← e3]
      exact ih j hjk hj

/-! A diagram with one variable set -/

/-- A step: node `r` of the new diagram stands for node `a` of the old one. -/
structure Mv where
  a : Nat
  r : Nat
  lo : Nat
  hi : Nat

/-- What `ddCofactor` of the library checks for step `k`. -/
def MoveOk (xs ns : List Nd) (v : Nat) (b : Bool) (ss : List Mv) (k : Nat) (s : Mv) : Prop :=
  if s.a < 2 then s.r = s.a
  else ∃ (ha : s.a < xs.length) (l h : Nat) (hl : l < ss.length) (hh : h < ss.length), l < k ∧ h < k ∧
    if xs[s.a].1 = v then (if b then ss[h].a = xs[s.a].2.2 ∧ s.r = ss[h].r else ss[l].a = xs[s.a].2.1 ∧ s.r = ss[l].r)
    else s.r < ns.length ∧ ss[l].a = xs[s.a].2.1 ∧ ss[l].r = below ns s.r xs[s.a].1 false ∧
      ss[h].a = xs[s.a].2.2 ∧ ss[h].r = below ns s.r xs[s.a].1 true

/-- Each step is right: its node of the new diagram is the old node, with `v` set to `b`. -/
theorem cofactor_sound {xs ns : List Nd} {v : Nat} {b : Bool} {ss : List Mv} (hx : Shaped xs) (hn : Shaped ns)
    (h : ∀ k (hk : k < ss.length), MoveOk xs ns v b ss k ss[k]) (σ : Assignment) :
    ∀ k (hk : k < ss.length), ev ns σ ss[k].r = ev xs (upd σ v b) ss[k].a := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro hk
    have hs := h k hk
    unfold MoveOk at hs
    by_cases h2 : ss[k].a < 2
    · rw [ifp h2] at hs
      rw [hs]
      have : ss[k].a = 0 ∨ ss[k].a = 1 := by omega
      rcases this with e | e
      · rw [e, ev_zero hx, ev_zero hn]
      · rw [e, ev_one hx, ev_one hn]
    · rw [ifn h2] at hs
      obtain ⟨ha, l, h', hl, hh, hlk, hhk, hs⟩ := hs
      have h2 : 2 ≤ ss[k].a := by omega
      rw [ev_node hx _ ha h2]
      by_cases hv : xs[ss[k].a].1 = v
      · rw [ifp hv] at hs
        have e : upd σ v b xs[ss[k].a].1 = b := by simp [upd, hv]
        rw [e]
        cases b
        · simp only [Bool.false_eq_true, ite_false] at hs ⊢
          rw [hs.2, ← hs.1]; exact ih l hlk hl
        · simp only [ite_true] at hs ⊢
          rw [hs.2, ← hs.1]; exact ih h' hhk hh
      · rw [ifn hv] at hs
        obtain ⟨hr, e1, e2, e3, e4⟩ := hs
        have hu : xs[ss[k].a].1 ≠ 0 := by have := ((hx.2 _ ha).2 h2).1; omega
        have e : upd σ v b xs[ss[k].a].1 = σ xs[ss[k].a].1 := by simp [upd, hv]
        rw [e, ← ev_below hn σ hr hu]
        cases hσ : σ xs[ss[k].a].1
        · simp only [Bool.false_eq_true, ite_false]
          rw [← e2, ← e1]; exact ih l hlk hl
        · simp only [ite_true]
          rw [← e4, ← e3]; exact ih h' hhk hh

end Cert.Diagrams
