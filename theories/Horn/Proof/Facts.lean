import Diagrams.Proof.Math
/-
The facts of `horn.lib`, as mathematics: one list for all that is known about `and` and `or` of two nodes of one list of nodes.
-/
namespace Cert.Horn
open Cert Cert.Diagrams

/-- A fact: node `r` is the `and` (`both`) or the `or` of the nodes `a` and `b`. -/
structure Ft where
  both : Bool
  a : Nat
  b : Nat
  v : Nat
  r : Nat
  lo : Nat
  hi : Nat

/-- What `factOk` of the library checks for fact `k`. The order of `a` and `b` is free. -/
def FactOk (ns : List Nd) (fs : List Ft) (k : Nat) (s : Ft) : Prop :=
  s.a < ns.length ∧ s.b < ns.length ∧ s.r < ns.length ∧
  if s.v = 0 then
    (if s.both then (s.a = 0 ∨ s.b = 0) ∧ s.r = 0 ∨ s.a = 1 ∧ s.r = s.b ∨ s.b = 1 ∧ s.r = s.a ∨ s.a = s.b ∧ s.r = s.a
      else (s.a = 1 ∨ s.b = 1) ∧ s.r = 1 ∨ s.a = 0 ∧ s.r = s.b ∨ s.b = 0 ∧ s.r = s.a ∨ s.a = s.b ∧ s.r = s.a)
  else ∀ t : Bool, ∃ (j : Nat) (hj : j < fs.length), j < k ∧ fs[j].both = s.both ∧
    (fs[j].a = below ns s.a s.v t ∧ fs[j].b = below ns s.b s.v t ∨ fs[j].a = below ns s.b s.v t ∧ fs[j].b = below ns s.a s.v t) ∧
    fs[j].r = below ns s.r s.v t

theorem op_comm (both p q : Bool) : op both p q = op both q p := by
  cases both <;> cases p <;> cases q <;> rfl

/-- Each fact is right, under every assignment. -/
theorem facts_sound {ns : List Nd} {fs : List Ft} (hn : Shaped ns) (h : ∀ k (hk : k < fs.length), FactOk ns fs k fs[k])
    (σ : Assignment) : ∀ k (hk : k < fs.length), ev ns σ fs[k].r = op fs[k].both (ev ns σ fs[k].a) (ev ns σ fs[k].b) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro hk
    obtain ⟨ha, hb, hr, hs⟩ := h k hk
    by_cases hv : fs[k].v = 0
    · rw [ifp hv] at hs
      cases hbo : fs[k].both
      · rw [hbo] at hs
        simp only [Bool.false_eq_true, ite_false] at hs
        rcases hs with ⟨hab, e⟩ | ⟨e1, e⟩ | ⟨e1, e⟩ | ⟨e1, e⟩
        · rw [e, ev_one hn]
          rcases hab with e1 | e1 <;> rw [e1, ev_one hn] <;> simp [op]
        · rw [e, e1, ev_zero hn]; simp [op]
        · rw [e, e1, ev_zero hn]; simp [op]
        · rw [e, ← e1]; simp [op]
      · rw [hbo] at hs
        simp only [ite_true] at hs
        rcases hs with ⟨hab, e⟩ | ⟨e1, e⟩ | ⟨e1, e⟩ | ⟨e1, e⟩
        · rw [e, ev_zero hn]
          rcases hab with e1 | e1 <;> rw [e1, ev_zero hn] <;> simp [op]
        · rw [e, e1, ev_one hn]; simp [op]
        · rw [e, e1, ev_one hn]; simp [op]
        · rw [e, ← e1]; simp [op]
    · rw [ifn hv] at hs
      obtain ⟨j, hj, hjk, eb, eab, er⟩ := hs (σ fs[k].v)
      have := ih j hjk hj
      rw [er, eb, ev_below hn σ hr hv] at this
      rw [this]
      rcases eab with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2, ev_below hn σ ha hv, ev_below hn σ hb hv]
      · rw [e1, e2, ev_below hn σ ha hv, ev_below hn σ hb hv, op_comm]

/-- info: 'Cert.Horn.facts_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms facts_sound

end Cert.Horn
