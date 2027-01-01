import Diagrams.Proof.Math
/-
The step of `layers.lib`, as mathematics. A state is a list of nodes, and it is alive under an assignment if none of them is true.
`sweepStep` sets the variable of the layer in each node: node 0 leaves the state, and with node 1 the state is dead.
-/
namespace Cert.Layers
open Cert Cert.Diagrams

/-- None of the nodes of the state is true. -/
def Alive (ns : List Nd) (σ : Assignment) (t : List Nat) : Prop := ∀ a ∈ t, ev ns σ a = false

/-- The state once `x` has the value `b`, as `sweepStep` makes it. -/
def next (ns : List Nd) (t : List Nat) (x : Nat) (b : Bool) : List Nat := (t.map fun a => below ns a x b).filter (1 < ·)

/-- One of the nodes is node 1 once `x` has the value `b`. -/
def Dead (ns : List Nd) (t : List Nat) (x : Nat) (b : Bool) : Prop := ∃ a ∈ t, below ns a x b = 1

/-- A state is alive exactly if its next state, for the value that the variable has, is not dead and alive. -/
theorem alive_step {ns : List Nd} (hs : Shaped ns) (σ : Assignment) {t : List Nat} (ht : ∀ a ∈ t, a < ns.length) {x : Nat}
    (hx : x ≠ 0) : Alive ns σ t ↔ ¬ Dead ns t x (σ x) ∧ Alive ns σ (next ns t x (σ x)) := by
  constructor
  · intro h
    refine ⟨?_, fun b hb => ?_⟩
    · rintro ⟨a, ha, e⟩
      have := ev_below hs σ (ht a ha) hx
      rw [e, ev_one hs, h a ha] at this
      cases this
    · obtain ⟨hb, -⟩ := List.mem_filter.mp hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      rw [ev_below hs σ (ht a ha) hx]
      exact h a ha
  · rintro ⟨hd, h⟩ a ha
    rw [← ev_below hs σ (ht a ha) hx]
    by_cases h1 : 1 < below ns a x (σ x)
    · exact h _ (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨a, ha, rfl⟩, by simpa using h1⟩)
    · by_cases h0 : below ns a x (σ x) = 0
      · rw [h0, ev_zero hs]
      · exact absurd ⟨a, ha, by omega⟩ hd

/-- info: 'Cert.Layers.alive_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms alive_step

end Cert.Layers
