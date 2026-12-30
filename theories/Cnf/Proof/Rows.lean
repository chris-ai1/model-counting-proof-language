import Cnf.Proof.Math
import ProofKit.Load
import ProofKit.Rows
/-
All assignments as rows. A row has the values of the variables 1 .. n at the places 1 .. n, and false at place 0.
-/
namespace Cert.Cnf
open Cert Cert.Count

def table (n : Nat) : List (List Bool) := (rows n).map (false :: ·)

theorem table_length {n r} (h : r ∈ table n) : r.length = n + 1 := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h; simp [rows_length hs]

theorem table_pos (n : Nat) : 0 < (table n).length := by simp [table, rows_pos]

theorem table_zero {n r} (h : r ∈ table n) : ofRow r 0 = false := by
  obtain ⟨s, -, rfl⟩ := List.mem_map.mp h; rfl

theorem row_ext {n : Nat} {r s : List Bool} (hr : r.length = n + 1) (hs : s.length = n + 1)
    (h : ∀ v, v ≤ n → ofRow r v = ofRow s v) : r = s := by
  apply List.ext_getElem (by omega)
  intro i h1 h2
  have := h i (by omega)
  simpa [ofRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this

theorem table_ext {n r s} (hr : r ∈ table n) (hs : s ∈ table n) (h : ∀ v, 1 ≤ v → v ≤ n → ofRow r v = ofRow s v) : r = s :=
  row_ext (table_length hr) (table_length hs) fun v hv => by
    cases v with
    | zero => rw [table_zero hr, table_zero hs]
    | succ v => exact h _ (by omega) hv

theorem rows_all (n : Nat) (σ : Assignment) : (List.range n).map σ ∈ rows n := by
  induction n with
  | zero => simp [rows]
  | succ n ih =>
    rw [List.range_succ, List.map_append]
    refine List.mem_flatMap.mpr ⟨_, ih, ?_⟩
    cases h : σ n <;> simp [h]

theorem table_all (n : Nat) (σ : Assignment) : ∃ r ∈ table n, ∀ v, 1 ≤ v → v ≤ n → ofRow r v = σ v := by
  refine ⟨_, List.mem_map.mpr ⟨_, rows_all n (fun v => σ (v + 1)), rfl⟩, fun v h1 h2 => ?_⟩
  obtain ⟨v, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  simp [ofRow, List.getD_eq_getElem?_getD, List.getElem?_range (show v < n by omega)]

theorem rows_nodup : ∀ n, (rows n).Nodup
  | 0 => by simp [rows]
  | n + 1 => by
    unfold List.Nodup rows
    rw [List.pairwise_flatMap]
    refine ⟨fun r _ => by simp, (rows_nodup n).imp fun {r s} hne x hx y hy e => ?_⟩
    simp at hx hy
    apply hne
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp at e ⊢ <;> exact e

theorem table_nodup (n : Nat) : (table n).Nodup := by
  unfold table List.Nodup
  rw [List.pairwise_map]
  exact (rows_nodup n).imp fun h e => h (List.cons.inj e).2

end Cert.Cnf
