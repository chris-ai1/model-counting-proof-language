import Parts.Proof.Math
import ProofKit.Load
import ProofKit.Rows
/-
The two bounds of a part as numbers of rows, which is how `parts.lib` defines them. A row has the values of the
variables 1 .. n at the places 1 .. n, and false at place 0.
-/
namespace Cert.Parts
open Cert Cert.Count

def table (n : Nat) : List (List Bool) := (rows n).map (false :: ·)

/-- The row with the values of `σ` on the variables in `V`, false otherwise. -/
def cut (n V : Nat) (σ : Assignment) : List Bool := (List.range (n + 1)).map fun v => σ v && (decide (1 ≤ v) && V.testBit v)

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

theorem cut_get {n V : Nat} {σ : Assignment} {v : Nat} (h : v ≤ n) :
    ofRow (cut n V σ) v = (σ v && (decide (1 ≤ v) && V.testBit v)) := by
  simp [ofRow, cut, List.getD_eq_getElem?_getD, List.getElem?_range (show v < n + 1 by omega)]

theorem cut_in {n V : Nat} {σ : Assignment} {v : Nat} (h : In n V v) : ofRow (cut n V σ) v = σ v := by
  rw [cut_get h.2.1]; simp [h.1, h.2.2]

theorem cut_mem (n V : Nat) (σ : Assignment) : cut n V σ ∈ table n := by
  obtain ⟨r, hr, h⟩ := table_all n fun v => σ v && (decide (1 ≤ v) && V.testBit v)
  have : cut n V σ = r := row_ext (by simp [cut]) (table_length hr) fun v hv => by
    rw [cut_get hv]
    cases v with
    | zero => rw [table_zero hr]; simp
    | succ v => rw [h _ (by omega) hv]
  rwa [this]

theorem cut_agree {n V : Nat} {σ τ : Assignment} (h : Agree n V σ τ) : cut n V σ = cut n V τ :=
  row_ext (n := n) (by simp [cut]) (by simp [cut]) fun v hv => by
    rw [cut_get hv, cut_get hv]
    by_cases h1 : 1 ≤ v
    · cases e : V.testBit v
      · simp
      · rw [h v ⟨h1, hv, e⟩]
    · simp [h1]

theorem agree_of_cut {n V : Nat} {σ τ : Assignment} (h : cut n V σ = cut n V τ) : Agree n V σ τ := fun v hv => by
  rw [← cut_in (σ := σ) hv, h, cut_in hv]

/-- Different elements of `ys` are not more than `ys` has. -/
theorem nodup_length {α} [DecidableEq α] : ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => by simp
  | x :: xs, ys, hd, h => by
    obtain ⟨hx, hd⟩ := List.nodup_cons.mp hd
    have hm := h x List.mem_cons_self
    have := nodup_length hd (ys := ys.erase x) fun y hy =>
      (List.mem_erase_of_ne fun e : y = x => hx (e ▸ hy)).mpr (h y (List.mem_cons_of_mem _ hy))
    rw [List.length_erase_of_mem hm] at this
    have := List.length_pos_of_mem hm
    simp; omega

/-! The bound from above -/

theorem upper_of {n V k : Nat} {Q : Assignment → Prop} {p : List Bool → Bool}
    (hq : ∀ σ τ, (∀ v, 1 ≤ v → v ≤ n → σ v = τ v) → Q σ → Q τ)
    (hp : ∀ r ∈ table n, Q (ofRow r) → p (cut n V (ofRow r)) = true)
    (h : (table n).countP p ≤ k) : Upper n V Q k := by
  rw [List.countP_eq_length_filter] at h
  refine ⟨((table n).filter p).map ofRow ++ List.replicate (k - ((table n).filter p).length) (fun _ => false), by simp; omega, ?_⟩
  intro σ hσ
  obtain ⟨r, hr, e⟩ := table_all n σ
  have hc := hp r hr (hq _ _ (fun v h1 h2 => (e v h1 h2).symm) hσ)
  refine ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨cut_mem n V _, hc⟩, rfl⟩), fun v hv => ?_⟩
  rw [cut_in hv, e v hv.1 hv.2.1]

theorem of_upper {n V k : Nat} {Q : Assignment → Prop} {p : List Bool → Bool}
    (hp : ∀ r ∈ table n, p r = true → ∃ s ∈ table n, Q (ofRow s) ∧ r = cut n V (ofRow s))
    (h : Upper n V Q k) : (table n).countP p ≤ k := by
  obtain ⟨L, rfl, h⟩ := h
  rw [List.countP_eq_length_filter]
  have := nodup_length (xs := (table n).filter p) (ys := L.map (cut n V)) ((table_nodup n).filter _) fun r hr => by
    obtain ⟨hr, hpr⟩ := List.mem_filter.mp hr
    obtain ⟨s, -, hs, rfl⟩ := hp r hr hpr
    obtain ⟨τ, hτ, a⟩ := h _ hs
    exact List.mem_map.mpr ⟨τ, hτ, (cut_agree a).symm⟩
  simpa using this

/-! The bound from below -/

theorem lower_of {cs n V K k} {p : List Bool → Bool}
    (hp : ∀ r ∈ table n, p r = true → cut n V (ofRow r) = r ∧ Settled cs n V K (ofRow r))
    (h : k ≤ (table n).countP p) : Lower cs n V K [] k := by
  rw [List.countP_eq_length_filter] at h
  have sub {r} (hr : r ∈ ((table n).filter p).take k) := List.mem_filter.mp (List.mem_of_mem_take hr)
  refine ⟨(((table n).filter p).take k).map ofRow, by simp; omega, ?_, ?_⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (((table_nodup n).filter p).sublist (List.take_sublist _ _))
    intro r s hr hs hne ha
    have := cut_agree ha
    rw [(hp r (sub hr).1 (sub hr).2).1, (hp s (sub hs).1 (sub hs).2).1] at this
    exact hne this
  · intro τ hτ
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hτ
    exact ⟨(hp r (sub hr).1 (sub hr).2).2, by simp⟩

theorem of_lower {cs n V K k} {p : List Bool → Bool}
    (hp : ∀ r ∈ table n, cut n V (ofRow r) = r → Settled cs n V K (ofRow r) → p r = true)
    (h : Lower cs n V K [] k) : k ≤ (table n).countP p := by
  obtain ⟨L, rfl, hd, h⟩ := h
  rw [List.countP_eq_length_filter]
  have := nodup_length (xs := L.map (cut n V)) (ys := (table n).filter p)
    (by
      unfold List.Nodup
      rw [List.pairwise_map]
      exact hd.imp fun hn e => hn (agree_of_cut e))
    (fun r hr => by
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hr
      refine List.mem_filter.mpr ⟨cut_mem n V τ, hp _ (cut_mem n V τ) ?_ ?_⟩
      · exact cut_agree fun v hv => cut_in hv
      · exact (h τ hτ).1.keep fun v hv => ⟨hv, cut_in hv⟩)
  simpa using this

/-! At the root -/

/-- All variables, all clauses (up to those that are always true), and nothing outside: this is the count. -/
theorem root_count {cs : List (List Int)} {n V K k : Nat} (hV : ∀ v, 1 ≤ v → v ≤ n → V.testBit v = true)
    (hK : ∀ i c, cs[i]? = some c → K.testBit i = true ∨ ∀ σ, clause σ c = true) (h : PartOk cs n V [] K k) :
    (table n).countP (fun r => cnf (ofRow r) cs) = k := by
  have full {r} (hr : r ∈ table n) : cut n V (ofRow r) = r :=
    table_ext (cut_mem _ _ _) hr fun v h1 h2 => cut_in ⟨h1, h2, hV v h1 h2⟩
  apply Nat.le_antisymm
  · exact of_upper (V := V) (fun r hr hp => ⟨r, hr, ⟨hp, rfl⟩, (full hr).symm⟩) h.upper
  · refine of_lower (fun r _ _ hs => ?_) h.lower
    refine List.all_eq_true.mpr fun c hm => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    rcases hK i _ (List.getElem?_eq_getElem hi) with hk | hk
    · obtain ⟨l, hl, -, e⟩ := hs i _ (List.getElem?_eq_getElem hi) hk
      exact List.any_eq_true.mpr ⟨l, hl, e⟩
    · exact hk _

end Cert.Parts
