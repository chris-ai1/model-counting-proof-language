import Components.Proof.Math
import Cnf.Proof.Rows
/-
The two bounds of a component as numbers of rows, which is how `components.lib` defines them.
-/
namespace Cert.Components
open Cert Cert.Count Cert.Cnf

/-- The row with the values of `σ` on the variables in `V`, false otherwise. -/
def cut (n V : Nat) (σ : Assignment) : List Bool := (List.range (n + 1)).map fun v => σ v && (decide (1 ≤ v) && V.testBit v)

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

/-- `W`: the variables whose values count. -/
theorem lower_of {cs n O V K k} {p : List Bool → Bool}
    (hp : ∀ b ∈ table n, p b = true → ∃ r ∈ table n, Settled cs n V K (ofRow r) ∧ cut n (V &&& O) (ofRow r) = b)
    (h : k ≤ (table n).countP p) : Lower cs n O V K [] k := by
  classical
  rw [List.countP_eq_length_filter] at h
  have sub {r} (hr : r ∈ ((table n).filter p).take k) := List.mem_filter.mp (List.mem_of_mem_take hr)
  let g (b : List Bool) : Assignment := if h : ∃ r ∈ table n, Settled cs n V K (ofRow r) ∧ cut n (V &&& O) (ofRow r) = b then ofRow h.choose else fun _ => false
  have hg {b} (hb : b ∈ ((table n).filter p).take k) : Settled cs n V K (g b) ∧ cut n (V &&& O) (g b) = b := by
    have := hp b (sub hb).1 (sub hb).2
    simp only [g, dif_pos this]
    exact this.choose_spec.2
  refine ⟨(((table n).filter p).take k).map g, by simp; omega, ?_, ?_⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (((table_nodup n).filter p).sublist (List.take_sublist _ _))
    intro r s hr hs hne ha
    have := cut_agree ha
    rw [(hg hr).2, (hg hs).2] at this
    exact hne this
  · intro τ hτ
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hτ
    exact ⟨(hg hb).1, by simp⟩

/-- `k` assignments that differ on `W`: each gives another row. -/
theorem distinct_rows {n W : Nat} {p : List Bool → Bool} {L : List Assignment} (hd : L.Pairwise (fun σ τ => ¬ Agree n W σ τ))
    (hp : ∀ τ ∈ L, p (cut n W τ) = true) : L.length ≤ (table n).countP p := by
  rw [List.countP_eq_length_filter]
  have := nodup_length (xs := L.map (cut n W)) (ys := (table n).filter p)
    (by
      unfold List.Nodup
      rw [List.pairwise_map]
      exact hd.imp fun hn e => hn (agree_of_cut e))
    (fun r hr => by
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hr
      exact List.mem_filter.mpr ⟨cut_mem n W τ, hp τ hτ⟩)
  simpa using this

theorem of_lower {cs n O V K k} {p : List Bool → Bool}
    (hp : ∀ r ∈ table n, Settled cs n V K (ofRow r) → p (cut n (V &&& O) (ofRow r)) = true)
    (h : Lower cs n O V K [] k) : k ≤ (table n).countP p := by
  obtain ⟨L, rfl, hd, h⟩ := h
  refine distinct_rows hd fun τ hτ => ?_
  obtain ⟨r, hr, e⟩ := table_all n τ
  rw [show cut n (V &&& O) τ = cut n (V &&& O) (ofRow r) from cut_agree fun v hv => (e v hv.1 hv.2.1).symm]
  exact hp r hr ((h τ hτ).1.keep fun v hv => ⟨hv, e v hv.1 hv.2.1⟩)

/-! At the root -/

/-- All variables, all clauses (up to those that are always true), and nothing outside: this is the count. `p`: is this row the shown part
of a model? -/
theorem root_count {cs : List (List Int)} {n S O V K k : Nat} {p : List Bool → Bool} (hc : ∀ c ∈ cs, Scope n c)
    (hp : ∀ b, p b = true ↔ ∃ r ∈ table n, cnf (ofRow r) cs = true ∧ cut n S (ofRow r) = b)
    (hV : ∀ v, 1 ≤ v → v ≤ n → V.testBit v = true)
    (hK : ∀ i c, cs[i]? = some c → K.testBit i = true ∨ ∀ σ, clause σ c = true) (hd : Determines cs n S O)
    (h : ComponentOk cs n S O V [] K k) : (table n).countP p = k := by
  have full {W v} (h : In n W v) : In n (V &&& W) v := in_and.mpr ⟨⟨h.1, h.2.1, hV v h.1 h.2.1⟩, h.2.2⟩
  apply Nat.le_antisymm
  · refine of_upper (V := S) (Q := fun σ => cnf σ cs = true ∧ clause σ [] = false) (fun r _ h => ?_) (h.upper.sub fun v => full)
    obtain ⟨s, hs, h1, h2⟩ := (hp r).mp h
    exact ⟨s, hs, ⟨h1, rfl⟩, h2.symm⟩
  · obtain ⟨L, rfl, hL, h⟩ := h.lower
    have model (τ) (hτ : τ ∈ L) : cnf τ cs = true := by
      refine List.all_eq_true.mpr fun c hm => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      rcases hK i _ (List.getElem?_eq_getElem hi) with hk | hk
      · obtain ⟨l, hl, -, e⟩ := (h τ hτ).1 i _ (List.getElem?_eq_getElem hi) hk
        exact List.any_eq_true.mpr ⟨l, hl, e⟩
      · exact hk _
    have hL : L.Pairwise fun σ τ => ¬ Agree n S σ τ := by
      refine List.Pairwise.imp_of_mem ?_ hL
      intro σ τ h1 h2 hn ha
      exact hn fun v hv => hd σ τ (model σ h1) (model τ h2) ha v ⟨hv.1, hv.2.1, (in_and.mp hv).2⟩
    refine distinct_rows hL fun τ hτ => ?_
    obtain ⟨r, hr, e⟩ := table_all n τ
    exact (hp _).mpr ⟨r, hr, by rw [cnf_agree hc e]; exact model τ hτ, cut_agree fun v hv => e v hv.1 hv.2.1⟩

end Cert.Components
