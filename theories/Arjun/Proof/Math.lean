import Components.Proof.Admitted
/-
Problems that have the same count, or one that is not larger, as mathematics.
-/
namespace Cert.Arjun
open Cert Cert.Count Cert.Cnf Cert.Components

/-- Only the variables 1 .. n are in the set. -/
def Within (n S : Nat) : Prop := ∀ v, S.testBit v = true → 1 ≤ v ∧ v ≤ n

theorem within_setN {n : Nat} {vs : List Int} (h : Components.Vars n vs) : Within n (setN vs) := by
  intro v hv
  obtain ⟨w, hw, rfl⟩ := setN_bit.mp hv
  have := h w hw
  omega

theorem extB_iff {cs : List (List Int)} {n S : Nat} {b : List Bool} :
    extB cs n S [] b = true ↔ ∃ r ∈ table n, cnf (ofRow r) cs = true ∧ cut n S (ofRow r) = b := by
  simp [extB, clause]

/-- If each model of `cs` gives one of `ds` with the same shown variables, then `ds` has no smaller count. -/
theorem projected_le {n m S : Nat} {cs ds : List (List Int)} (hd : InScope m ds) (hn : Within n S) (hm : Within m S)
    (h : ∀ σ, cnf σ cs = true → ∃ τ, cnf τ ds = true ∧ ∀ v, S.testBit v = true → τ v = σ v) : projected n cs S ≤ projected m ds S := by
  have hL : (((table n).filter (extB cs n S [])).map ofRow).Pairwise fun σ τ => ¬ Agree m S σ τ := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ ((table_nodup n).filter _)
    intro r s hr hs hne ha
    obtain ⟨r', -, -, e⟩ := extB_iff.mp (List.mem_filter.mp hr).2
    obtain ⟨s', -, -, e'⟩ := extB_iff.mp (List.mem_filter.mp hs).2
    refine hne ?_
    rw [← e, ← e']
    refine cut_agree fun v hv => ?_
    have := ha v ⟨hv.1, (hm v hv.2.2).2, hv.2.2⟩
    rwa [← e, ← e', cut_in hv, cut_in hv] at this
  have := distinct_rows (p := extB ds m S []) hL (fun τ hτ => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hτ
    obtain ⟨r, hr, hm', e⟩ := extB_iff.mp (List.mem_filter.mp hb).2
    obtain ⟨τ, h1, h2⟩ := h _ hm'
    obtain ⟨s, hs, h3⟩ := table_all m τ
    refine extB_iff.mpr ⟨s, hs, by rw [cnf_agree hd h3, h1], cut_agree fun v hv => ?_⟩
    rw [h3 v hv.1 hv.2.1, h2 v hv.2.2, ← e, cut_in ⟨hv.1, (hn v hv.2.2).2, hv.2.2⟩])
  rwa [List.length_map, ← List.countP_eq_length_filter] at this

/-! Definitions -/

/-- The clauses that say that `v` is true exactly if all of `xs` are -/
def defClauses (v : Int) (xs : List Int) : List (List Int) := xs.map (fun l => [-v, l]) ++ [v :: xs.map (- ·)]

theorem define_step {τ : Assignment} {cs : List (List Int)} {v : Nat} {xs : List Int} (hv : 0 < v) (hτ : cnf τ cs = true)
    (h1 : ∀ c ∈ cs, ∀ l ∈ c, l.natAbs ≠ v) (h2 : ∀ l ∈ xs, l ≠ 0 ∧ l.natAbs ≠ v) :
    cnf (upd τ v (xs.all (lit τ))) (cs ++ defClauses v xs) = true := by
  have keep {l : Int} (h : l.natAbs ≠ v) : lit (upd τ v (xs.all (lit τ))) l = lit τ l := lit_agree (by simp [upd, h])
  have pos : lit (upd τ v (xs.all (lit τ))) v = xs.all (lit τ) := by simp [lit, upd, show ¬ (v : Int) < 0 by omega]
  have neg : lit (upd τ v (xs.all (lit τ))) (-v) = !xs.all (lit τ) := by rw [lit_neg (by omega), pos]
  refine List.all_eq_true.mpr fun c hc => ?_
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨l, hl, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp hτ c hc)
    exact List.any_eq_true.mpr ⟨l, hl, by rw [keep (h1 c hc l hl), e]⟩
  cases ha : xs.all (lit τ)
  · rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨l, -, rfl⟩ := List.mem_map.mp hc
      exact List.any_eq_true.mpr ⟨_, List.mem_cons_self, by rw [← ha, neg, ha]; rfl⟩
    · cases List.mem_singleton.mp hc
      obtain ⟨l, hl, e⟩ := List.all_eq_false.mp ha
      refine List.any_eq_true.mpr ⟨-l, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l, hl, rfl⟩), ?_⟩
      rw [← ha, keep (by rw [Int.natAbs_neg]; exact (h2 l hl).2), lit_neg (h2 l hl).1]
      simpa using e
  · rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc
      refine List.any_eq_true.mpr ⟨l, by simp, ?_⟩
      rw [← ha, keep (h2 l hl).2, List.all_eq_true.mp ha l hl, ha]
    · cases List.mem_singleton.mp hc
      exact List.any_eq_true.mpr ⟨_, List.mem_cons_self, by rw [← ha, pos, ha]⟩

/-! Two copies -/

/-- The literal in the copy: `T` are the variables that both copies share. -/
def copy (n T : Nat) (l : Int) : Int := if T.testBit l.natAbs then l else if l < 0 then l - (n + 1) else l + (n + 1)
def twice (n T : Nat) (cs : List (List Int)) : List (List Int) := cs ++ cs.map (·.map (copy n T))

/-- `σ` for the variables, and `τ` for the copy -/
def pair (n : Nat) (σ τ : Assignment) : Assignment := fun v => if v ≤ n then σ v else τ (v - (n + 1))

theorem copy_scope {n T : Nat} {l : Int} (h : l ≠ 0 ∧ l.natAbs ≤ n) : copy n T l ≠ 0 ∧ (copy n T l).natAbs ≤ 2 * n + 1 := by
  unfold copy; split
  · omega
  · split <;> omega

theorem lit_copy {n T : Nat} {σ τ : Assignment} {l : Int} (h : l ≠ 0 ∧ l.natAbs ≤ n) (ha : ∀ v, T.testBit v = true → v ≤ n → 1 ≤ v → σ v = τ v) :
    lit (pair n σ τ) (copy n T l) = lit τ l := by
  unfold copy
  split
  · rename_i e
    refine lit_agree ?_
    simp only [pair, h.2, ite_true]
    exact ha _ e h.2 (by omega)
  · by_cases h1 : l < 0
    · have : (l - (n + 1)).natAbs = l.natAbs + (n + 1) := by omega
      simp [lit, h1, show l - (n + 1) < 0 by omega, this, pair, show ¬ l.natAbs + (n + 1) ≤ n by omega]
    · have : (l + (n + 1)).natAbs = l.natAbs + (n + 1) := by omega
      simp [lit, h1, show ¬ l + (n + 1) < 0 by omega, this, pair, show ¬ l.natAbs + (n + 1) ≤ n by omega]

theorem twice_holds {n T : Nat} {σ τ : Assignment} {cs : List (List Int)} (hc : InScope n cs) (hσ : cnf σ cs = true) (hτ : cnf τ cs = true)
    (ha : Agree n T σ τ) : cnf (pair n σ τ) (twice n T cs) = true := by
  refine List.all_eq_true.mpr fun c h => ?_
  rcases List.mem_append.mp h with h | h
  · rw [clause_agree (hc c h) (τ := σ) fun v _ hv => by simp [pair, hv]]
    exact List.all_eq_true.mp hσ c h
  · obtain ⟨c, hm, rfl⟩ := List.mem_map.mp h
    obtain ⟨l, hl, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp hτ c hm)
    exact List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, by rw [lit_copy (hc c hm l hl) fun v h1 h2 h3 => ha v ⟨h3, h2, h1⟩, e]⟩

theorem same_value {n v : Nat} {σ τ : Assignment} {c d : List Int} (hv : 1 ≤ v ∧ v ≤ n) (hc : ∀ l ∈ c, l = -(v : Int) ∨ l = n + 1 + v)
    (hd : ∀ l ∈ d, l = v ∨ l = -((n : Int) + 1 + v)) (h1 : clause (pair n σ τ) c = true) (h2 : clause (pair n σ τ) d = true) : σ v = τ v := by
  have p1 : pair n σ τ v = σ v := by simp [pair, hv.2]
  have p2 : pair n σ τ (n + 1 + v) = τ v := by simp [pair, show ¬ n + 1 + v ≤ n by omega]
  have v1 : lit (pair n σ τ) v = σ v := by simp [lit, show ¬ (v : Int) < 0 by omega, p1]
  have v2 : lit (pair n σ τ) (n + 1 + v) = τ v := by
    rw [lit, show ((n : Int) + 1 + v).natAbs = n + 1 + v by omega, p2, ite_eq_right (by omega)]
  obtain ⟨l, hl, e⟩ := List.any_eq_true.mp h1
  obtain ⟨m, hm, e'⟩ := List.any_eq_true.mp h2
  have e : σ v = false ∨ τ v = true := by
    rcases hc l hl with rfl | rfl
    · rw [lit_neg (by omega), v1] at e; exact .inl (by simpa using e)
    · rw [v2] at e; exact .inr e
  have e' : σ v = true ∨ τ v = false := by
    rcases hd m hm with rfl | rfl
    · rw [v1] at e'; exact .inl e'
    · rw [lit_neg (by omega), v2] at e'; exact .inr (by simpa using e')
  revert e e'
  cases σ v <;> cases τ v <;> simp

/-- It does not matter if variables are shown that others determine. -/
theorem projected_det {n S O : Nat} {cs : List (List Int)} (hc : InScope n cs) (hS : Within n S) (hO : Within n O) (hSO : S &&& O = S)
    (hd : Determines cs n S O) : projected n cs S = projected n cs O := by
  have sub {v} (h : In n S v) : In n O v := by
    have := congrArg (·.testBit v) hSO
    simp only [Nat.testBit_and, h.2.2, Bool.true_and] at this
    exact ⟨h.1, h.2.1, this⟩
  have rows (T : Nat) : ∀ b ∈ (table n).filter (extB cs n T []), ∃ r ∈ table n, cnf (ofRow r) cs = true ∧ cut n T (ofRow r) = b :=
    fun b hb => extB_iff.mp (List.mem_filter.mp hb).2
  have hL {T W : Nat} (h : ∀ σ τ, cnf σ cs = true → cnf τ cs = true → Agree n W σ τ → Agree n T σ τ) : projected n cs T ≤ projected n cs W := by
    classical
    let g (b : List Bool) : Assignment := if h : ∃ r ∈ table n, cnf (ofRow r) cs = true ∧ cut n T (ofRow r) = b then ofRow h.choose else fun _ => false
    have hg {b} (hb : b ∈ (table n).filter (extB cs n T [])) : cnf (g b) cs = true ∧ cut n T (g b) = b := by
      have := rows T b hb
      simp only [g, dif_pos this]
      exact this.choose_spec.2
    have := distinct_rows (n := n) (W := W) (p := extB cs n W []) (L := ((table n).filter (extB cs n T [])).map g)
      (by
        rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem ?_ ((table_nodup n).filter _)
        intro r s hr hs hne ha
        have := cut_agree (h _ _ (hg hr).1 (hg hs).1 ha)
        rw [(hg hr).2, (hg hs).2] at this
        exact hne this)
      (fun τ hτ => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hτ
        obtain ⟨s, hs, h3⟩ := table_all n (g b)
        exact extB_iff.mpr ⟨s, hs, by rw [cnf_agree hc h3, (hg hb).1], cut_agree fun v hv => h3 v hv.1 hv.2.1⟩)
    rwa [List.length_map, ← List.countP_eq_length_filter] at this
  exact Nat.le_antisymm (hL fun σ τ _ _ ha v hv => ha v (sub hv)) (hL hd)

end Cert.Arjun
