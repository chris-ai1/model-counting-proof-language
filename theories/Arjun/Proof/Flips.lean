import Arjun.Proof.Math
/-
Variables that can be flipped together, as mathematics.
-/
namespace Cert.Arjun
open Cert Cert.Count Cert.Cnf Cert.Components

/-- All variables of group `w` get the other value. -/
def flip (g : Nat → Int) (w : Int) (σ : Assignment) : Assignment := fun v => if g v = w then !σ v else σ v

def flipLit (g : Nat → Int) (w l : Int) : Int := if g l.natAbs = w then -l else l

theorem lit_flip {g : Nat → Int} {w l : Int} {σ : Assignment} (h : l ≠ 0) : lit (flip g w σ) (flipLit g w l) = lit σ l := by
  unfold flipLit
  split
  · rename_i e
    rw [lit_neg h]
    simp only [lit, flip, e, ite_true]
    split <;> cases σ l.natAbs <;> rfl
  · rename_i e
    exact lit_agree (by simp [flip, e])

/-- A clause `c` after a flip, if a clause has only literals of the flipped `c`. -/
theorem clause_flip {g : Nat → Int} {w : Int} {σ : Assignment} {c d : List Int} (h0 : ∀ l ∈ d, l ≠ 0) (h : ∀ l ∈ d, flipLit g w l ∈ c)
    (hd : clause σ d = true) : clause (flip g w σ) c = true := by
  obtain ⟨l, hl, e⟩ := List.any_eq_true.mp hd
  exact List.any_eq_true.mpr ⟨_, h l hl, by rw [lit_flip (h0 l hl), e]⟩

theorem clause_apart {g : Nat → Int} {w : Int} {σ : Assignment} {c : List Int} (h : ∀ l ∈ c, g l.natAbs ≠ w) (hc : clause σ c = true) :
    clause (flip g w σ) c = true := by
  obtain ⟨l, hl, e⟩ := List.any_eq_true.mp hc
  exact List.any_eq_true.mpr ⟨l, hl, by rw [← e]; exact lit_agree (by simp [flip, h l hl])⟩

/-- One more shown variable, which can be flipped with others that are not shown. -/
theorem projected_flip {n T v : Nat} {g : Nat → Int} {w : Int} {cs : List (List Int)} (hc : InScope n cs) (h1 : 1 ≤ v) (hn : v ≤ n)
    (hv : g v = w) (hT : ∀ u, T.testBit u = true → g u ≠ w) (hf : ∀ σ, cnf σ cs = true → cnf (flip g w σ) cs = true) :
    projected n cs (T ||| 2 ^ v) = 2 * projected n cs T := by
  classical
  have hb : In n (T ||| 2 ^ v) v := in_or.mpr (.inr ((in_bit h1 hn).mpr rfl))
  have sub {u} (h : In n T u) : In n (T ||| 2 ^ v) u := in_or.mpr (.inl h)
  have ho : Scope n [] := fun _ h => by cases h
  apply Nat.le_antisymm
  · exact (upper_iff hc ho).mpr (((upper_iff hc ho).mp (Nat.le_refl _)).free h1 hn)
  let m (b : List Bool) : Assignment := if h : ∃ r ∈ table n, cnf (ofRow r) cs = true ∧ cut n T (ofRow r) = b then ofRow h.choose else fun _ => false
  have hm {b} (hb : b ∈ (table n).filter (extB cs n T [])) : cnf (m b) cs = true ∧ cut n T (m b) = b := by
    have := extB_iff.mp (List.mem_filter.mp hb).2
    simp only [m, dite_eq_left this]
    exact this.choose_spec.2
  have keep (σ : Assignment) {u} (h : In n T u) : flip g w σ u = σ u := by simp [flip, hT u h.2.2]
  have other (σ : Assignment) : flip g w σ v = !σ v := by simp [flip, hv]
  have hd := (table_nodup n).filter (extB cs n T [])
  have differ {r s} (hr : r ∈ (table n).filter (extB cs n T [])) (hs : s ∈ (table n).filter (extB cs n T []))
      (ha : Agree n T (m r) (m s)) : r = s := by
    have := cut_agree ha
    rwa [(hm hr).2, (hm hs).2] at this
  have := distinct_rows (n := n) (W := T ||| 2 ^ v) (p := extB cs n (T ||| 2 ^ v) [])
    (L := ((table n).filter (extB cs n T [])).map m ++ ((table n).filter (extB cs n T [])).map fun b => flip g w (m b))
    (by
      rw [List.pairwise_append, List.pairwise_map, List.pairwise_map]
      refine ⟨?_, ?_, ?_⟩
      · refine List.Pairwise.imp_of_mem ?_ hd
        exact fun hr hs hne ha => hne (differ hr hs fun u hu => ha u (sub hu))
      · refine List.Pairwise.imp_of_mem ?_ hd
        intro r s hr hs hne ha
        exact hne (differ hr hs fun u hu => (keep (m r) hu).symm.trans ((ha u (sub hu)).trans (keep (m s) hu)))
      · intro σ hσ τ hτ ha
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hσ
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hτ
        cases differ hr hs fun u hu => (ha u (sub hu)).trans (keep (m s) hu)
        have := ha v hb
        rw [other] at this
        revert this
        cases m r v <;> simp)
    (by
      have all {σ} (h : cnf σ cs = true) : extB cs n (T ||| 2 ^ v) [] (cut n (T ||| 2 ^ v) σ) = true := by
        obtain ⟨s, hs, h3⟩ := table_all n σ
        exact extB_iff.mpr ⟨s, hs, by rw [cnf_agree hc h3, h], cut_agree fun v hv => h3 v hv.1 hv.2.1⟩
      intro τ hτ
      rcases List.mem_append.mp hτ with h | h
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
        exact all (hm hb).1
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
        exact all (hf _ (hm hb).1))
  rw [List.length_append, List.length_map, List.length_map, ← List.countP_eq_length_filter] at this
  rw [Nat.two_mul]; exact this

theorem setN_ext {xs ys : List Int} (h : ∀ v : Nat, (∃ w ∈ xs, w.natAbs = v) ↔ ∃ w ∈ ys, w.natAbs = v) : setN xs = setN ys := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Bool.eq_iff_iff, setN_bit, setN_bit]
  exact h i

theorem projected_flips {n : Nat} {g : Nat → Int} {cs : List (List Int)} (hc : InScope n cs)
    (hf : ∀ w, w ≠ 0 → ∀ σ, cnf σ cs = true → cnf (flip g w σ) cs = true) :
    ∀ (L T : List Int), Components.Vars n L → (∀ v ∈ T, g v.natAbs = 0) →
      L.Pairwise (fun v u => g v.natAbs ≠ 0 → g v.natAbs ≠ g u.natAbs) →
      projected n cs (setN (L ++ T)) =
        2 ^ (L.length - (L.filter fun v => g v.natAbs = 0).length) * projected n cs (setN (L.filter (fun v => g v.natAbs = 0) ++ T))
  | [], T, _, _, _ => by simp
  | v :: L, T, hv, hT, hp => by
    obtain ⟨hp1, hp⟩ := List.pairwise_cons.mp hp
    have hv' := hv v List.mem_cons_self
    have hL : Components.Vars n L := fun u h => hv u (List.mem_cons_of_mem _ h)
    have hle : (L.filter fun v => g v.natAbs = 0).length ≤ L.length := List.length_filter_le _ _
    by_cases h : g v.natAbs = 0
    · have ih := projected_flips hc hf L (v :: T) hL (fun u hu => by
        rcases List.mem_cons.mp hu with rfl | hu
        · exact h
        · exact hT u hu) hp
      rw [List.filter_cons_of_pos (by simpa using h), List.length_cons, List.length_cons, Nat.add_sub_add_right,
        setN_ext (xs := v :: L ++ T) (ys := L ++ v :: T) (by simp [or_and_right, exists_or, or_left_comm]), ih]
      congr 2
      exact setN_ext (by simp [or_and_right, exists_or, or_left_comm])
    · have ih := projected_flips hc hf L T hL hT hp
      rw [List.filter_cons_of_neg (by simpa using h), List.length_cons, Nat.succ_sub hle, Nat.pow_succ', Nat.mul_assoc, ← ih,
        ← projected_flip (v := v.natAbs) (w := g v.natAbs) hc (by omega) (by omega) rfl ?_ (hf _ h)]
      · congr 1
        refine Nat.eq_of_testBit_eq fun i => ?_
        rw [Bool.eq_iff_iff, Nat.testBit_or, Bool.or_eq_true, setN_bit, setN_bit, Nat.testBit_two_pow, decide_eq_true_eq]
        simp only [List.cons_append, List.mem_cons, or_and_right, exists_or, exists_eq_left]
        exact or_comm
      · intro u hu e
        obtain ⟨x, hx, rfl⟩ := setN_bit.mp hu
        rcases List.mem_append.mp hx with hx | hx
        · exact hp1 x hx h e.symm
        · exact h (by rw [← e, hT x hx])

end Cert.Arjun
