import ProofKit.CountMath
/-
CNFs as mathematics: when is a literal, a clause, a CNF true?
-/
namespace Cert.Cnf
open Cert

/-! Literals are `v` and `-v` for the variables 1, 2, .. -/

def lit (σ : Assignment) (l : Int) : Bool := if l < 0 then !σ l.natAbs else σ l.natAbs
def clause (σ : Assignment) (c : List Int) : Bool := c.any (lit σ)
def cnf (σ : Assignment) (cs : List (List Int)) : Bool := cs.all (clause σ)

/-- The clause has only the variables 1 .. n. -/
def Scope (n : Nat) (c : List Int) : Prop := ∀ l ∈ c, l ≠ 0 ∧ l.natAbs ≤ n

theorem lit_neg {σ : Assignment} {l : Int} (h : l ≠ 0) : lit σ (-l) = !lit σ l := by
  unfold lit
  rw [Int.natAbs_neg]
  by_cases h1 : l < 0
  · rw [ite_eq_right (by omega), ite_eq_left h1]; simp
  · rw [ite_eq_left (by omega), ite_eq_right h1]

theorem lit_agree {σ τ : Assignment} {l : Int} (h : σ l.natAbs = τ l.natAbs) : lit σ l = lit τ l := by
  unfold lit; rw [h]

theorem clause_agree {n : Nat} {σ τ : Assignment} {c : List Int} (hc : Scope n c)
    (h : ∀ v, 1 ≤ v → v ≤ n → σ v = τ v) : clause σ c = clause τ c := by
  unfold clause
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  have key (l) (hl : l ∈ c) : lit σ l = lit τ l := by
    have := hc l hl
    exact lit_agree (h _ (by omega) this.2)
  exact ⟨fun ⟨l, hl, e⟩ => ⟨l, hl, key l hl ▸ e⟩, fun ⟨l, hl, e⟩ => ⟨l, hl, key l hl ▸ e⟩⟩

theorem cnf_agree {n : Nat} {σ τ : Assignment} {cs : List (List Int)} (hc : ∀ c ∈ cs, Scope n c)
    (h : ∀ v, 1 ≤ v → v ≤ n → σ v = τ v) : cnf σ cs = cnf τ cs := by
  unfold cnf
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun H c hm => clause_agree (hc c hm) h ▸ H c hm, fun H c hm => clause_agree (hc c hm) h ▸ H c hm⟩

theorem not_clause {σ : Assignment} {c : List Int} (h : clause σ c = false) {l : Int} (hl : l ∈ c) : lit σ l = false := by
  cases e : lit σ l
  · rfl
  · rw [clause, List.any_eq_true.mpr ⟨l, hl, e⟩] at h; cases h

/-! Making a literal true -/

def fix (σ : Assignment) (l : Int) : Assignment := upd σ l.natAbs (decide (0 < l))

theorem fix_same (σ : Assignment) {l : Int} (h : l ≠ 0) : lit (fix σ l) l = true := by
  unfold lit fix upd
  by_cases h1 : l < 0
  · simp [h1]; omega
  · simp [h1]; omega

theorem fix_other {σ : Assignment} {l : Int} {v : Nat} (h : v ≠ l.natAbs) : fix σ l v = σ v := by simp [fix, upd, h]

theorem fix_true {σ : Assignment} {l : Int} (h : l ≠ 0) (hl : lit σ l = true) : σ l.natAbs = decide (0 < l) := by
  unfold lit at hl
  by_cases h1 : l < 0
  · simp [h1] at hl; simp [hl]; omega
  · simp [h1] at hl; simp [hl]; omega

end Cert.Cnf
