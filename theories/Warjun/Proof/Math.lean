import Weights.Proof.Admitted
import Arjun.Proof.Math
/-
The mathematics of `warjun.lib`. Nothing here is about the language or the library.
-/
namespace Cert.Warjun
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Weights

set_option linter.unusedSimpArgs false

/-! A component that was counted without weights -/

/-- If the number is 0, nothing is allowed, and the set of ways is empty. Otherwise, with no shown variable, the set has the one
way to set nothing. -/
theorem ways_any {cs : List (List Int)} {n S' O V K k : Nat} {outer : List Int} (h : ComponentOk cs n S' O V outer K k) (S : Nat)
    (hk : k = 0 ∨ V &&& S = 0) (w : Nat → Bool → Num) :
    ∃ W, Ways cs n S V (fun σ => cnf σ cs = true ∧ clause σ outer = false) K [] W ∧
      total n (V &&& S) w W = if k = 0 then 0 else 1 := by
  by_cases hk0 : k = 0
  · subst hk0
    obtain ⟨L, hL, hcov⟩ := h.upper
    cases List.eq_nil_of_length_eq_zero hL
    refine ⟨fun _ => false, ⟨fun _ _ _ => rfl, fun σ hσ => ?_, fun σ hσ => by cases hσ⟩, ?_⟩
    · obtain ⟨τ, hτ, -⟩ := hcov σ hσ
      cases hτ
    · rw [ite_eq_left rfl]; exact total_false _ _ _
  · have hVS := hk.resolve_left hk0
    obtain ⟨L, hL, -, hall⟩ := h.lower
    match L, hL, hall with
    | [], hL, _ => exact absurd hL.symm hk0
    | τ :: _, _, hall =>
      refine ⟨fun _ => true, ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun σ _ => ⟨τ, fun v hv => ?_, (hall τ List.mem_cons_self).1, by simp⟩⟩, ?_⟩
      · rw [hVS] at hv
        have := hv.2.2
        simp at this
      · rw [ite_eq_right hk0, hVS]
        have := total_none n S w
        rwa [Nat.zero_and] at this

/-! The ways that are part of a model -/

/-- Is the way that `σ` sets the variables in `S` part of a model? This is the set of ways of the weighted count. -/
def ext (cs : List (List Int)) (n S : Nat) (σ : Assignment) : Bool := extB cs n S [] (cut n S σ)

theorem ext_model {cs : List (List Int)} {n S : Nat} (hc : InScope n cs) {σ : Assignment} :
    ext cs n S σ = true ↔ ∃ τ, cnf τ cs = true ∧ Agree n S σ τ := by
  unfold ext
  rw [ext_iff]
  constructor
  · rintro ⟨r, -, ⟨hr, -⟩, e⟩
    refine ⟨ofRow r, hr, fun v hv => ?_⟩
    have := congrArg (fun s => ofRow s v) e
    simp only [cut_in hv] at this
    exact this.symm
  · rintro ⟨τ, hτ, ha⟩
    obtain ⟨r, hr, e⟩ := table_all n τ
    refine ⟨r, hr, ⟨?_, rfl⟩, ?_⟩
    · rw [cnf_agree hc e]; exact hτ
    · exact cut_agree fun v hv => (e v hv.1 hv.2.1).trans (ha v hv).symm

theorem ext_set {cs : List (List Int)} {n S T : Nat} (hc : InScope n cs) (h : ∀ v, 1 ≤ v → v ≤ n → S.testBit v = T.testBit v)
    (σ : Assignment) : ext cs n S σ = ext cs n T σ := by
  apply Bool.eq_iff_iff.mpr
  rw [ext_model hc, ext_model hc]
  constructor
  · rintro ⟨τ, h1, h2⟩
    exact ⟨τ, h1, fun v hv => h2 v ⟨hv.1, hv.2.1, by rw [h v hv.1 hv.2.1]; exact hv.2.2⟩⟩
  · rintro ⟨τ, h1, h2⟩
    exact ⟨τ, h1, fun v hv => h2 v ⟨hv.1, hv.2.1, by rw [← h v hv.1 hv.2.1]; exact hv.2.2⟩⟩

theorem ext_dep {cs : List (List Int)} {n S : Nat} (hc : InScope n cs) (σ τ : Assignment) (h : Agree n S σ τ) :
    ext cs n S σ = ext cs n S τ := by
  apply Bool.eq_iff_iff.mpr
  rw [ext_model hc, ext_model hc]
  constructor
  · rintro ⟨ρ, h1, h2⟩
    exact ⟨ρ, h1, fun v hv => (h v hv).symm.trans (h2 v hv)⟩
  · rintro ⟨ρ, h1, h2⟩
    exact ⟨ρ, h1, fun v hv => (h v hv).trans (h2 v hv)⟩

/-- The same set of shown variables, written as another number. -/
theorem total_ext_set {cs : List (List Int)} {n S T : Nat} (hc : InScope n cs) (h : ∀ v, 1 ≤ v → v ≤ n → S.testBit v = T.testBit v)
    (w : Nat → Bool → Num) : total n S w (ext cs n S) = total n T w (ext cs n T) := by
  rw [total_set w _ h]
  exact total_congr w (ext_set hc h)

/-! Other weights, which are the same on all models up to a factor -/

/-- If the weight of each model changes by the factor `c`, so does the weighted count. -/
theorem total_models {cs : List (List Int)} {n S : Nat} (hc : InScope n cs) {w w' : Nat → Bool → Num} {c : Num}
    (h : ∀ τ, cnf τ cs = true → wt w' S n τ = wt w S n τ * c) :
    total n S w' (ext cs n S) = total n S w (ext cs n S) * c := by
  unfold total
  rw [mul_comm, ← sumOn_scale]
  refine sumOn_congr (fun σ => ?_) _
  cases e : ext cs n S σ
  · simp only [Bool.false_eq_true, ite_false]; exact (mul_zero c).symm
  · simp only [ite_true]
    obtain ⟨τ, hτ, ha⟩ := (ext_model hc).mp e
    have ag (u : Nat → Bool → Num) : wt u S n σ = wt u S n τ := wt_agree fun v h1 h2 h3 => ha v ⟨h1, h2, h3⟩
    rw [ag w', ag w, h τ hτ, mul_comm]

/-- `w`, but variable `x` has the weights 1 and 1. -/
def one (w : Nat → Bool → Num) (x : Nat) : Nat → Bool → Num := fun u b => if u = x then 1 else w u b

/-- The weight of a way is that of the other variables, times that of `x`. -/
theorem wt_one {w : Nat → Bool → Num} {P x : Nat} (hx : P.testBit x = true) (σ : Assignment) :
    ∀ k, (x ≤ k → 1 ≤ x → wt w P k σ = wt (one w x) P k σ * w x (σ x)) ∧ (k < x → wt w P k σ = wt (one w x) P k σ)
  | 0 => ⟨fun h h1 => by omega, fun _ => rfl⟩
  | k + 1 => by
    obtain ⟨a, b⟩ := wt_one (w := w) hx σ k
    by_cases e : k + 1 = x
    · subst e
      refine ⟨fun _ _ => ?_, fun h => by omega⟩
      show (if P.testBit (k + 1) = true then _ else _) = (if P.testBit (k + 1) = true then _ else _) * _
      rw [ite_eq_left hx, ite_eq_left hx, b (Nat.lt_succ_self k)]
      have : one w (k + 1) (k + 1) (σ (k + 1)) = 1 := by simp [one]
      rw [this, mul_one]
    · have same : one w x (k + 1) (σ (k + 1)) = w (k + 1) (σ (k + 1)) := by simp [one, e]
      constructor
      · intro h h1
        show (if P.testBit (k + 1) = true then _ else _) = (if P.testBit (k + 1) = true then _ else _) * _
        cases P.testBit (k + 1)
        · exact a (by omega) h1
        · simp only [ite_true]
          rw [a (by omega) h1, same]; ac_rfl
      · intro h
        show (if P.testBit (k + 1) = true then _ else _) = (if P.testBit (k + 1) = true then _ else _)
        rw [b (by omega), same]

theorem wt_congr {w w' : Nat → Bool → Num} {P : Nat} (σ : Assignment) : ∀ {k : Nat},
    (∀ u b, 1 ≤ u → u ≤ k → P.testBit u = true → w u b = w' u b) → wt w P k σ = wt w' P k σ
  | 0, _ => rfl
  | k + 1, h => by
    have ih := wt_congr (P := P) σ (k := k) fun u b h1 h2 => h u b h1 (by omega)
    show (if P.testBit (k + 1) = true then _ else _) = (if P.testBit (k + 1) = true then _ else _)
    rw [ih]
    cases e : P.testBit (k + 1)
    · rfl
    · simp only [ite_true]; rw [h (k + 1) _ (by omega) (Nat.le_refl _) e]

/-- A literal that is true in all models, of a shown variable: its weight is a factor. Here the old weight of the literal is 1,
and the weights of the other literal do not matter. -/
theorem total_unit {cs : List (List Int)} {n S : Nat} (hc : InScope n cs) {w w' : Nat → Bool → Num} {l : Int} (h0 : l ≠ 0)
    (hn : l.natAbs ≤ n) (hS : S.testBit l.natAbs = true) (hl : ∀ τ, cnf τ cs = true → lit τ l = true)
    (h1 : w l.natAbs (decide (0 < l)) = 1) (ho : ∀ u b, 1 ≤ u → u ≠ l.natAbs → w' u b = w u b) :
    total n S w' (ext cs n S) = total n S w (ext cs n S) * w' l.natAbs (decide (0 < l)) := by
  refine total_models hc fun τ hτ => ?_
  have hx : 1 ≤ l.natAbs := by omega
  have e := fix_true h0 (hl τ hτ)
  rw [(wt_one (w := w') hS τ n).1 hn hx, (wt_one (w := w) hS τ n).1 hn hx, e, h1, mul_one]
  congr 1
  refine wt_congr τ fun u b hu _ _ => ?_
  unfold one
  split
  · rfl
  · rename_i hne; exact ho u b hu hne

/-- Two shown variables that are equal in all models, or opposite: the weights of `x` can go to `y`. `pos`: they are equal. -/
theorem total_equal {cs : List (List Int)} {n S x y : Nat} (hc : InScope n cs) {w w' : Nat → Bool → Num} {pos : Bool}
    (hx1 : 1 ≤ x) (hxn : x ≤ n) (hy1 : 1 ≤ y) (hyn : y ≤ n) (hxy : x ≠ y) (hSx : S.testBit x = true) (hSy : S.testBit y = true)
    (heq : ∀ τ, cnf τ cs = true → τ x = (τ y == pos)) (hwx : ∀ b, w x b = 1) (hwy : ∀ b, w y b = w' y b * w' x (b == pos))
    (ho : ∀ u b, 1 ≤ u → u ≠ x → u ≠ y → w' u b = w u b) :
    total n S w' (ext cs n S) = total n S w (ext cs n S) := by
  have := total_models (c := 1) (w := w) (w' := w') (S := S) hc fun τ hτ => ?_
  · rw [this, mul_one]
  rw [mul_one, (wt_one (w := w') hSx τ n).1 hxn hx1, (wt_one (w := one w' x) hSy τ n).1 hyn hy1,
    (wt_one (w := w) hSy τ n).1 hyn hy1, hwy, heq τ hτ]
  have e1 : one w' x y (τ y) = w' y (τ y) := by simp [one, Ne.symm hxy]
  rw [e1, mul_assoc]
  congr 1
  refine wt_congr τ fun u b hu _ _ => ?_
  unfold one
  by_cases ey : u = y
  · simp [ey]
  · by_cases ex : u = x
    · subst ex; simp [ey, hwx]
    · simp [ey, ex, ho u b hu ex ey]

/-! A shown variable that is in no clause -/

/-- A variable that is in no clause can have any value in a model. -/
theorem cnf_unused {cs : List (List Int)} {x : Nat} (hx : ∀ c ∈ cs, ∀ l ∈ c, l.natAbs ≠ x) (τ : Assignment) (b : Bool) :
    cnf (upd τ x b) cs = cnf τ cs := by
  unfold cnf
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  have key (c) (hm : c ∈ cs) : clause (upd τ x b) c = clause τ c := by
    unfold clause
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    have k (l) (hl : l ∈ c) : lit (upd τ x b) l = lit τ l := lit_agree (by simp [upd, hx c hm l hl])
    exact ⟨fun ⟨l, hl, e⟩ => ⟨l, hl, k l hl ▸ e⟩, fun ⟨l, hl, e⟩ => ⟨l, hl, k l hl ▸ e⟩⟩
  exact ⟨fun H c hm => key c hm ▸ H c hm, fun H c hm => key c hm ▸ H c hm⟩

/-- So, if it is shown, the weighted count has the sum of its two weights as a factor. -/
theorem total_unused {cs : List (List Int)} {n S x : Nat} (hc : InScope n cs) (h1 : 1 ≤ x) (hn : x ≤ n) (hS : S.testBit x = false)
    (hx : ∀ c ∈ cs, ∀ l ∈ c, l.natAbs ≠ x) (w : Nat → Bool → Num) :
    total n (S ||| 2 ^ x) w (ext cs n (S ||| 2 ^ x)) = total n S w (ext cs n S) * (w x true + w x false) := by
  have same (σ : Assignment) : ext cs n (S ||| 2 ^ x) σ = ext cs n S σ := by
    apply Bool.eq_iff_iff.mpr
    rw [ext_model hc, ext_model hc]
    constructor
    · rintro ⟨τ, h1, h2⟩
      exact ⟨τ, h1, fun v hv => h2 v (in_or.mpr (.inl hv))⟩
    · rintro ⟨τ, hτ, h2⟩
      refine ⟨upd τ x (σ x), by rw [cnf_unused hx]; exact hτ, fun v hv => ?_⟩
      by_cases e : v = x
      · subst e; simp [upd]
      · rcases in_or.mp hv with h | h
        · simp [upd, e, h2 v h]
        · exact absurd ((in_bit h1 hn).mp h) e
  rw [total_congr w same]
  exact total_free w h1 hn hS (ext_dep hc)

/-! Other shown variables -/

/-- One more shown variable, which the others determine and which has the weights 1 and 1: the weighted count is the same. -/
theorem total_hide {cs : List (List Int)} {n S x : Nat} (hc : InScope n cs) (h1 : 1 ≤ x) (hn : x ≤ n) (hS : S.testBit x = false)
    {w : Nat → Bool → Num} (hw : ∀ b, w x b = 1)
    (hd : ∀ σ τ, cnf σ cs = true → cnf τ cs = true → Agree n S σ τ → σ x = τ x) :
    total n (S ||| 2 ^ x) w (ext cs n (S ||| 2 ^ x)) = total n S w (ext cs n S) := by
  unfold total
  rw [sumOn_insert h1 hS hn]
  refine sumOn_congr (fun τ => ?_) _
  have self (b : Bool) : upd τ x b x = b := by simp [upd]
  simp only [wt_insert (w := w) h1 hS hn, wt_upd hS, self, hw, mul_one]
  -- a way with `x` is part of a model exactly if the way without it is, and the model has this value for `x`
  have up (b : Bool) : ext cs n (S ||| 2 ^ x) (upd τ x b) = true ↔ ∃ ρ, cnf ρ cs = true ∧ Agree n S τ ρ ∧ ρ x = b := by
    rw [ext_model hc]
    constructor
    · rintro ⟨ρ, hρ, ha⟩
      refine ⟨ρ, hρ, fun v hv => ?_, ?_⟩
      · have := ha v (in_or.mpr (.inl hv))
        have ne : v ≠ x := fun e => by subst e; rw [hv.2.2] at hS; cases hS
        simpa [upd, ne] using this
      · have := ha x (in_or.mpr (.inr ((in_bit h1 hn).mpr rfl)))
        simpa [upd] using this.symm
    · rintro ⟨ρ, hρ, ha, e⟩
      refine ⟨ρ, hρ, fun v hv => ?_⟩
      by_cases ne : v = x
      · subst ne; simp [upd, e]
      · rcases in_or.mp hv with h | h
        · simp [upd, ne, ha v h]
        · exact absurd ((in_bit h1 hn).mp h) ne
  cases e0 : ext cs n (S ||| 2 ^ x) (upd τ x false) <;> cases e1 : ext cs n (S ||| 2 ^ x) (upd τ x true) <;>
    cases e : ext cs n S τ <;> simp only [Bool.false_eq_true, ite_false, ite_true, add_zero, zero_add]
  · obtain ⟨ρ, hρ, ha⟩ := (ext_model hc).mp e
    cases hb : ρ x
    · rw [(up false).mpr ⟨ρ, hρ, ha, hb⟩] at e0; cases e0
    · rw [(up true).mpr ⟨ρ, hρ, ha, hb⟩] at e1; cases e1
  · obtain ⟨ρ, hρ, ha, -⟩ := (up true).mp e1
    rw [(ext_model hc).mpr ⟨ρ, hρ, ha⟩] at e; cases e
  · obtain ⟨ρ, hρ, ha, -⟩ := (up false).mp e0
    rw [(ext_model hc).mpr ⟨ρ, hρ, ha⟩] at e; cases e
  · obtain ⟨ρ, hρ, ha, -⟩ := (up false).mp e0
    rw [(ext_model hc).mpr ⟨ρ, hρ, ha⟩] at e; cases e
  · obtain ⟨ρ, hρ, ha, hb⟩ := (up false).mp e0
    obtain ⟨ρ', hρ', ha', hb'⟩ := (up true).mp e1
    have := hd ρ ρ' hρ hρ' fun v hv => (ha v hv).symm.trans (ha' v hv)
    rw [hb, hb'] at this; cases this

/-- `A`, and the variables of `B` up to `j`. -/
def upto (A B j : Nat) : Nat := A ||| (B &&& (2 ^ (j + 1) - 1))

theorem upto_bit (A B j i : Nat) : (upto A B j).testBit i = (A.testBit i || (B.testBit i && decide (i ≤ j))) := by
  unfold upto
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  congr 2

/-- Shown variables that the others determine and that have the weights 1 and 1 can be hidden: the weighted count is the same. -/
theorem total_det {cs : List (List Int)} {n A B : Nat} (hc : InScope n cs) (hAB : A &&& B = A) (hd : Determines cs n A B)
    {w : Nat → Bool → Num} (hw : ∀ v, 1 ≤ v → v ≤ n → B.testBit v = true → A.testBit v = false → ∀ b, w v b = 1) :
    total n B w (ext cs n B) = total n A w (ext cs n A) := by
  have sub {v} (h : A.testBit v = true) : B.testBit v = true := by
    have := congrArg (·.testBit v) hAB
    simp only [Nat.testBit_and, h, Bool.true_and] at this
    exact this
  have step : ∀ j, j ≤ n → total n (upto A B j) w (ext cs n (upto A B j)) = total n A w (ext cs n A) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine total_ext_set hc (fun v h1 _ => ?_) w
      rw [upto_bit]
      have : decide (v ≤ 0) = false := decide_eq_false (by omega)
      rw [this]; simp
    | succ j ih =>
      intro hj
      rw [← ih (by omega)]
      by_cases hb : B.testBit (j + 1) = true ∧ A.testBit (j + 1) = false
      · have hT : (upto A B j).testBit (j + 1) = false := by
          rw [upto_bit, hb.2]
          have : decide (j + 1 ≤ j) = false := decide_eq_false (by omega)
          simp [this]
        rw [← total_hide hc (by omega) hj hT (hw (j + 1) (by omega) hj hb.1 hb.2) fun σ τ hσ hτ ha => ?_]
        · refine total_ext_set hc (fun v h1 _ => ?_) w
          rw [upto_bit, Nat.testBit_or, upto_bit, Nat.testBit_two_pow]
          by_cases e : v = j + 1
          · subst e; simp [hb.1]
          · have e' : ¬ j + 1 = v := fun h => e h.symm
            have : decide (v ≤ j + 1) = decide (v ≤ j) := decide_eq_decide.mpr (by omega)
            simp [e', this]
        · have hA : Agree n A σ τ := fun v hv => ha v ⟨hv.1, hv.2.1, by rw [upto_bit, hv.2.2]; rfl⟩
          exact hd σ τ hσ hτ hA (j + 1) ⟨by omega, hj, hb.1⟩
      · refine total_ext_set hc (fun v h1 _ => ?_) w
        rw [upto_bit, upto_bit]
        by_cases e : v = j + 1
        · subst e
          have d1 : decide (j + 1 ≤ j + 1) = true := decide_eq_true (Nat.le_refl _)
          have d2 : decide (j + 1 ≤ j) = false := decide_eq_false (by omega)
          rw [d1, d2]
          cases hA : A.testBit (j + 1)
          · cases hB : B.testBit (j + 1)
            · rfl
            · exact absurd ⟨hB, hA⟩ hb
          · simp
        · have : decide (v ≤ j + 1) = decide (v ≤ j) := decide_eq_decide.mpr (by omega)
          rw [this]
  rw [← step n (Nat.le_refl n)]
  refine total_ext_set hc (fun v h1 h2 => ?_) w
  rw [upto_bit]
  have : decide (v ≤ n) = true := decide_eq_true h2
  rw [this, Bool.and_true]
  cases hA : A.testBit v
  · simp
  · simp [sub hA]

/-! Literals with the weight 0 -/

/-- For each literal, the clause that says that it is false. -/
def against (ls : List Int) : List (List Int) := ls.map fun l => [-l]

/-- Unit clauses against literals of shown variables whose weight is 0: the weighted count is the same. The ways that are gone
are those in which one of these literals is true, and such a way has the weight 0. -/
theorem total_zero {cs : List (List Int)} {n S : Nat} {ls : List Int} (hu : InScope n (cs ++ against ls)) {w : Nat → Bool → Num}
    (hz : ∀ l ∈ ls, S.testBit l.natAbs = true ∧ w l.natAbs (decide (0 < l)) = 0) :
    total n S w (ext (cs ++ against ls) n S) = total n S w (ext cs n S) := by
  have hc : InScope n cs := fun c h => hu c (List.mem_append_left _ h)
  unfold total
  refine sumOn_congr (fun σ => ?_) _
  cases e' : ext (cs ++ against ls) n S σ <;> cases e : ext cs n S σ
  · rfl
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    obtain ⟨τ, hτ, ha⟩ := (ext_model hc).mp e
    -- τ is no model of the unit clauses, so one of the literals is true in it
    have hno : cnf τ (against ls) = false := by
      cases h : cnf τ (against ls)
      · rfl
      · have : ext (cs ++ against ls) n S σ = true :=
          (ext_model hu).mpr ⟨τ, by unfold cnf at hτ h ⊢; rw [List.all_append, hτ, h]; rfl, ha⟩
        rw [e'] at this; cases this
    have : ∃ l ∈ ls, lit τ (-l) = false := by
      unfold cnf against at hno
      have := List.all_eq_false.mp hno
      obtain ⟨c, hc', hcl⟩ := this
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc'
      refine ⟨l, hl, ?_⟩
      simpa [clause] using hcl
    obtain ⟨l, hl, hf⟩ := this
    have hs : Scope n [-l] := hu _ (List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩))
    have h0 : l ≠ 0 := by have := (hs (-l) (by simp)).1; omega
    have hn : l.natAbs ≤ n := by have := (hs (-l) (by simp)).2; simpa using this
    have ht : lit τ l = true := by
      unfold lit at hf ⊢
      by_cases hneg : l < 0
      · have : ¬ (-l < 0) := by omega
        simp only [this, hneg, ite_true, ite_false, Int.natAbs_neg] at hf ⊢
        simp [hf]
      · have : -l < 0 := by omega
        simp only [this, hneg, ite_true, ite_false, Int.natAbs_neg] at hf ⊢
        simpa using hf
    have hx : 1 ≤ l.natAbs := by omega
    have hS := (hz l hl).1
    have hσ : σ l.natAbs = decide (0 < l) := (ha _ ⟨hx, hn, hS⟩).trans (fix_true h0 ht)
    rw [(wt_one (w := w) hS σ n).1 hn hx, hσ, (hz l hl).2, mul_zero]
  · obtain ⟨τ, hτ, ha⟩ := (ext_model hu).mp e'
    have : ext cs n S σ = true :=
      (ext_model hc).mpr ⟨τ, by unfold cnf at hτ ⊢; rw [List.all_append] at hτ; exact (Bool.and_eq_true _ _ ▸ hτ).1, ha⟩
    rw [e] at this; cases this
  · rfl

/-- Two clauses that say that two variables are equal. -/
theorem equal_of_clauses {τ : Assignment} {a b : Int} (ha : 0 < a) (hb : 0 < b) (h1 : clause τ [-a, b] = true)
    (h2 : clause τ [a, -b] = true) : τ a.natAbs = (τ b.natAbs == true) := by
  have n1 : -a < 0 := by omega
  have n2 : ¬ a < 0 := by omega
  have n3 : -b < 0 := by omega
  have n4 : ¬ b < 0 := by omega
  simp only [clause, lit, List.any_cons, List.any_nil, Bool.or_false, n1, n2, n3, n4, ite_true, ite_false, Int.natAbs_neg] at h1 h2
  revert h1 h2
  cases τ a.natAbs <;> cases τ b.natAbs <;> simp

/-- Two clauses that say that two variables are opposite. -/
theorem opposite_of_clauses {τ : Assignment} {a b : Int} (ha : 0 < a) (hb : 0 < b) (h1 : clause τ [-a, -b] = true)
    (h2 : clause τ [a, b] = true) : τ a.natAbs = (τ b.natAbs == false) := by
  have n1 : -a < 0 := by omega
  have n2 : ¬ a < 0 := by omega
  have n3 : -b < 0 := by omega
  have n4 : ¬ b < 0 := by omega
  simp only [clause, lit, List.any_cons, List.any_nil, Bool.or_false, n1, n2, n3, n4, ite_true, ite_false, Int.natAbs_neg] at h1 h2
  revert h1 h2
  cases τ a.natAbs <;> cases τ b.natAbs <;> simp

/-! Steps that change the clauses -/

/-- If `p` implies `q` on a list, and both hold as often, they agree on it. -/
theorem countP_agree {α} {p q : α → Bool} : ∀ {L : List α}, (∀ x ∈ L, p x = true → q x = true) →
    L.countP p = L.countP q → ∀ x ∈ L, p x = q x
  | [], _, _, x, hx => by cases hx
  | a :: L, hi, he, x, hx => by
    have hi' : ∀ x ∈ L, p x = true → q x = true := fun x h => hi x (List.mem_cons_of_mem _ h)
    have hle : L.countP p ≤ L.countP q := List.countP_mono_left hi'
    have ha := hi a List.mem_cons_self
    rw [List.countP_cons, List.countP_cons] at he
    have key : p a = q a ∧ L.countP p = L.countP q := by
      cases hp : p a <;> cases hq : q a <;> simp [hp, hq] at he ha ⊢ <;> omega
    rcases List.mem_cons.mp hx with rfl | hx
    · exact key.1
    · exact countP_agree hi' key.2 x hx

/-- Each model of `cs` is one of `ds`, over the same variables, with the same shown ones, and both have the same count. Then they have
the same ways, and so the same weighted count. -/
theorem total_move {cs ds : List (List Int)} {n S : Nat} (hsub : ∀ σ, cnf σ cs = true → cnf σ ds = true)
    (he : projected n cs S = projected n ds S) (w : Nat → Bool → Num) :
    total n S w (ext cs n S) = total n S w (ext ds n S) := by
  have imp : ∀ b ∈ table n, extB cs n S [] b = true → extB ds n S [] b = true := by
    intro b _ h
    obtain ⟨r, hr, h1, h2⟩ := Arjun.extB_iff.mp h
    exact Arjun.extB_iff.mpr ⟨r, hr, hsub _ h1, h2⟩
  have eq := countP_agree imp he
  exact total_congr w fun σ => eq _ (cut_mem n S σ)

end Cert.Warjun
