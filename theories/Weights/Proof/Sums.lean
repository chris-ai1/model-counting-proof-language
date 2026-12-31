import Weights.Proof.Num
import Components.Proof.Math
/-
Sums over the ways to set some variables, and the weight of a way. Nothing here is about the language or the library.
Variables are 1, 2, .., and a set of them is a number, as in `Components/Proof/Math.lean`.
-/
namespace Cert.Weights
open Cert Cert.Cnf Cert.Components

/-- The sum of `g` over all ways to set the variables of `P` among `1 .. k`; the others are as in `σ`. -/
def sumOn : Nat → Nat → (Assignment → Num) → Assignment → Num
  | 0, _, g, σ => g σ
  | k + 1, P, g, σ =>
    if P.testBit (k + 1) then sumOn k P g (upd σ (k + 1) false) + sumOn k P g (upd σ (k + 1) true) else sumOn k P g σ

/-- The product of the weights of the literals that `σ` makes true, over the variables of `P` among `1 .. k`. -/
def wt (w : Nat → Bool → Num) (P : Nat) : Nat → Assignment → Num
  | 0, _ => 1
  | k + 1, σ => if P.testBit (k + 1) then wt w P k σ * w (k + 1) (σ (k + 1)) else wt w P k σ

/-- `g` does not look at variable `v`. -/
def Indep (g : Assignment → Num) (v : Nat) : Prop := ∀ τ b, g (upd τ v b) = g τ

theorem sumOn_congr {k P} {g h : Assignment → Num} (e : ∀ τ, g τ = h τ) (σ) : sumOn k P g σ = sumOn k P h σ := by
  rw [show g = h from funext e]

theorem sumOn_set {P Q : Nat} (g : Assignment → Num) : ∀ {k : Nat}, (∀ v, 1 ≤ v → v ≤ k → P.testBit v = Q.testBit v) →
    ∀ σ, sumOn k P g σ = sumOn k Q g σ
  | 0, _, _ => rfl
  | k + 1, h, σ => by
    have ih := sumOn_set g (k := k) fun v h1 h2 => h v h1 (by omega)
    simp only [sumOn, h (k + 1) (by omega) (Nat.le_refl _), ih]

theorem sumOn_upd {x : Nat} (P : Nat) (g : Assignment → Num) (b : Bool) : ∀ {k : Nat}, k < x →
    ∀ σ, sumOn k P g (upd σ x b) = sumOn k P (fun τ => g (upd τ x b)) σ
  | 0, _, _ => rfl
  | k + 1, h, σ => by
    have ih := sumOn_upd P g b (k := k) (x := x) (by omega)
    have e : x ≠ k + 1 := by omega
    simp only [sumOn, upd_comm e, ih]

theorem sumOn_add (P : Nat) (g h : Assignment → Num) : ∀ (k : Nat) σ,
    sumOn k P (fun τ => g τ + h τ) σ = sumOn k P g σ + sumOn k P h σ
  | 0, _ => rfl
  | k + 1, σ => by
    simp only [sumOn, sumOn_add P g h k]
    split
    · ac_rfl
    · rfl

theorem sumOn_scale (P : Nat) (c : Num) (g : Assignment → Num) : ∀ (k : Nat) σ,
    sumOn k P (fun τ => c * g τ) σ = c * sumOn k P g σ
  | 0, _ => rfl
  | k + 1, σ => by
    simp only [sumOn, sumOn_scale P c g k]
    split
    · rw [mul_add]
    · rfl

theorem sumOn_zero (P : Nat) : ∀ (k : Nat) σ, sumOn k P (fun _ => 0) σ = 0
  | 0, _ => rfl
  | k + 1, σ => by
    simp only [sumOn, sumOn_zero P k]
    split
    · exact zero_add 0
    · rfl

/-- Without a variable of `P`, there is one way. -/
theorem sumOn_none {P : Nat} (g : Assignment → Num) : ∀ {k : Nat}, (∀ v, 1 ≤ v → v ≤ k → P.testBit v = false) → ∀ σ, sumOn k P g σ = g σ
  | 0, _, _ => rfl
  | k + 1, h, σ => by
    simp only [sumOn, h (k + 1) (by omega) (Nat.le_refl _), Bool.false_eq_true, ite_false]
    exact sumOn_none g (fun v h1 h2 => h v h1 (by omega)) σ

theorem bit_insert {P v i : Nat} (h : i ≠ v) : (P ||| 2 ^ v).testBit i = P.testBit i := by
  simp only [Nat.testBit_or, Nat.testBit_two_pow, decide_eq_false (fun e : v = i => h e.symm), Bool.or_false]

theorem bit_self (P v : Nat) : (P ||| 2 ^ v).testBit v = true := by simp [Nat.testBit_or]

/-- One more variable: first the sum over its two values. -/
theorem sumOn_insert {P v : Nat} (h1 : 1 ≤ v) (hP : P.testBit v = false) : ∀ {k : Nat}, v ≤ k → ∀ (h : Assignment → Num) σ,
    sumOn k (P ||| 2 ^ v) h σ = sumOn k P (fun τ => h (upd τ v false) + h (upd τ v true)) σ
  | 0, hk, _, _ => by omega
  | k + 1, hk, h, σ => by
    by_cases e : v = k + 1
    · subst e
      have set (σ) : sumOn k (P ||| 2 ^ (k + 1)) h σ = sumOn k P h σ :=
        sumOn_set h (fun v _ h2 => bit_insert (by omega)) σ
      simp only [sumOn, bit_self, hP, ite_true, Bool.false_eq_true, ite_false, set, sumOn_upd P h _ (Nat.lt_succ_self k), sumOn_add]
    · have ih := sumOn_insert h1 hP (k := k) (by omega)
      simp only [sumOn, bit_insert (Ne.symm e), ih]

/-- Two sets without a common variable, and two functions that each look at one of them: the sum of the products is the product
of the sums. -/
theorem sumOn_mul {P Q : Nat} {g h : Assignment → Num} : ∀ {k : Nat},
    (∀ v, 1 ≤ v → v ≤ k → P.testBit v = true → Q.testBit v = false ∧ Indep h v) →
    (∀ v, 1 ≤ v → v ≤ k → Q.testBit v = true → Indep g v) →
    ∀ σ, sumOn k (P ||| Q) (fun τ => g τ * h τ) σ = sumOn k P g σ * sumOn k Q h σ
  | 0, _, _, _ => rfl
  | k + 1, hP, hQ, σ => by
    have ih := sumOn_mul (k := k) (fun v h1 h2 => hP v h1 (by omega)) (fun v h1 h2 => hQ v h1 (by omega))
    have same {f : Assignment → Num} (S : Nat) (hf : Indep f (k + 1)) (b : Bool) :
        sumOn k S f (upd σ (k + 1) b) = sumOn k S f σ := by
      rw [sumOn_upd S f b (Nat.lt_succ_self k)]
      exact sumOn_congr (fun τ => hf τ b) σ
    cases hp : P.testBit (k + 1) <;> cases hq : Q.testBit (k + 1)
    · simp only [sumOn, Nat.testBit_or, hp, hq, Bool.or_self, Bool.false_eq_true, ite_false, ih]
    · have hg := hQ (k + 1) (by omega) (Nat.le_refl _) hq
      simp only [sumOn, Nat.testBit_or, hp, hq, Bool.false_or, ite_true, Bool.false_eq_true, ite_false, ih, same P hg, mul_add]
    · have hh := (hP (k + 1) (by omega) (Nat.le_refl _) hp).2
      simp only [sumOn, Nat.testBit_or, hp, hq, Bool.or_false, ite_true, Bool.false_eq_true, ite_false, ih, same Q hh, add_mul]
    · have := (hP (k + 1) (by omega) (Nat.le_refl _) hp).1
      rw [hq] at this; cases this

/-! Weights -/

theorem wt_set {w : Nat → Bool → Num} {P Q : Nat} : ∀ {k : Nat}, (∀ v, 1 ≤ v → v ≤ k → P.testBit v = Q.testBit v) →
    ∀ σ, wt w P k σ = wt w Q k σ
  | 0, _, _ => rfl
  | k + 1, h, σ => by
    simp only [wt, h (k + 1) (by omega) (Nat.le_refl _), wt_set (k := k) (fun v h1 h2 => h v h1 (by omega)) σ]

theorem wt_agree {w : Nat → Bool → Num} {P : Nat} {σ τ : Assignment} : ∀ {k : Nat},
    (∀ v, 1 ≤ v → v ≤ k → P.testBit v = true → σ v = τ v) → wt w P k σ = wt w P k τ
  | 0, _ => rfl
  | k + 1, h => by
    have ih := wt_agree (w := w) (k := k) fun v h1 h2 => h v h1 (by omega)
    simp only [wt, ih]
    split
    · rename_i hb; rw [h (k + 1) (by omega) (Nat.le_refl _) hb]
    · rfl

theorem wt_none {w : Nat → Bool → Num} {P : Nat} : ∀ {k : Nat}, (∀ v, 1 ≤ v → v ≤ k → P.testBit v = false) → ∀ σ, wt w P k σ = 1
  | 0, _, _ => rfl
  | k + 1, h, σ => by
    simp only [wt, h (k + 1) (by omega) (Nat.le_refl _), Bool.false_eq_true, ite_false]
    exact wt_none (fun v h1 h2 => h v h1 (by omega)) σ

theorem wt_insert {w : Nat → Bool → Num} {P v : Nat} (h1 : 1 ≤ v) (hP : P.testBit v = false) : ∀ {k : Nat}, v ≤ k →
    ∀ σ, wt w (P ||| 2 ^ v) k σ = wt w P k σ * w v (σ v)
  | 0, hk, _ => by omega
  | k + 1, hk, σ => by
    by_cases e : v = k + 1
    · subst e
      simp only [wt, bit_self, hP, ite_true, Bool.false_eq_true, ite_false]
      rw [wt_set (fun v _ h2 => bit_insert (by omega)) σ]
    · have ih := wt_insert (w := w) h1 hP (k := k) (by omega) σ
      simp only [wt, bit_insert (Ne.symm e), ih]
      split
      · ac_rfl
      · rfl

theorem wt_or {w : Nat → Bool → Num} {P Q : Nat} : ∀ {k : Nat}, (∀ v, 1 ≤ v → v ≤ k → P.testBit v = true → Q.testBit v = false) →
    ∀ σ, wt w (P ||| Q) k σ = wt w P k σ * wt w Q k σ
  | 0, _, _ => (one_mul 1).symm
  | k + 1, h, σ => by
    have ih := wt_or (w := w) (k := k) (fun v h1 h2 => h v h1 (by omega)) σ
    cases hp : P.testBit (k + 1) <;> cases hq : Q.testBit (k + 1)
    · simp only [wt, Nat.testBit_or, hp, hq, Bool.or_self, Bool.false_eq_true, ite_false, ih]
    · simp only [wt, Nat.testBit_or, hp, hq, Bool.false_or, ite_true, Bool.false_eq_true, ite_false, ih]; ac_rfl
    · simp only [wt, Nat.testBit_or, hp, hq, Bool.or_false, ite_true, Bool.false_eq_true, ite_false, ih]; ac_rfl
    · have := h (k + 1) (by omega) (Nat.le_refl _) hp
      rw [hq] at this; cases this

end Cert.Weights
