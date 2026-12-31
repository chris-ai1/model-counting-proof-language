import Meaning.Weighted
/-
The numbers of `weights.lib`: three integers `(re + im·i) / den`, and the number of `Meaning/Weighted.lean` that they are.
Sums and products of the three integers are those of the numbers, and the numbers form a commutative ring.
-/
namespace Cert.Weights
open Cert

instance : Add Num := ⟨Num.add⟩
instance : Mul Num := ⟨Num.mul⟩
instance : OfNat Num 0 := ⟨⟨0, 0⟩⟩
instance : OfNat Num 1 := ⟨⟨1, 0⟩⟩

theorem add_re (a b : Num) : (a + b).re = a.re + b.re := rfl
theorem add_im (a b : Num) : (a + b).im = a.im + b.im := rfl
theorem mul_re (a b : Num) : (a * b).re = a.re * b.re - a.im * b.im := rfl
theorem mul_im (a b : Num) : (a * b).im = a.re * b.im + a.im * b.re := rfl
theorem zero_re : (0 : Num).re = 0 := rfl
theorem zero_im : (0 : Num).im = 0 := rfl
theorem one_re : (1 : Num).re = 1 := rfl
theorem one_im : (1 : Num).im = 0 := rfl

theorem num_ext {a b : Num} (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by
  cases a; cases b; simp_all

/-- Both parts of an equation of numbers, as equations of rationals. -/
macro "num" : tactic =>
  `(tactic| (apply num_ext <;> simp only [add_re, add_im, mul_re, mul_im, zero_re, zero_im, one_re, one_im] <;> grind))

theorem add_comm (a b : Num) : a + b = b + a := by num
theorem add_assoc (a b c : Num) : a + b + c = a + (b + c) := by num
theorem zero_add (a : Num) : 0 + a = a := by num
theorem add_zero (a : Num) : a + 0 = a := by num
theorem mul_comm (a b : Num) : a * b = b * a := by num
theorem mul_assoc (a b c : Num) : a * b * c = a * (b * c) := by num
theorem one_mul (a : Num) : 1 * a = a := by num
theorem mul_one (a : Num) : a * 1 = a := by num
theorem zero_mul (a : Num) : 0 * a = 0 := by num
theorem mul_zero (a : Num) : a * 0 = 0 := by num
theorem mul_add (a b c : Num) : a * (b + c) = a * b + a * c := by num
theorem add_mul (a b c : Num) : (a + b) * c = a * c + b * c := by num

instance : Std.Commutative (α := Num) (· + ·) := ⟨add_comm⟩
instance : Std.Associative (α := Num) (· + ·) := ⟨add_assoc⟩
instance : Std.Commutative (α := Num) (· * ·) := ⟨mul_comm⟩
instance : Std.Associative (α := Num) (· * ·) := ⟨mul_assoc⟩

/-! Three integers -/

def fzero : Frac := ⟨0, 0, 1⟩
def fone : Frac := ⟨1, 0, 1⟩
def fadd (a b : Frac) : Frac := ⟨a.re * b.den + b.re * a.den, a.im * b.den + b.im * a.den, a.den * b.den⟩
def fmul (a b : Frac) : Frac := ⟨a.re * b.re + -1 * (a.im * b.im), a.re * b.im + a.im * b.re, a.den * b.den⟩
def feq (a b : Frac) : Bool := decide (a.re * b.den = b.re * a.den) && decide (a.im * b.den = b.im * a.den)

theorem cast_ne {d : Int} (h : d ≠ 0) : (d : Rat) ≠ 0 := by exact_mod_cast h

theorem fzero_num : fzero.num = 0 := by
  apply num_ext <;> simp [fzero, Frac.num, zero_re, zero_im] <;> grind
theorem fone_num : fone.num = 1 := by
  apply num_ext <;> simp [fone, Frac.num, one_re, one_im] <;> grind

theorem fadd_num {a b : Frac} (ha : a.den ≠ 0) (hb : b.den ≠ 0) : (fadd a b).num = a.num + b.num := by
  have := cast_ne ha
  have := cast_ne hb
  apply num_ext <;> simp only [add_re, add_im, fadd, Frac.num] <;> push_cast <;> grind

theorem fmul_num {a b : Frac} (ha : a.den ≠ 0) (hb : b.den ≠ 0) : (fmul a b).num = a.num * b.num := by
  have := cast_ne ha
  have := cast_ne hb
  apply num_ext <;> simp only [mul_re, mul_im, fmul, Frac.num] <;> push_cast <;> grind

theorem feq_iff {a b : Frac} (ha : a.den ≠ 0) (hb : b.den ≠ 0) : feq a b = true ↔ a.num = b.num := by
  have h1 := cast_ne ha
  have h2 := cast_ne hb
  simp only [feq, Bool.and_eq_true, decide_eq_true_eq, Frac.num, Num.mk.injEq]
  constructor
  · rintro ⟨e1, e2⟩
    have e1 : (a.re : Rat) * b.den = b.re * a.den := by exact_mod_cast e1
    have e2 : (a.im : Rat) * b.den = b.im * a.den := by exact_mod_cast e2
    constructor <;> grind
  · rintro ⟨e1, e2⟩
    have e1 : (a.re : Rat) * b.den = b.re * a.den := by grind
    have e2 : (a.im : Rat) * b.den = b.im * a.den := by grind
    exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩

theorem fadd_den {a b : Frac} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (fadd a b).den := Int.mul_pos ha hb
theorem fmul_den {a b : Frac} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (fmul a b).den := Int.mul_pos ha hb

theorem value_inj {a b : Frac} (h : a.value = b.value) : a = b := by
  cases a; cases b; simpa [Frac.value] using h

end Cert.Weights
