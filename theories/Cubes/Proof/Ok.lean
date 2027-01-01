import Cubes.Proof.Math
import Cover.Proof.Admitted
/-
The data of `cubes.lib`, and the list of numbers that says which literals are true.
-/
namespace Cert.Cubes
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Arjun Cert.Cover

set_option linter.unusedSimpArgs false

load_library cubes

abbrev RawWit := List Int × List Int
abbrev RawFam := List Int × List Int × List RawWit

def witV (w : RawWit) : Value := .list #[ints w.1, ints w.2]
def witsV (ws : List RawWit) : Value := .list (ws.map witV).toArray
def famV (f : RawFam) : Value := .list #[ints f.1, ints f.2.1, witsV f.2.2]
def famsV (fs : List RawFam) : Value := .list (fs.map famV).toArray

theorem len_wits (ws : List RawWit) : Op1.eval .len (witsV ws) = some (.int ws.length) := by simp [Op1.eval, witsV]
theorem len_fams (fs : List RawFam) : Op1.eval .len (famsV fs) = some (.int fs.length) := by simp [Op1.eval, famsV]
theorem get_wits {ws : List RawWit} {k : Nat} (h : k < ws.length) : Op2.eval .get (witsV ws) (.int k) = some (witV ws[k]) := get_map _ _ h
theorem get_fams {fs : List RawFam} {k : Nat} (h : k < fs.length) : Op2.eval .get (famsV fs) (.int k) = some (famV fs[k]) := get_map _ _ h
theorem wit0 (w : RawWit) : Op2.eval .get (witV w) (.int 0) = some (ints w.1) := rfl
theorem wit1 (w : RawWit) : Op2.eval .get (witV w) (.int 1) = some (ints w.2) := rfl
theorem fam0 (f : RawFam) : Op2.eval .get (famV f) (.int 0) = some (ints f.1) := rfl
theorem fam1 (f : RawFam) : Op2.eval .get (famV f) (.int 1) = some (ints f.2.1) := rfl
theorem fam2 (f : RawFam) : Op2.eval .get (famV f) (.int 2) = some (witsV f.2.2) := rfl

variable {C : Calls}

theorem wit_ok (v : Value) : cubes.Witness.Ok C v ↔ ∃ w, v = witV w := by
  constructor
  · rintro ⟨x1, _, rfl, h1, x2, _, e1, h2, e2⟩
    cases e1; cases e2
    obtain ⟨a, rfl⟩ := (ints_ok _).mp h1
    obtain ⟨b, rfl⟩ := (ints_ok _).mp h2
    exact ⟨(a, b), rfl⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    exact ⟨_, _, rfl, (ints_ok _).mpr ⟨a, rfl⟩, _, _, rfl, (ints_ok _).mpr ⟨b, rfl⟩, rfl⟩

theorem wits_ok (v : Value) : (Ty.list cubes.Witness).Ok C v ↔ ∃ ws, v = witsV ws := list_ok wit_ok v

theorem fam_ok (v : Value) : cubes.Family.Ok C v ↔ ∃ f, v = famV f := by
  constructor
  · rintro ⟨x1, _, rfl, h1, x2, _, e1, h2, x3, _, e2, h3, e3⟩
    cases e1; cases e2; cases e3
    obtain ⟨a, rfl⟩ := (ints_ok _).mp h1
    obtain ⟨b, rfl⟩ := (ints_ok _).mp h2
    obtain ⟨ws, rfl⟩ := (wits_ok _).mp h3
    exact ⟨(a, b, ws), rfl⟩
  · rintro ⟨⟨a, b, ws⟩, rfl⟩
    exact ⟨_, _, rfl, (ints_ok _).mpr ⟨a, rfl⟩, _, _, rfl, (ints_ok _).mpr ⟨b, rfl⟩, _, _, rfl, (wits_ok _).mpr ⟨ws, rfl⟩, rfl⟩

theorem fams_ok (v : Value) : (Ty.list cubes.Family).Ok C v ↔ ∃ fs, v = famsV fs := list_ok fam_ok v

/-! The list `mark` -/

/-- The places of `a` with the number `s` are those of the literals of `L`. -/
def Marked (a : Array Value) (n : Nat) (s : Int) (L : List Int) : Prop :=
  (∀ i : Int, Value.get a i = some (.int s) → i - n ∈ L) ∧ ∀ l ∈ L, Value.get a (n + l) = some (.int s)

/-- No place has a number above `t`. -/
def Fresh (a : Array Value) (t : Int) : Prop := ∀ (i x : Int), Value.get a i = some (.int x) → x ≤ t

theorem Marked.add {a b : Array Value} {n : Nat} {s l : Int} {L : List Int} (h : Marked a n s L) (hp : Put a (n + l) (.int s) b) :
    Marked b n s (L ++ [l]) := by
  refine ⟨fun i hi => ?_, fun l' hl' => ?_⟩
  · rw [hp.2] at hi
    by_cases e : i = n + l
    · subst e
      have : (n : Int) + l - n = l := by omega
      rw [this]; simp
    · rw [if_neg e] at hi; exact List.mem_append_left _ (h.1 i hi)
  · rw [hp.2]
    by_cases e : (n : Int) + l' = n + l
    · rw [if_pos e]
    · rw [if_neg e]
      rcases List.mem_append.mp hl' with h' | h'
      · exact h.2 l' h'
      · rw [List.mem_singleton] at h'; subst h'; exact absurd rfl e

theorem Marked.keep {a b : Array Value} {n : Nat} {s t l : Int} {L : List Int} (h : Marked a n s L) (hp : Put a (n + l) (.int t) b)
    (hts : t ≠ s) (hl : l ∉ L) : Marked b n s L := by
  refine ⟨fun i hi => ?_, fun l' hl' => ?_⟩
  · rw [hp.2] at hi
    by_cases e : i = n + l
    · rw [if_pos e] at hi; exact absurd (Value.int.inj (Option.some.inj hi)) hts
    · rw [if_neg e] at hi; exact h.1 i hi
  · have e : ¬ (n : Int) + l' = n + l := fun e => hl (by have : l' = l := by omega
                                                         exact this ▸ hl')
    rw [hp.2, if_neg e]
    exact h.2 l' hl'

theorem Fresh.put {a b : Array Value} {i t s : Int} (h : Fresh a t) (hp : Put a i (.int s) b) (hs : s ≤ t) : Fresh b t := by
  intro j x hj
  rw [hp.2] at hj
  by_cases e : j = i
  · rw [if_pos e] at hj; cases hj; exact hs
  · rw [if_neg e] at hj; exact h j x hj

theorem Fresh.mono {a : Array Value} {t t' : Int} (h : Fresh a t) (hts : t ≤ t') : Fresh a t' :=
  fun i x hi => Int.le_trans (h i x hi) hts

theorem Marked.new {a : Array Value} {n : Nat} {s t : Int} (h : Fresh a t) (hts : t < s) : Marked a n s [] :=
  ⟨fun i hi => absurd (h i s hi) (by omega), fun l hl => nomatch hl⟩

/-- The place has the number. -/
theorem mark_eq {M I T : Expr} {env : Env} {a : Array Value} {i s : Int}
    (h : (Expr.op2 .eq (.op2 .get M I) T).eval C env = some (.bool true)) (hM : M.eval C env = some (.list a))
    (hI : I.eval C env = some (.int i)) (hT : T.eval C env = some (.int s)) : Value.get a i = some (.int s) := by
  obtain ⟨z, h1, h2⟩ := eq_true h
  cases val_of h2 hT
  rw [eval_op2 hM hI, op_get] at h1
  exact h1

/-- The place does not have the number. -/
theorem mark_ne {M I T : Expr} {env : Env} {a : Array Value} {i s : Int}
    (h : (Expr.op2 .eq (.op2 .get M I) T).eval C env = some (.bool false)) (hM : M.eval C env = some (.list a))
    (hI : I.eval C env = some (.int i)) (hT : T.eval C env = some (.int s)) : Value.get a i ≠ some (.int s) := by
  obtain ⟨x, y, hx, hy, he⟩ := op2_some h
  cases val_of hy hT
  rw [eval_op2 hM hI, op_get] at hx
  intro hh
  rw [hh] at hx
  cases hx
  rw [op_eq] at he
  simp at he

theorem fill_zero (n : Nat) : Op2.eval .fill (.int (2 * (n : Int) + 1)) (.int 0) =
    some (.list (Array.replicate (2 * n + 1) (.int 0))) := by
  exact_mod_cast op_fill (2 * n + 1) (.int 0)

end Cert.Cubes
