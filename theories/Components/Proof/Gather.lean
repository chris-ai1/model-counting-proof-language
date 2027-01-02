import Components.Proof.Search
/-
Sets in pieces of 30 elements, and `gather` of `components.lib`, which puts the pieces together again.
-/
namespace Cert.Components
open Cert Cert.Count Cert.Cnf

set_option linter.unusedSimpArgs false

variable {C : Calls}

/-- The number of a piece of data, if it is one. -/
def intOf : Value → Int
  | .int i => i
  | _ => 0

/-- The pieces `xs`, each `s` bits wide, as one number: the sum of `xs[j] * 2^(s j)`. -/
def pack (s : Nat) : List Int → Int
  | [] => 0
  | x :: xs => x + 2 ^ s * pack s xs

/-- Pieces of 30 bits: each element of `a` is a natural number below `2^30`. -/
def Words (a : Array Value) : Prop := ∀ x ∈ a, ∃ m : Nat, x = .int m ∧ m < 2 ^ 30

/-- Element `i` of the set that the pieces `a` stand for: bit `i % 30` of piece `i / 30`. -/
def WordBit (a : Array Value) (i : Nat) : Prop := ∃ m : Nat, a[i / 30]? = some (.int m) ∧ m.testBit (i % 30) = true

/-- One round of `gather`: neighbours `x, y` of width `s` become `x + y * 2^s`. -/
def pairs (s : Nat) : List Int → List Int
  | x :: y :: r => (x + y * 2 ^ s) :: pairs s r
  | l => l

theorem pack_pairs (s : Nat) : ∀ l, pack (s + s) (pairs s l) = pack s l
  | [] => rfl
  | [x] => rfl
  | x :: y :: r => by
    simp only [pairs, pack, pack_pairs s r, Int.pow_add]
    grind

theorem pairs_length (s : Nat) : ∀ l, (pairs s l).length = (l.length + 1) / 2
  | [] => rfl
  | [x] => by simp [pairs]
  | x :: y :: r => by simp only [pairs, List.length_cons, pairs_length s r]; omega

theorem pairs_append (s : Nat) : ∀ l r, l.length % 2 = 0 → pairs s (l ++ r) = pairs s l ++ pairs s r
  | [], r, _ => rfl
  | [x], r, h => by simp at h
  | x :: y :: l, r, h => by
    simp only [List.cons_append, pairs, pairs_append s l r (by simp at h; omega)]

theorem pairs_two (s : Nat) {L : List Int} {i : Nat} (h : i < L.length) (hi : i % 2 = 1) :
    pairs s (L.take (i + 1)) = pairs s (L.take (i - 1)) ++ [L[i - 1] + L[i] * 2 ^ s] := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [List.take_succ_eq_append_getElem h, List.take_succ_eq_append_getElem (by omega), List.append_assoc,
    pairs_append s _ _ (by simp; omega)]
  rfl

theorem pairs_last (s : Nat) {L : List Int} {x : Int} (h : L.length % 2 = 1) (hx : L[L.length - 1]? = some x) :
    pairs s L = pairs s (L.take (L.length - 1)) ++ [x] := by
  have hl : L.length - 1 < L.length := by omega
  rw [List.getElem?_eq_getElem hl] at hx
  cases hx
  calc pairs s L = pairs s (L.take (L.length - 1 + 1)) := by rw [Nat.sub_add_cancel (by omega), List.take_length]
    _ = _ := by rw [List.take_succ_eq_append_getElem hl, pairs_append s _ _ (by simp; omega)]; rfl

private theorem push_ints (c : List Int) (x : Int) : Op2.eval .push (ints c) (.int x) = some (ints (c ++ [x])) := by
  simp [ints, op_push]

theorem list_ints {a : Array Value} (ha : ∀ x ∈ a, ∃ i : Int, x = .int i) : Value.list a = ints (a.toList.map intOf) := by
  have : a.toList.map (Value.int ∘ intOf) = a.toList.map id :=
    List.map_congr_left fun x hx => by obtain ⟨i, rfl⟩ := ha x (by simpa using hx); rfl
  simp only [ints, List.map_map, this, List.map_id, Array.toArray_toList]

/-- `gather` puts the pieces together: neighbours, then pairs of them, and so on. -/
theorem gather_some {a : Array Value} {v} (ha : ∀ x ∈ a, ∃ i : Int, x = .int i)
    (h : components.gather.call [.list a] = some v) : v = .int (pack 30 (a.toList.map intOf)) := by
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨e3, h3, h⟩ := seq_some h
  cases h1
  cases h2
  let A := a.toList.map intOf
  have hA : Value.list a = ints A := list_ints ha
  -- Outer loop: `xs` is `L`, `s` bits wide, and stands for the same number; a round halves its length.
  obtain ⟨L, s, w3, w4, w5, w6, w7, rfl, hp, hl⟩ := loop_inv (n := a.size)
    (fun t e => ∃ (L : List Int) (s : Nat) (w3 w4 w5 w6 w7 : Value), e = [.list a, ints L, .int s, w3, w4, w5, w6, w7, .int 0] ∧
      pack s L = pack 30 A ∧ L.length ≤ max 1 (a.size - t))
    h3 (by ev []) ⟨A, 30, _, _, _, _, _, by rw [← hA]; rfl, rfl, by simp [A]; omega⟩ (by
      rintro t e e' ht ⟨L, s, w3, w4, w5, w6, w7, rfl, hp, hl⟩ h
      rcases ite_some h with ⟨hc, h⟩ | ⟨hc, h⟩
      · ev_at hc [len_ints]
        obtain ⟨e1, h1, h⟩ := seq_some h
        obtain ⟨e2, h2, h⟩ := seq_some h
        obtain ⟨e3, h3, h⟩ := seq_some h
        obtain ⟨e4, h4, h⟩ := seq_some h
        obtain ⟨e5, h5, h⟩ := seq_some h
        obtain ⟨e6, h6, h7⟩ := seq_some h
        cases h1
        cases h2
        cases h3
        -- Inner loop: after `i` elements, `ys` holds their pairs and, if `i` is odd, `x` is the last one.
        obtain ⟨ys, x, b, w, rfl, hb, hy, hx⟩ := loop_inv (n := L.length)
          (fun i e => ∃ (ys : List Int) (x : Int) (b : Bool) (w : Value),
            e = [.list a, ints L, .int s, .int t, ints ys, .bool b, .int x, w, .int 0] ∧
            (b = true ↔ i % 2 = 1) ∧ ys = pairs s (L.take (i - i % 2)) ∧ (b = true → L[i - 1]? = some x))
          h4 (by ev [len_ints]) ⟨[], 0, false, _, rfl, by simp, by simp [pairs], by simp⟩ (by
            rintro i e e' hi ⟨ys, x, b, w, rfl, hb, hy, hx⟩ h
            obtain ⟨e1, h1, h2⟩ := seq_some h
            rcases ite_some h1 with ⟨hc, h1⟩ | ⟨hc, h1⟩
            · ev_at hc []
              subst hc
              have hb := hb.mp rfl
              obtain ⟨y, hv, rfl⟩ := set_some h1
              have hx := hx rfl
              rw [List.getElem?_eq_getElem (by omega)] at hx
              cases hx
              ev_at hv [get_ints hi, push_ints]
              subst hv
              obtain ⟨z, hz, rfl⟩ := set_some h2
              ev_at hz []
              subst hz
              refine ⟨_, _, false, _, rfl, by simp; omega, ?_, by simp⟩
              rw [show i + 1 - (i + 1) % 2 = i + 1 by omega, pairs_two s hi hb, hy, show i - i % 2 = i - 1 by omega]
            · ev_at hc []
              subst hc
              obtain ⟨y, hv, rfl⟩ := set_some h1
              ev_at hv [get_ints hi]
              subst hv
              obtain ⟨z, hz, rfl⟩ := set_some h2
              ev_at hz []
              subst hz
              refine ⟨_, _, true, _, rfl, by simp at hb; simp; omega, ?_, by simp⟩
              rw [hy]
              simp at hb
              congr 2
              omega)
        -- The last element, if there is no neighbour for it.
        have h5 : e5 = [.list a, ints L, .int s, .int t, ints (pairs s L), .bool b, .int x, w, .int 0] := by
          rcases ite_some h5 with ⟨hc, h5⟩ | ⟨hc, h5⟩
          · ev_at hc []
            subst hc
            have hb := hb.mp rfl
            obtain ⟨y, hv, rfl⟩ := set_some h5
            ev_at hv [push_ints]
            subst hv
            rw [pairs_last s hb (hx rfl), hy, show L.length - L.length % 2 = L.length - 1 by omega]
            rfl
          · ev_at hc []
            subst hc
            cases h5
            simp at hb
            rw [hy, show L.length - L.length % 2 = L.length by omega, List.take_length]
        subst h5
        cases h6
        cases h7
        refine ⟨pairs s L, s + s, .int t, ints (pairs s L), .bool b, .int x, w, by simp, by rw [pack_pairs, hp], ?_⟩
        rw [pairs_length]
        omega
      · ev_at hc [len_ints]
        cases h
        exact ⟨L, s, _, _, _, _, _, rfl, hp, by omega⟩)
  -- At most one piece is left, and it is the whole number.
  rw [Nat.sub_self] at hl
  obtain ⟨e1, h1, h2⟩ := seq_some h
  cases h1
  rw [← hp]
  rcases ite_some h2 with ⟨hc, h2⟩ | ⟨hc, h2⟩
  · ev_at hc [len_ints]
    obtain ⟨x, rfl⟩ : ∃ x, L = [x] := match L, hl, hc with | [x], _, _ => ⟨x, rfl⟩
    cases h2
    ev_at hr [get_ints (c := [x]) (k := 0) (by simp)]
    simp [components.gather, ints, pack] at hr
    ev_at hr []
    simp [pack, hr]
  · ev_at hc [len_ints]
    cases h2
    subst hc
    simp [components.gather] at hr
    ev_at hr []
    simp [pack, hr]

/-- `pack_bits` for a list: the bits of the number are those of the pieces. -/
theorem pack_bits_list : ∀ l : List Value, (∀ x ∈ l, ∃ m : Nat, x = .int m ∧ m < 2 ^ 30) →
    ∃ N : Nat, pack 30 (l.map intOf) = N ∧ ∀ i, N.testBit i = true ↔ ∃ m : Nat, l[i / 30]? = some (.int m) ∧ m.testBit (i % 30) = true
  | [], _ => ⟨0, rfl, fun i => by simp⟩
  | x :: l, hl => by
    obtain ⟨m, rfl, hm⟩ := hl x List.mem_cons_self
    obtain ⟨N, hN, hb⟩ := pack_bits_list l fun y hy => hl y (List.mem_cons_of_mem _ hy)
    refine ⟨2 ^ 30 * N + m, by
      simp only [List.map_cons, pack, intOf, hN]; rw [Int.add_comm]; norm_cast, fun i => ?_⟩
    rw [Nat.testBit_two_pow_mul_add N hm]
    by_cases h : i < 30
    · rw [ite_eq_left h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
      simp only [List.getElem?_cons_zero, Option.some.injEq, Value.int.injEq, Int.ofNat_inj, exists_eq_left']
    · rw [ite_eq_right h, hb, show i / 30 = (i - 30) / 30 + 1 by omega, show i % 30 = (i - 30) % 30 by omega]
      simp

/-- Pieces of 30 bits stand for the set of their bits. -/
theorem pack_bits {a : Array Value} (ha : Words a) :
    ∃ N : Nat, pack 30 (a.toList.map intOf) = N ∧ ∀ i, N.testBit i = true ↔ WordBit a i := by
  obtain ⟨N, hN, hb⟩ := pack_bits_list a.toList fun x hx => ha x (by simpa using hx)
  exact ⟨N, hN, fun i => by rw [hb]; simp [WordBit]⟩

end Cert.Components
