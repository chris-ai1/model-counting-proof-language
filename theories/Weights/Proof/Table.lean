import Weights.Proof.Math
import Components.Proof.Rows
/-
Sums over the rows of the table of all assignments, which is how `weights.lib` adds weights, are the sums of `Sums.lean`.
-/
namespace Cert.Weights
open Cert Cert.Count Cert.Cnf Cert.Components

set_option linter.unusedSimpArgs false

/-- The sum of `f` over a list, from the left, as a loop adds. -/
def lsum {α} (xs : List α) (f : α → Num) : Num := xs.foldl (fun x a => x + f a) 0

theorem foldl_add {α} (f : α → Num) : ∀ (xs : List α) (c : Num), xs.foldl (fun x a => x + f a) c = c + lsum xs f
  | [], c => (add_zero c).symm
  | a :: xs, c => by
    simp only [lsum, List.foldl_cons]
    rw [foldl_add f xs (c + f a), foldl_add f xs (0 + f a), zero_add, add_assoc]

theorem lsum_nil {α} (f : α → Num) : lsum [] f = 0 := rfl

theorem lsum_cons {α} (a : α) (xs : List α) (f : α → Num) : lsum (a :: xs) f = f a + lsum xs f := by
  show xs.foldl (fun x a => x + f a) (0 + f a) = _
  rw [foldl_add, zero_add]

theorem lsum_append {α} (f : α → Num) : ∀ (xs ys : List α), lsum (xs ++ ys) f = lsum xs f + lsum ys f
  | [], ys => (zero_add _).symm
  | a :: xs, ys => by rw [List.cons_append, lsum_cons, lsum_cons, lsum_append f xs ys, add_assoc]

theorem lsum_map {α β} (g : β → α) (f : α → Num) : ∀ xs : List β, lsum (xs.map g) f = lsum xs (fun b => f (g b))
  | [] => rfl
  | b :: xs => by rw [List.map_cons, lsum_cons, lsum_cons, lsum_map g f xs]

theorem lsum_congr {α} {f g : α → Num} : ∀ {xs : List α}, (∀ a ∈ xs, f a = g a) → lsum xs f = lsum xs g
  | [], _ => rfl
  | a :: xs, h => by
    rw [lsum_cons, lsum_cons, h a List.mem_cons_self, lsum_congr fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- The loop of the library adds three integers; this is the same sum. -/
theorem fsum_num {α} (f : α → Frac) : ∀ (xs : List α) (c : Frac), 0 < c.den → (∀ a ∈ xs, 0 < (f a).den) →
    0 < (xs.foldl (fun x a => fadd x (f a)) c).den ∧ (xs.foldl (fun x a => fadd x (f a)) c).num = c.num + lsum xs fun a => (f a).num
  | [], c, hc, _ => ⟨hc, (add_zero _).symm⟩
  | a :: xs, c, hc, h => by
    have ha := h a List.mem_cons_self
    obtain ⟨h1, h2⟩ := fsum_num f xs (fadd c (f a)) (fadd_den hc ha) fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine ⟨h1, ?_⟩
    rw [List.foldl_cons, h2, fadd_num (by omega) (by omega), lsum_cons, add_assoc]

/-! All rows -/

theorem none_upd (x : Nat) : upd (fun _ => false) x false = fun _ => false := by
  funext y; simp [upd]

/-- The sum over all rows is the sum over all ways to set the variables `1 .. n`. -/
theorem rows_sum {A : Nat} : ∀ (n : Nat) (G : Assignment → Num), (∀ v, 1 ≤ v → v ≤ n → A.testBit v = true) →
    lsum (rows n) (fun r => G (ofRow (false :: r))) = sumOn n A G (fun _ => false)
  | 0, G, _ => by
    have : ofRow [false] = fun _ => false := by
      funext i; cases i <;> simp [ofRow]
    show lsum [[]] _ = G _
    rw [lsum_cons, lsum_nil, add_zero, this]
  | n + 1, G, hA => by
    have step : ∀ rs : List (List Bool), (∀ r ∈ rs, r.length = n) →
        lsum (rs.flatMap fun r => [r ++ [false], r ++ [true]]) (fun r => G (ofRow (false :: r))) =
        lsum rs (fun r => G (upd (ofRow (false :: r)) (n + 1) false) + G (upd (ofRow (false :: r)) (n + 1) true)) := by
      intro rs
      induction rs with
      | nil => intro _; rfl
      | cons r rs ih =>
        intro h
        have h1 := h r List.mem_cons_self
        have e (b : Bool) : ofRow (false :: (r ++ [b])) = upd (ofRow (false :: r)) (n + 1) b := by
          rw [← List.cons_append, ofRow_append, List.length_cons, h1]
        rw [List.flatMap_cons, lsum_append, lsum_cons, lsum_cons, lsum_nil, add_zero, lsum_cons, e, e,
          ih fun r' hr => h r' (List.mem_cons_of_mem _ hr)]
    refine (step _ fun r h => rows_length h).trans
      ((rows_sum n (fun τ => G (upd τ (n + 1) false) + G (upd τ (n + 1) true)) fun v h1 h2 => hA v h1 (by omega)).trans ?_)
    show _ = if A.testBit (n + 1) = true then _ else _
    rw [if_pos (hA _ (by omega) (Nat.le_refl _)), sumOn_upd A G false (Nat.lt_succ_self n), sumOn_upd A G true (Nat.lt_succ_self n),
      ← sumOn_add]

/-- Is each variable among `1 .. k` that is true in `P`? -/
def low (P : Nat) : Nat → Assignment → Bool
  | 0, _ => true
  | k + 1, τ => low P k τ && (!τ (k + 1) || P.testBit (k + 1))

theorem low_upd {P x : Nat} (τ : Assignment) (b : Bool) : ∀ {k : Nat}, k < x → low P k (upd τ x b) = low P k τ
  | 0, _ => rfl
  | k + 1, h => by
    have : upd τ x b (k + 1) = τ (k + 1) := by simp [upd]; omega
    simp only [low, low_upd τ b (show k < x by omega), this]

theorem low_iff {P : Nat} {τ : Assignment} : ∀ {k : Nat}, low P k τ = true ↔ ∀ v, 1 ≤ v → v ≤ k → τ v = true → P.testBit v = true
  | 0 => ⟨fun _ v h1 h2 => by omega, fun _ => rfl⟩
  | k + 1 => by
    simp only [low, Bool.and_eq_true, low_iff (k := k), Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨h1, h2⟩ v hv hk ht
      by_cases e : v = k + 1
      · subst e
        rcases h2 with h2 | h2
        · rw [h2] at ht; cases ht
        · exact h2
      · exact h1 v hv (by omega) ht
    · intro h
      refine ⟨fun v hv hk => h v hv (by omega), ?_⟩
      cases e : τ (k + 1)
      · exact .inl rfl
      · exact .inr (h _ (by omega) (Nat.le_refl _) e)

/-- Only the ways that are false outside of `P` count: this is the sum over the ways to set `P`. -/
theorem low_sum {A P : Nat} : ∀ (k : Nat) (g : Assignment → Num), (∀ v, 1 ≤ v → v ≤ k → A.testBit v = true) →
    sumOn k A (fun τ => if low P k τ = true then g τ else 0) (fun _ => false) = sumOn k P g (fun _ => false)
  | 0, g, _ => rfl
  | k + 1, g, hA => by
    have ih := fun g => low_sum (P := P) k g fun v h1 h2 => hA v h1 (by omega)
    have self (τ : Assignment) (b : Bool) : upd τ (k + 1) b (k + 1) = b := by simp [upd]
    show (if A.testBit (k + 1) = true then _ else _) = if P.testBit (k + 1) = true then _ else _
    rw [if_pos (hA _ (by omega) (Nat.le_refl _)), sumOn_upd A _ false (Nat.lt_succ_self k), sumOn_upd A _ true (Nat.lt_succ_self k)]
    simp only [low, low_upd _ _ (Nat.lt_succ_self k), self]
    cases hP : P.testBit (k + 1)
    · simp only [Bool.not_false, Bool.true_or, Bool.and_true, Bool.not_true, Bool.or_false, Bool.and_false, Bool.false_eq_true, ite_false]
      rw [ih, sumOn_zero, add_zero, ← sumOn_upd P g false (Nat.lt_succ_self k), none_upd]
    · simp only [Bool.or_true, Bool.and_true, ite_true]
      rw [ih, ih, ← sumOn_upd P g false (Nat.lt_succ_self k), ← sumOn_upd P g true (Nat.lt_succ_self k)]

theorem low_of_cut {n P : Nat} {r : List Bool} (h : cut n P (ofRow r) = r) : low P n (ofRow r) = true := by
  refine low_iff.mpr fun v h1 h2 ht => ?_
  have := congrArg (fun s => ofRow s v) h
  simp only [cut_get h2, ht, Bool.true_and, decide_eq_true h1] at this
  exact this

theorem cut_of_low {n P : Nat} {r : List Bool} (hr : r ∈ table n) (h : low P n (ofRow r) = true) : cut n P (ofRow r) = r := by
  refine row_ext (n := n) (by simp [cut]) (table_length hr) fun v hv => ?_
  rw [cut_get hv]
  cases v with
  | zero => rw [table_zero hr]; rfl
  | succ v =>
    cases e : ofRow r (v + 1)
    · rfl
    · simp [low_iff.mp h (v + 1) (by omega) hv e]

/-- A sum over the rows of the table, where only rows that are false outside of `P` count. -/
theorem table_sum {n P : Nat} {p : List Bool → Bool} (hp : ∀ r ∈ table n, p r = true → cut n P (ofRow r) = r) (h : Assignment → Num) :
    lsum (table n) (fun r => if p r = true then h (ofRow r) else 0) =
      sumOn n P (fun σ => if p (cut n P σ) = true then h σ else 0) (fun _ => false) := by
  have hA : ∀ v, 1 ≤ v → v ≤ n → (2 ^ (n + 1) - 1).testBit v = true := fun v _ h2 => by
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
  rw [← low_sum n _ hA, ← rows_sum n _ hA, table, lsum_map]
  refine lsum_congr fun r hr => ?_
  have hr' : false :: r ∈ table n := List.mem_map.mpr ⟨r, hr, rfl⟩
  cases hl : low P n (ofRow (false :: r))
  · have : p (false :: r) = false := by
      cases e : p (false :: r)
      · rfl
      · rw [low_of_cut (hp _ hr' e)] at hl; cases hl
    simp [this]
  · simp [cut_of_low hr' hl]

/-- The same sum over the numbers of the rows. -/
theorem range_sum {α} [BEq α] [LawfulBEq α] {T : List α} (hT : T.Nodup) (d : α) (m : Nat → Bool) (h : α → Num) :
    lsum (List.range T.length) (fun j => if m j = true then h (T.getD j d) else 0) =
      lsum T (fun r => if m (T.idxOf r) = true then h r else 0) := by
  have e : (List.range T.length).map (fun j => T.getD j d) = T := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp [List.getElem?_eq_getElem h2]
  have := lsum_map (fun j => T.getD j d) (fun r => if m (T.idxOf r) = true then h r else 0) (List.range T.length)
  rw [e] at this
  rw [this]
  refine lsum_congr fun j hj => ?_
  have hj : j < T.length := by simpa using hj
  have : T.getD j d = T[j] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rw [this, hT.idxOf_getElem j hj]

end Cert.Weights
