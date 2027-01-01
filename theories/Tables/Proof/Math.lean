import Components.Proof.Meaning
/-
Tables, as mathematics. A table has a scope `U`, a list of variables in ascending order, and a number for each `j < 2 ^ U.length`:
entry `j` is about the assignments in which variable `U[k]` is true exactly if bit `k` of `j` is set. `pat U j` has the literals that
say so. For each entry, the two bounds of a component hold (`Components/Proof/Math.lean`), with these literals: `Upper` for the models
in which they are true, and `Lower` with assignments in which they are true. Nothing here is about the language or the library.
-/
namespace Cert.Tables
open Cert Cert.Cnf Cert.Components

theorem ifp {α} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by simp [h]
theorem ifn {α} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) : (if c then a else b) = b := by simp [h]

/-! Numbers of entries -/

/-- `j` with bit `b` put in at place `k`. -/
def ins (j k : Nat) (b : Bool) : Nat := j % 2 ^ k + (if b then 1 else 0) * 2 ^ k + 2 * (j - j % 2 ^ k)

theorem ins_eq (j k : Nat) (b : Bool) : ins j k b = 2 ^ k * ((if b then 1 else 0) + 2 * (j / 2 ^ k)) + j % 2 ^ k := by
  have h := Nat.div_add_mod j (2 ^ k)
  have : j - j % 2 ^ k = 2 ^ k * (j / 2 ^ k) := by omega
  rw [ins, this, Nat.mul_add, Nat.mul_left_comm 2, Nat.mul_comm (2 ^ k) (if b then 1 else 0)]
  omega

theorem ins_testBit (j k : Nat) (b : Bool) (p : Nat) :
    (ins j k b).testBit p = if p < k then j.testBit p else if p = k then b else j.testBit (p - 1) := by
  rw [ins_eq, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos k))]
  by_cases h : p < k
  · simp [h, Nat.testBit_mod_two_pow]
  · rw [ifn h, ifn h]
    by_cases e : p = k
    · subst e
      rw [Nat.sub_self, ifp rfl, Nat.testBit_zero]
      cases b <;> simp [Nat.add_mul_mod_self_left]
    · rw [ifn e]
      obtain ⟨m, hm⟩ : ∃ m, p - k = m + 1 := ⟨p - k - 1, by omega⟩
      rw [hm, Nat.testBit_succ]
      have : ((if b then 1 else 0) + 2 * (j / 2 ^ k)) / 2 = j / 2 ^ k := by cases b <;> simp <;> omega
      rw [this, Nat.testBit_div_two_pow]
      congr 1; omega

theorem ins_lt {j k m : Nat} (b : Bool) (h : j < 2 ^ m) (hk : k ≤ m) : ins j k b < 2 ^ (m + 1) := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [ins_testBit, ifn (by omega), ifn (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega)))

/-- The number whose bit `p` is bit `ps[p]` of `j`. -/
def pickN (j : Nat) (ps : List Nat) : Nat :=
  (List.range ps.length).foldl (fun i p => i + (if j.testBit (ps.getD p 0) then 1 else 0) * 2 ^ p) 0

theorem pick_fold (j : Nat) (ps : List Nat) : ∀ m, (List.range m).foldl (fun i p => i + (if j.testBit (ps.getD p 0) then 1 else 0) * 2 ^ p) 0 < 2 ^ m ∧
    ∀ p, ((List.range m).foldl (fun i p => i + (if j.testBit (ps.getD p 0) then 1 else 0) * 2 ^ p) 0).testBit p =
      (decide (p < m) && j.testBit (ps.getD p 0)) := by
  intro m
  induction m with
  | zero => exact ⟨by simp, fun p => by simp⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range m).foldl (fun i p => i + (if j.testBit (ps.getD p 0) then 1 else 0) * 2 ^ p) 0 = g at h1 h2
    have e : g + (if j.testBit (ps.getD m 0) then 1 else 0) * 2 ^ m = 2 ^ m * (if j.testBit (ps.getD m 0) then 1 else 0) + g := by
      rw [Nat.mul_comm]; omega
    refine ⟨?_, fun p => ?_⟩
    · rw [Nat.pow_succ]; split <;> omega
    · rw [e, Nat.testBit_two_pow_mul_add _ h1]
      by_cases h : p < m
      · simp [h, h2, show p < m + 1 by omega]
      · rw [ifn h]
        by_cases e' : p = m
        · subst e'; cases j.testBit (ps.getD p 0) <;> simp
        · obtain ⟨q, hq⟩ : ∃ q, p - m = q + 1 := ⟨p - m - 1, by omega⟩
          rw [hq, show decide (p < m + 1) = false from decide_eq_false (by omega), Bool.false_and]
          cases j.testBit (ps.getD m 0) <;> simp [Nat.testBit_succ]

theorem pickN_lt (j : Nat) (ps : List Nat) : pickN j ps < 2 ^ ps.length := (pick_fold j ps ps.length).1
theorem pickN_testBit (j : Nat) (ps : List Nat) {p : Nat} (h : p < ps.length) : (pickN j ps).testBit p = j.testBit ps[p] := by
  rw [pickN, (pick_fold j ps ps.length).2, decide_eq_true h, Bool.true_and, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

/-! Scopes -/

/-- Variables of `1 .. n`, in ascending order. -/
def Asc (n : Nat) (U : List Int) : Prop := ∀ k (h : k < U.length), (if k = 0 then 0 else U.getD (k - 1) 0) < U[k] ∧ U[k] ≤ n

theorem Asc.pos {n U} (h : Asc n U) : ∀ k (hk : k < U.length), 0 < U[k] := by
  intro k
  induction k with
  | zero => intro hk; simpa using (h 0 hk).1
  | succ k ih =>
    intro hk
    have := (h (k + 1) hk).1
    rw [ifn (by omega), Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
    exact Int.lt_trans (ih (by omega)) this

theorem Asc.lt {n U} (h : Asc n U) : ∀ {i j : Nat} (hij : i < j) (hj : j < U.length), U[i]'(by omega) < U[j] := by
  intro i j
  induction j with
  | zero => intro hij; cases hij
  | succ j ih =>
    intro hij hj
    have := (h (j + 1) hj).1
    rw [ifn (by omega), Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
    by_cases e : i = j
    · subst e; exact this
    · exact Int.lt_trans (ih (by omega) (by omega)) this

theorem Asc.inj {n U} (h : Asc n U) {i j : Nat} (hi : i < U.length) (hj : j < U.length) (e : U[i] = U[j]) : i = j := by
  by_cases h1 : i < j
  · have := h.lt h1 hj; omega
  · by_cases h2 : j < i
    · have := h.lt h2 hi; omega
    · omega

theorem Asc.vars {n U} (h : Asc n U) : Components.Vars n U := fun v hv => by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
  exact ⟨h.pos k hk, (h k hk).2⟩

theorem Asc.erase {n U} (h : Asc n U) (k : Nat) : Asc n (U.eraseIdx k) := by
  intro p hp
  have hl : (U.eraseIdx k).length ≤ U.length := by rw [List.length_eraseIdx]; split <;> omega
  have hk : k < U.length → p + 1 < U.length := fun hk => by rw [List.length_eraseIdx, ifp hk] at hp; omega
  have get : ∀ q (hq : q < (U.eraseIdx k).length), ∃ r, ∃ (hr : r < U.length), (U.eraseIdx k)[q] = U[r] ∧ (q < k → r = q) ∧ (k ≤ q → r = q + 1) := by
    intro q hq
    rw [List.getElem_eraseIdx]
    have hq' : k ≤ q → q + 1 < U.length := fun hkq => by
      by_cases hk : k < U.length
      · rw [List.length_eraseIdx, ifp hk] at hq; omega
      · rw [List.length_eraseIdx, ifn hk] at hq; omega
    by_cases hqk : q < k
    · exact ⟨q, by omega, by simp [hqk], fun _ => rfl, fun h => by omega⟩
    · exact ⟨q + 1, hq' (by omega), by simp [hqk], fun h => by omega, fun _ => rfl⟩
  obtain ⟨r, hr, e, e1, e2⟩ := get p hp
  rw [e]
  refine ⟨?_, (h r hr).2⟩
  by_cases h0 : p = 0
  · rw [ifp h0]; exact h.pos r hr
  · rw [ifn h0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    obtain ⟨r', hr', e', e1', e2'⟩ := get (p - 1) (by omega)
    rw [Option.getD_some, e']
    refine h.lt (?_) hr
    · by_cases hpk : p < k
      · rw [e1 hpk, e1' (by omega)]; omega
      · rw [e2 (by omega)]
        by_cases hpk' : p - 1 < k
        · rw [e1' hpk']; omega
        · rw [e2' (by omega)]; omega

theorem mem_setN {n U} (h : Asc n U) {v : Nat} : (setN U).testBit v = true ↔ ∃ k, ∃ (hk : k < U.length), U[k] = (v : Int) := by
  rw [setN_bit]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
    have := h.pos k hk
    exact ⟨k, hk, by omega⟩
  · rintro ⟨k, hk, e⟩
    exact ⟨U[k], List.getElem_mem hk, by omega⟩

/-! The literals of an entry -/

def pat (U : List Int) (j : Nat) : List Int := (List.range U.length).map fun k => (if j.testBit k then 1 else -1) * U.getD k 0

theorem mem_pat {U : List Int} {j : Nat} {l : Int} :
    l ∈ pat U j ↔ ∃ k, ∃ (hk : k < U.length), l = if j.testBit k then U[k] else -U[k] := by
  simp only [pat, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k, hk, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    split <;> omega
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k, hk, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    split <;> omega

/-- All literals of the entry are true. -/
def Holds (U : List Int) (j : Nat) (σ : Assignment) : Prop := ∀ l ∈ pat U j, lit σ l = true

/-- Then the variables of the scope have the values that the entry says. -/
theorem Holds.value {n U j σ} (h : Holds U j σ) (hU : Asc n U) {k : Nat} (hk : k < U.length) : σ U[k].natAbs = j.testBit k := by
  have hp := hU.pos k hk
  have := h _ (mem_pat.mpr ⟨k, hk, rfl⟩)
  cases e : j.testBit k
  · rw [e, ifn (by simp)] at this
    rw [lit_neg (by omega)] at this
    have h2 : lit σ U[k] = σ U[k].natAbs := by unfold lit; rw [ifn (by omega)]
    rw [h2] at this
    simpa using this
  · rw [e, ifp rfl] at this
    have h2 : lit σ U[k] = σ U[k].natAbs := by unfold lit; rw [ifn (by omega)]
    rw [← h2, this]

theorem Holds.agree {n U j σ τ} (h : Holds U j σ) (h' : Holds U j τ) (hU : Asc n U) {v : Nat} (hv : (setN U).testBit v = true) :
    σ v = τ v := by
  obtain ⟨k, hk, e⟩ := (mem_setN hU).mp hv
  have h1 := h.value hU hk
  have h2 := h'.value hU hk
  rw [e, Int.natAbs_natCast] at h1 h2
  rw [h1, h2]

/-- The assignment of an entry. -/
def way (U : List Int) (j : Nat) : Assignment := fun v => (List.range U.length).any fun k => decide (U.getD k 0 = (v : Int)) && j.testBit k

theorem way_value {n U} (hU : Asc n U) (j : Nat) {k : Nat} (hk : k < U.length) : way U j U[k].natAbs = j.testBit k := by
  have hp := hU.pos k hk
  have e : (U[k].natAbs : Int) = U[k] := by omega
  simp only [way, e]
  cases hb : j.testBit k
  · rw [List.any_eq_false]
    intro k' hk'
    have hk' := List.mem_range.mp hk'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
    by_cases e' : U[k'] = U[k]
    · have := hU.inj hk' hk e'
      subst this
      simp [hb]
    · simp [e']
  · rw [List.any_eq_true]
    exact ⟨k, List.mem_range.mpr hk, by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, hb]⟩

theorem way_holds {n U} (hU : Asc n U) (j : Nat) : Holds U j (way U j) := by
  intro l hl
  obtain ⟨k, hk, rfl⟩ := mem_pat.mp hl
  have hp := hU.pos k hk
  have h2 : lit (way U j) U[k] = way U j U[k].natAbs := by unfold lit; rw [ifn (by omega)]
  cases e : j.testBit k
  · rw [ifn (by simp), lit_neg (by omega), h2, way_value hU j hk, e]; rfl
  · rw [ifp rfl, h2, way_value hU j hk, e]

theorem pat_in {n U} (hU : Asc n U) {j : Nat} {l : Int} (hl : l ∈ pat U j) : In n (setN U) l.natAbs := by
  obtain ⟨k, hk, rfl⟩ := mem_pat.mp hl
  have hp := hU.pos k hk
  have hn := (hU k hk).2
  have e : (if j.testBit k then U[k] else -U[k]).natAbs = U[k].natAbs := by split <;> omega
  rw [e]
  exact ⟨by omega, by omega, (mem_setN hU).mpr ⟨k, hk, by omega⟩⟩

/-! More about the bounds -/

theorem _root_.Cert.Components.Upper.one {n V} {Q : Assignment → Prop} (h : ∀ σ τ, Q σ → Q τ → Agree n V σ τ) : Upper n V Q 1 := by
  classical
  by_cases e : ∃ σ, Q σ
  · obtain ⟨τ, hτ⟩ := e
    exact ⟨[τ], rfl, fun σ hσ => ⟨τ, List.mem_cons_self, h σ τ hσ hτ⟩⟩
  · exact ⟨[fun _ => false], rfl, fun σ hσ => absurd ⟨σ, hσ⟩ e⟩

/-- As `Upper.both_part`, for sets that may have variables in common. -/
theorem _root_.Cert.Components.Upper.join {n V W S Q R a b} (h : Upper n (V &&& S) Q a) (h' : Upper n (W &&& S) R b) :
    Upper n ((V ||| W) &&& S) (fun σ => Q σ ∧ R σ) (a * b) := by
  obtain ⟨L, e, h⟩ := h
  obtain ⟨L', e', h'⟩ := h'
  refine ⟨L.flatMap fun σ => L'.map (mix (V &&& S) σ), by rw [length_product, e, e'], fun σ hσ => ?_⟩
  obtain ⟨τ, m, ha⟩ := h σ hσ.1
  obtain ⟨τ', m', ha'⟩ := h' σ hσ.2
  refine ⟨mix (V &&& S) τ τ', List.mem_flatMap.mpr ⟨τ, m, List.mem_map.mpr ⟨τ', m', rfl⟩⟩, fun v hv => ?_⟩
  cases e : (V &&& S).testBit v
  · rw [mix_out e]
    obtain ⟨h1, h2⟩ := in_and.mp hv
    refine ha' v (in_and.mpr ⟨(in_or.mp h1).resolve_left fun hV => ?_, h2⟩)
    rw [Nat.testBit_and, hV.2.2, h2] at e
    cases e
  · rw [mix_in (n := n) ⟨hv.1, hv.2.1, e⟩]
    exact ha v ⟨hv.1, hv.2.1, e⟩

theorem lower_zero (cs n O V K A) : Lower cs n O V K A 0 := ⟨[], rfl, List.Pairwise.nil, fun _ h => nomatch h⟩

/-- Fewer literals. -/
theorem _root_.Cert.Components.Lower.fewer {cs n O V K A B k} (h : Lower cs n O V K A k) (hs : ∀ l ∈ B, l ∈ A) : Lower cs n O V K B k := by
  obtain ⟨L, e, hp, h⟩ := h
  exact ⟨L, e, hp, fun τ hτ => ⟨(h τ hτ).1, fun l hl => (h τ hτ).2 l (hs l hl)⟩⟩

/-- One of them is enough. -/
theorem _root_.Cert.Components.Lower.first {cs n O V K A k} (h : Lower cs n O V K A (k + 1)) : Lower cs n O V K A 1 := by
  obtain ⟨L, e, -, h⟩ := h
  match L, e with
  | τ :: L, _ => exact ⟨[τ], rfl, List.pairwise_singleton _ _, fun σ hσ => h σ (by
      rw [List.mem_singleton.mp hσ]; exact List.mem_cons_self)⟩

/-- As `Lower.split`, where both sides also have the literals of `D`. -/
theorem _root_.Cert.Components.Lower.sum {cs n O V K K' A B D a b} {l : Int} (h : Lower cs n O V K A a) (h' : Lower cs n O V K' B b) (h0 : l ≠ 0)
    (hA : l ∈ A) (hB : -l ∈ B) (hO : O.testBit l.natAbs = true) (hD : ∀ m ∈ D, m ∈ A ∧ m ∈ B) :
    Lower cs n O V (K &&& K') D (a + b) := by
  obtain ⟨L, e, hp, h⟩ := h
  obtain ⟨L', e', hp', h'⟩ := h'
  refine ⟨L ++ L', by simp [e, e'], ?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨hp, hp', fun σ hσ τ hτ ha => ?_⟩
    obtain ⟨h1, h2⟩ := (h σ hσ).2 l hA
    have h3 := ((h' τ hτ).2 _ hB).2
    rw [lit_neg h0, ← lit_agree (ha _ (in_and.mpr ⟨h1, hO⟩)), h2] at h3
    cases h3
  · intro τ hτ
    rcases List.mem_append.mp hτ with hτ | hτ
    · refine ⟨fun i c hc hi => ?_, fun m hm => (h τ hτ).2 m (hD m hm).1⟩
      rw [Nat.testBit_and, Bool.and_eq_true] at hi
      exact (h τ hτ).1 i c hc hi.1
    · refine ⟨fun i c hc hi => ?_, fun m hm => (h' τ hτ).2 m (hD m hm).2⟩
      rw [Nat.testBit_and, Bool.and_eq_true] at hi
      exact (h' τ hτ).1 i c hc hi.2

theorem pairwise_product_mem {α β γ} {R : γ → γ → Prop} {S : α → α → Prop} {T : β → β → Prop} (f : α → β → γ) {ys : List β}
    (hy : ys.Pairwise T) : ∀ {xs : List α}, xs.Pairwise S →
    (∀ x ∈ xs, ∀ x' ∈ xs, ∀ y ∈ ys, ∀ y' ∈ ys, S x x' → R (f x y) (f x' y')) →
    (∀ x ∈ xs, ∀ y ∈ ys, ∀ y' ∈ ys, T y y' → R (f x y) (f x y')) → (xs.flatMap fun x => ys.map (f x)).Pairwise R
  | [], _, _, _ => by simp
  | x :: xs, h, h1, h2 => by
    obtain ⟨hx, h⟩ := List.pairwise_cons.mp h
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨?_, pairwise_product_mem f hy h (fun a ha a' ha' => h1 a (List.mem_cons_of_mem _ ha) a' (List.mem_cons_of_mem _ ha'))
      (fun a ha => h2 a (List.mem_cons_of_mem _ ha)), ?_⟩
    · rw [List.pairwise_map]
      exact hy.imp_of_mem fun m1 m2 t => h2 x List.mem_cons_self _ m1 _ m2 t
    · intro a ha b hb
      obtain ⟨y, m1, rfl⟩ := List.mem_map.mp ha
      obtain ⟨x', hx', hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨y', m2, rfl⟩ := List.mem_map.mp hb
      exact h1 x List.mem_cons_self x' (List.mem_cons_of_mem _ hx') y m1 y' m2 (hx x' hx')

/-- As `Lower.both`, for sets with variables in common, on which the literals of both sides say the same. -/
theorem _root_.Cert.Components.Lower.join {cs n O V W K K' A B a b} (h : Lower cs n O V K A a) (h' : Lower cs n O W K' B b)
    (hc : ∀ σ τ, (∀ l ∈ A, lit σ l = true) → (∀ l ∈ B, lit τ l = true) → ∀ v, In n V v → In n W v → σ v = τ v) :
    Lower cs n O (V ||| W) (K ||| K') (A ++ B) (a * b) := by
  obtain ⟨L, e, hp, h⟩ := h
  obtain ⟨L', e', hp', h'⟩ := h'
  have left (σ τ : Assignment) (v) (hv : In n V v) : In n (V ||| W) v ∧ mix V σ τ v = σ v :=
    ⟨in_or.mpr (.inl hv), mix_in hv⟩
  have right (σ τ : Assignment) (hσ : σ ∈ L) (hτ : τ ∈ L') (v) (hv : In n W v) : In n (V ||| W) v ∧ mix V σ τ v = τ v := by
    refine ⟨in_or.mpr (.inr hv), ?_⟩
    cases e : V.testBit v
    · exact mix_out e
    · rw [mix_in (n := n) ⟨hv.1, hv.2.1, e⟩]
      exact hc σ τ (fun l hl => ((h σ hσ).2 l hl).2) (fun l hl => ((h' τ hτ).2 l hl).2) v ⟨hv.1, hv.2.1, e⟩ hv
  refine ⟨L.flatMap fun σ => L'.map (mix V σ), by rw [length_product, e, e'], ?_, ?_⟩
  · refine pairwise_product_mem (S := fun σ τ => ¬ Agree n (V &&& O) σ τ) (T := fun σ τ => ¬ Agree n (W &&& O) σ τ) _ hp' hp ?_ ?_
    · intro x _ x' _ y _ y' _ hn ha
      exact hn fun v hv => by
        obtain ⟨hv, hO⟩ := in_and.mp hv
        have := ha v (in_and.mpr ⟨(left x y v hv).1, hO⟩)
        rwa [(left x y v hv).2, (left x' y' v hv).2] at this
    · intro x hx y hy y' hy' hn ha
      exact hn fun v hv => by
        obtain ⟨hv, hO⟩ := in_and.mp hv
        have := ha v (in_and.mpr ⟨(right x y hx hy v hv).1, hO⟩)
        rwa [(right x y hx hy v hv).2, (right x y' hx hy' v hv).2] at this
  · intro τ hτ
    obtain ⟨σ, hσ, hτ⟩ := List.mem_flatMap.mp hτ
    obtain ⟨σ', hσ', rfl⟩ := List.mem_map.mp hτ
    refine ⟨((h σ hσ).1.keep (left σ σ')).or ((h' σ' hσ').1.keep (right σ σ' hσ hσ')), fun m hm => ?_⟩
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨h1, h2⟩ := (h σ hσ).2 m hm
      obtain ⟨h3, h4⟩ := left σ σ' _ h1
      exact ⟨h3, by rw [lit_agree h4, h2]⟩
    · obtain ⟨h1, h2⟩ := (h' σ' hσ').2 m hm
      obtain ⟨h3, h4⟩ := right σ σ' hσ hσ' _ h1
      exact ⟨h3, by rw [lit_agree h4, h2]⟩

end Cert.Tables
