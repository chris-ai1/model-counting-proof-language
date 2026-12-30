import ProofKit.CountMath
/-
The parts of a search, as mathematics. A part has a set `V` of variables, and two bounds for its number `k`:
`Upper`: `k` assignments are enough to cover, on `V`, all that satisfy `Q`. `Lower`: `k` assignments, different on `V`, make some
clauses true with variables of `V` only. Nothing here is about the language or the library.
-/
namespace Cert.Parts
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

/-! Sets of variables, as numbers -/

def In (n V v : Nat) : Prop := 1 ≤ v ∧ v ≤ n ∧ V.testBit v = true

theorem in_or {n V W v : Nat} : In n (V ||| W) v ↔ In n V v ∨ In n W v := by
  simp only [In, Nat.testBit_or, Bool.or_eq_true]
  constructor
  · rintro ⟨a, b, c | c⟩
    · exact .inl ⟨a, b, c⟩
    · exact .inr ⟨a, b, c⟩
  · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
    · exact ⟨a, b, .inl c⟩
    · exact ⟨a, b, .inr c⟩

theorem in_bit {n v w : Nat} (h1 : 1 ≤ v) (h2 : v ≤ n) : In n (2 ^ v) w ↔ w = v := by
  simp only [In, Nat.testBit_two_pow, decide_eq_true_eq]
  constructor
  · rintro ⟨-, -, e⟩; exact e.symm
  · rintro rfl; exact ⟨h1, h2, rfl⟩

theorem in_apart {n V W v : Nat} (h : V &&& W = 0) (h1 : In n V v) (h2 : In n W v) : False := by
  have := congrArg (·.testBit v) h
  simp [Nat.testBit_and, h1.2.2, h2.2.2] at this

def Agree (n V : Nat) (σ τ : Assignment) : Prop := ∀ v, In n V v → σ v = τ v

/-- `σ` on `V`, `τ` elsewhere -/
def mix (V : Nat) (σ τ : Assignment) : Assignment := fun v => if V.testBit v then σ v else τ v

theorem mix_in {n V v} {σ τ : Assignment} (h : In n V v) : mix V σ τ v = σ v := by simp [mix, h.2.2]
theorem mix_out {V v : Nat} {σ τ : Assignment} (h : V.testBit v = false) : mix V σ τ v = τ v := by simp [mix, h]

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

/-! The bounds -/

def Upper (n V : Nat) (Q : Assignment → Prop) (k : Nat) : Prop :=
  ∃ L : List Assignment, L.length = k ∧ ∀ σ, Q σ → ∃ τ ∈ L, Agree n V σ τ

/-- The clauses in the set `K` are true because of variables in `V`. -/
def Settled (cs : List (List Int)) (n V K : Nat) (τ : Assignment) : Prop :=
  ∀ i c, cs[i]? = some c → K.testBit i = true → ∃ l ∈ c, In n V l.natAbs ∧ lit τ l = true

/-- `A`: literals that are true in all of them. -/
def Lower (cs : List (List Int)) (n V K : Nat) (A : List Int) (k : Nat) : Prop :=
  ∃ L : List Assignment, L.length = k ∧ L.Pairwise (fun σ τ => ¬ Agree n V σ τ) ∧
    ∀ τ ∈ L, Settled cs n V K τ ∧ ∀ l ∈ A, In n V l.natAbs ∧ lit τ l = true

theorem Upper.weaken {n V Q Q' k} (h : Upper n V Q k) (hq : ∀ σ, Q' σ → Q σ) : Upper n V Q' k := by
  obtain ⟨L, e, h⟩ := h
  exact ⟨L, e, fun σ hσ => h σ (hq σ hσ)⟩

theorem Upper.never {n V Q} (h : ∀ σ, ¬ Q σ) : Upper n V Q 0 := ⟨[], rfl, fun σ hσ => absurd hσ (h σ)⟩
theorem upper_none (n : Nat) (Q) : Upper n 0 Q 1 :=
  ⟨[fun _ => false], rfl, fun _ _ => ⟨_, List.mem_cons_self, fun v h => by simp [In] at h⟩⟩
theorem lower_none (cs n) : Lower cs n 0 0 [] 1 := by
  refine ⟨[fun _ => false], rfl, by simp, fun τ _ => ⟨fun i c _ h => ?_, by simp⟩⟩
  simp at h

/-- A literal that is true in all that `Q` allows. -/
theorem Upper.lit {n V Q k} {l : Int} (h : Upper n V Q k) (h0 : l ≠ 0) (hn : l.natAbs ≤ n) (hq : ∀ σ, Q σ → lit σ l = true) :
    Upper n (V ||| 2 ^ l.natAbs) Q k := by
  obtain ⟨L, e, h⟩ := h
  refine ⟨L.map (fix · l), by simp [e], fun σ hσ => ?_⟩
  obtain ⟨τ, hτ, ha⟩ := h σ hσ
  refine ⟨_, List.mem_map.mpr ⟨τ, hτ, rfl⟩, fun v hv => ?_⟩
  by_cases e : v = l.natAbs
  · subst e; rw [fix_true h0 (hq σ hσ)]; simp [fix, upd]
  · rw [fix_other e]
    rcases in_or.mp hv with hv | hv
    · exact ha v hv
    · exact absurd ((in_bit (by omega) hn).mp hv) e

/-- A variable without a constraint. -/
theorem Upper.free {n V Q k} {v : Nat} (h : Upper n V Q k) (h1 : 1 ≤ v) (hn : v ≤ n) : Upper n (V ||| 2 ^ v) Q (2 * k) := by
  obtain ⟨L, e, h⟩ := h
  refine ⟨L.map (upd · v false) ++ L.map (upd · v true), by simp [e]; omega, fun σ hσ => ?_⟩
  obtain ⟨τ, hτ, ha⟩ := h σ hσ
  refine ⟨upd τ v (σ v), ?_, fun w hw => ?_⟩
  · cases σ v
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨τ, hτ, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨τ, hτ, rfl⟩)
  · by_cases e : w = v
    · simp [upd, e]
    · simp only [upd, e, ite_false]
      rcases in_or.mp hw with hw | hw
      · exact ha w hw
      · exact absurd ((in_bit h1 hn).mp hw) e

theorem Upper.split {n V Q Q' R a b} (h : Upper n V Q a) (h' : Upper n V Q' b) (hr : ∀ σ, R σ → Q σ ∨ Q' σ) :
    Upper n V R (a + b) := by
  obtain ⟨L, e, h⟩ := h
  obtain ⟨L', e', h'⟩ := h'
  refine ⟨L ++ L', by simp [e, e'], fun σ hσ => ?_⟩
  rcases hr σ hσ with hq | hq
  · obtain ⟨τ, m, a⟩ := h σ hq; exact ⟨τ, List.mem_append_left _ m, a⟩
  · obtain ⟨τ, m, a⟩ := h' σ hq; exact ⟨τ, List.mem_append_right _ m, a⟩

theorem length_product {α β γ} (f : α → β → γ) (ys : List β) : ∀ xs : List α,
    (xs.flatMap fun x => ys.map (f x)).length = xs.length * ys.length
  | [] => by simp
  | x :: xs => by simp [length_product f ys xs, Nat.succ_mul, Nat.add_comm]

theorem Upper.both {n V W Q R a b} (h : Upper n V Q a) (h' : Upper n W R b) (d : V &&& W = 0) :
    Upper n (V ||| W) (fun σ => Q σ ∧ R σ) (a * b) := by
  obtain ⟨L, e, h⟩ := h
  obtain ⟨L', e', h'⟩ := h'
  refine ⟨L.flatMap fun σ => L'.map (mix V σ), by rw [length_product, e, e'], fun σ hσ => ?_⟩
  obtain ⟨τ, m, ha⟩ := h σ hσ.1
  obtain ⟨τ', m', ha'⟩ := h' σ hσ.2
  refine ⟨mix V τ τ', List.mem_flatMap.mpr ⟨τ, m, List.mem_map.mpr ⟨τ', m', rfl⟩⟩, fun v hv => ?_⟩
  rcases in_or.mp hv with hv | hv
  · rw [mix_in hv]; exact ha v hv
  · have : V.testBit v = false := by
      cases e : V.testBit v
      · rfl
      · exact (in_apart d ⟨hv.1, hv.2.1, e⟩ hv).elim
    rw [mix_out this]; exact ha' v hv

/-! From below -/

theorem Settled.keep {cs n V V' K τ τ'} (h : Settled cs n V K τ) (hv : ∀ v, In n V v → In n V' v ∧ τ' v = τ v) :
    Settled cs n V' K τ' := by
  intro i c hc hi
  obtain ⟨l, hl, h1, h2⟩ := h i c hc hi
  obtain ⟨h3, h4⟩ := hv _ h1
  exact ⟨l, hl, h3, by rw [lit_agree h4, h2]⟩

theorem Settled.or {cs n V K K' τ} (h : Settled cs n V K τ) (h' : Settled cs n V K' τ) : Settled cs n V (K ||| K') τ := by
  intro i c hc hi
  rw [Nat.testBit_or, Bool.or_eq_true] at hi
  exact hi.elim (h i c hc) (h' i c hc)

/-- `K'`: clauses with the literal `l`. -/
theorem Lower.lit {cs n V K A k K'} {l : Int} (h : Lower cs n V K A k) (h0 : l ≠ 0) (hn : l.natAbs ≤ n)
    (d : V &&& 2 ^ l.natAbs = 0) (hk : ∀ i c, cs[i]? = some c → K'.testBit i = true → l ∈ c) :
    Lower cs n (V ||| 2 ^ l.natAbs) (K ||| K') (l :: A) k := by
  obtain ⟨L, e, hp, h⟩ := h
  have hb : In n (2 ^ l.natAbs) l.natAbs := (in_bit (by omega) hn).mpr rfl
  have keep (τ : Assignment) (v) (hv : In n V v) : In n (V ||| 2 ^ l.natAbs) v ∧ fix τ l v = τ v := by
    refine ⟨in_or.mpr (.inl hv), fix_other fun e => ?_⟩
    subst e; exact in_apart d hv hb
  refine ⟨L.map (fix · l), by simp [e], ?_, ?_⟩
  · rw [List.pairwise_map]
    refine hp.imp fun {σ τ} hn ha => hn fun v hv => ?_
    have := ha v (keep σ v hv).1
    rwa [(keep σ v hv).2, (keep τ v hv).2] at this
  · intro τ' hτ'
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτ'
    obtain ⟨hs, hA⟩ := h τ hτ
    refine ⟨(hs.keep (keep τ)).or fun i c hc hi => ⟨l, hk i c hc hi, in_or.mpr (.inr hb), fix_same τ h0⟩, ?_⟩
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨in_or.mpr (.inr hb), fix_same τ h0⟩
    · obtain ⟨h1, h2⟩ := hA m hm
      obtain ⟨h3, h4⟩ := keep τ _ h1
      exact ⟨h3, by rw [lit_agree h4, h2]⟩

theorem Lower.free {cs n V K A k} {v : Nat} (h : Lower cs n V K A k) (h1 : 1 ≤ v) (hn : v ≤ n) (d : V &&& 2 ^ v = 0) :
    Lower cs n (V ||| 2 ^ v) K A (2 * k) := by
  obtain ⟨L, e, hp, h⟩ := h
  have hb : In n (2 ^ v) v := (in_bit h1 hn).mpr rfl
  have keep (b : Bool) (τ : Assignment) (w) (hw : In n V w) : In n (V ||| 2 ^ v) w ∧ upd τ v b w = τ w := by
    refine ⟨in_or.mpr (.inl hw), ?_⟩
    have : w ≠ v := fun e => by subst e; exact in_apart d hw hb
    simp [upd, this]
  have one (b : Bool) : (L.map (upd · v b)).Pairwise (fun σ τ => ¬ Agree n (V ||| 2 ^ v) σ τ) := by
    rw [List.pairwise_map]
    refine hp.imp fun {σ τ} hn ha => hn fun w hw => ?_
    have := ha w (keep b σ w hw).1
    rwa [(keep b σ w hw).2, (keep b τ w hw).2] at this
  refine ⟨L.map (upd · v false) ++ L.map (upd · v true), by simp [e]; omega, ?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨one false, one true, ?_⟩
    intro σ hσ τ hτ ha
    obtain ⟨σ', -, rfl⟩ := List.mem_map.mp hσ
    obtain ⟨τ', -, rfl⟩ := List.mem_map.mp hτ
    have := ha v (in_or.mpr (.inr hb))
    simp [upd] at this
  · have all (b : Bool) : ∀ τ ∈ L.map (upd · v b), Settled cs n (V ||| 2 ^ v) K τ ∧
        ∀ l ∈ A, In n (V ||| 2 ^ v) l.natAbs ∧ Parts.lit τ l = true := by
      intro τ' hτ'
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτ'
      obtain ⟨hs, hA⟩ := h τ hτ
      refine ⟨hs.keep (keep b τ), fun m hm => ?_⟩
      obtain ⟨h1, h2⟩ := hA m hm
      obtain ⟨h3, h4⟩ := keep b τ _ h1
      exact ⟨h3, by rw [lit_agree h4, h2]⟩
    intro τ hτ
    exact (List.mem_append.mp hτ).elim (all false τ) (all true τ)

theorem Lower.split {cs n V K K' A B a b} {l : Int} (h : Lower cs n V K A a) (h' : Lower cs n V K' B b) (h0 : l ≠ 0)
    (hA : l ∈ A) (hB : -l ∈ B) : Lower cs n V (K &&& K') [] (a + b) := by
  obtain ⟨L, e, hp, h⟩ := h
  obtain ⟨L', e', hp', h'⟩ := h'
  refine ⟨L ++ L', by simp [e, e'], ?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨hp, hp', fun σ hσ τ hτ ha => ?_⟩
    obtain ⟨h1, h2⟩ := (h σ hσ).2 l hA
    have h3 := ((h' τ hτ).2 _ hB).2
    rw [lit_neg h0, ← lit_agree (ha _ h1), h2] at h3
    cases h3
  · intro τ hτ
    refine ⟨fun i c hc hi => ?_, by simp⟩
    rw [Nat.testBit_and, Bool.and_eq_true] at hi
    rcases List.mem_append.mp hτ with hτ | hτ
    · exact (h τ hτ).1 i c hc hi.1
    · exact (h' τ hτ).1 i c hc hi.2

theorem Lower.forget {cs n V K A k} (h : Lower cs n V K A k) : Lower cs n V K [] k := by
  obtain ⟨L, e, hp, h⟩ := h
  exact ⟨L, e, hp, fun τ hτ => ⟨(h τ hτ).1, by simp⟩⟩

theorem pairwise_product {α β γ} {R : γ → γ → Prop} {S : α → α → Prop} {T : β → β → Prop} (f : α → β → γ) {ys : List β}
    (h1 : ∀ x x' y y', S x x' → R (f x y) (f x' y')) (h2 : ∀ x y y', T y y' → R (f x y) (f x y')) (hy : ys.Pairwise T) :
    ∀ {xs : List α}, xs.Pairwise S → (xs.flatMap fun x => ys.map (f x)).Pairwise R
  | [], _ => by simp
  | x :: xs, h => by
    obtain ⟨hx, h⟩ := List.pairwise_cons.mp h
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨?_, pairwise_product f h1 h2 hy h, ?_⟩
    · rw [List.pairwise_map]; exact hy.imp (h2 x _ _)
    · intro a ha b hb
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp ha
      obtain ⟨x', hx', hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨y', -, rfl⟩ := List.mem_map.mp hb
      exact h1 _ _ _ _ (hx x' hx')

theorem Lower.both {cs n V W K K' a b} (h : Lower cs n V K [] a) (h' : Lower cs n W K' [] b) (d : V &&& W = 0) :
    Lower cs n (V ||| W) (K ||| K') [] (a * b) := by
  obtain ⟨L, e, hp, h⟩ := h
  obtain ⟨L', e', hp', h'⟩ := h'
  have left (σ τ : Assignment) (v) (hv : In n V v) : In n (V ||| W) v ∧ mix V σ τ v = σ v :=
    ⟨in_or.mpr (.inl hv), mix_in hv⟩
  have right (σ τ : Assignment) (v) (hv : In n W v) : In n (V ||| W) v ∧ mix V σ τ v = τ v := by
    refine ⟨in_or.mpr (.inr hv), mix_out ?_⟩
    cases e : V.testBit v
    · rfl
    · exact (in_apart d ⟨hv.1, hv.2.1, e⟩ hv).elim
  refine ⟨L.flatMap fun σ => L'.map (mix V σ), by rw [length_product, e, e'], ?_, ?_⟩
  · refine pairwise_product (S := fun σ τ => ¬ Agree n V σ τ) (T := fun σ τ => ¬ Agree n W σ τ) _ ?_ ?_ hp' hp
    · intro x x' y y' hn ha
      exact hn fun v hv => by
        have := ha v (left x y v hv).1
        rwa [(left x y v hv).2, (left x' y' v hv).2] at this
    · intro x y y' hn ha
      exact hn fun v hv => by
        have := ha v (right x y v hv).1
        rwa [(right x y v hv).2, (right x y' v hv).2] at this
  · intro τ hτ
    obtain ⟨σ, hσ, hτ⟩ := List.mem_flatMap.mp hτ
    obtain ⟨σ', hσ', rfl⟩ := List.mem_map.mp hτ
    exact ⟨((h σ hσ).1.keep (left σ σ')).or ((h' σ' hσ').1.keep (right σ σ')), by simp⟩

/-! A part of `cs` -/

structure PartOk (cs : List (List Int)) (n V : Nat) (outer : List Int) (K k : Nat) : Prop where
  upper : Upper n V (fun σ => cnf σ cs = true ∧ clause σ outer = false) k
  lower : Lower cs n V K [] k

end Cert.Parts
