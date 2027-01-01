import Weights.Proof.Sums
/-
The components of a weighted search, as mathematics. `components.lib` has two bounds for the count of a component. Here there is
a set `W` of ways to set the shown variables of the component, between the two: it has all ways that are part of what `Q` allows,
and each of its ways makes some clauses true with variables of the component only. The number of the component is the sum of the
weights of the ways in `W`. Each step of the search gives a new such set.
-/
namespace Cert.Weights
open Cert Cert.Cnf Cert.Components

set_option linter.unusedSimpArgs false

/-- The sum of the weights of the ways in `W` to set the variables in `P`. -/
def total (n P : Nat) (w : Nat → Bool → Num) (W : Assignment → Bool) : Num :=
  sumOn n P (fun σ => if W σ = true then wt w P n σ else 0) (fun _ => false)

/-- `W` is between the bounds. `S`: the shown variables, `V`: those of the component, `K`: clauses that are true in each way
because of `V` alone, `A`: literals that are true in each way. -/
structure Ways (cs : List (List Int)) (n S V : Nat) (Q : Assignment → Prop) (K : Nat) (A : List Int) (W : Assignment → Bool) : Prop where
  dep : ∀ σ τ, Agree n (V &&& S) σ τ → W σ = W τ
  cover : ∀ σ, Q σ → W σ = true
  settled : ∀ σ, W σ = true → ∃ τ, Agree n (V &&& S) σ τ ∧ Settled cs n V K τ ∧ ∀ l ∈ A, In n V l.natAbs ∧ lit τ l = true

theorem total_set {n P P' : Nat} (w : Nat → Bool → Num) (W : Assignment → Bool)
    (h : ∀ v, 1 ≤ v → v ≤ n → P.testBit v = P'.testBit v) : total n P w W = total n P' w W := by
  unfold total
  rw [sumOn_set _ h]
  exact sumOn_congr (fun σ => by rw [wt_set h]) _

theorem total_congr {n P : Nat} (w : Nat → Bool → Num) {W W' : Assignment → Bool} (h : ∀ σ, W σ = W' σ) :
    total n P w W = total n P w W' := by rw [show W = W' from funext h]

theorem ite_mul (b : Bool) (x c : Num) : (if b = true then x else 0) * c = if b = true then x * c else 0 := by
  cases b
  · exact zero_mul c
  · rfl

/-- The bits of `(V ||| 2 ^ v) &&& S`. -/
theorem bit_part {V S v i : Nat} : ((V ||| 2 ^ v) &&& S).testBit i = (((V &&& S) ||| (if S.testBit v then 2 ^ v else 0)).testBit i) := by
  by_cases e : i = v
  · subst e
    cases h : S.testBit i <;> simp [Nat.testBit_and, Nat.testBit_or, h]
  · cases h : S.testBit v <;> simp [Nat.testBit_and, bit_insert e, Nat.testBit_or, h, Nat.testBit_two_pow, fun e' : v = i => e e'.symm]

theorem agree_sub {n P P' : Nat} {σ τ : Assignment} (h : Agree n P' σ τ) (hs : ∀ v, In n P v → In n P' v) : Agree n P σ τ :=
  fun v hv => h v (hs v hv)

theorem in_part_left {n V S v x : Nat} (h : In n (V &&& S) x) : In n ((V ||| 2 ^ v) &&& S) x :=
  in_and.mpr ⟨in_or.mpr (.inl (in_and.mp h).1), (in_and.mp h).2⟩

theorem Ways.weaken {cs n S V Q Q' K A W} (h : Ways cs n S V Q K A W) (hq : ∀ σ, Q' σ → Q σ) : Ways cs n S V Q' K A W :=
  ⟨h.dep, fun σ hσ => h.cover σ (hq σ hσ), h.settled⟩

theorem Ways.sub {cs n S V Q K A B W} (h : Ways cs n S V Q K A W) (hs : ∀ l ∈ B, l ∈ A) : Ways cs n S V Q K B W :=
  ⟨h.dep, h.cover, fun σ hσ => by
    obtain ⟨τ, h1, h2, h3⟩ := h.settled σ hσ
    exact ⟨τ, h1, h2, fun l hl => h3 l (hs l hl)⟩⟩

/-- The component without variables -/
theorem ways_none (cs n S Q) : Ways cs n S 0 Q 0 [] (fun _ => true) :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun σ _ => ⟨σ, fun _ _ => rfl, fun i c _ h => by simp at h, by simp⟩⟩

theorem total_none (n S : Nat) (w : Nat → Bool → Num) : total n (0 &&& S) w (fun _ => true) = 1 := by
  have h : ∀ v, 1 ≤ v → v ≤ n → (0 &&& S).testBit v = false := fun v _ _ => by simp
  unfold total
  rw [sumOn_none _ h]
  simp only [ite_true]
  exact wt_none h _

/-- A literal of a new variable. If the variable is shown, the literal has to be true in all that `Q` allows. `K'`: clauses
with the literal. -/
theorem Ways.lit {cs n S V Q K A W K'} {l : Int} (h : Ways cs n S V Q K A W) (h0 : l ≠ 0) (hn : l.natAbs ≤ n)
    (d : V &&& 2 ^ l.natAbs = 0) (hk : ∀ i c, cs[i]? = some c → K'.testBit i = true → l ∈ c)
    (hq : S.testBit l.natAbs = true → ∀ σ, Q σ → lit σ l = true) :
    Ways cs n S (V ||| 2 ^ l.natAbs) Q (K ||| K') (l :: A) (fun σ => W σ && (!S.testBit l.natAbs || lit σ l)) := by
  have hb : In n (2 ^ l.natAbs) l.natAbs := (in_bit (by omega) hn).mpr rfl
  have keep (τ : Assignment) (v) (hv : In n V v) : In n (V ||| 2 ^ l.natAbs) v ∧ fix τ l v = τ v := by
    refine ⟨in_or.mpr (.inl hv), fix_other fun e => ?_⟩
    subst e; exact in_apart d hv hb
  refine ⟨fun σ τ ha => ?_, fun σ hσ => ?_, fun σ hσ => ?_⟩
  · rw [h.dep σ τ (agree_sub ha fun _ => in_part_left)]
    cases hS : S.testBit l.natAbs
    · rfl
    · rw [lit_agree (ha _ (in_and.mpr ⟨in_or.mpr (.inr hb), hS⟩))]
  · rw [h.cover σ hσ]
    cases hS : S.testBit l.natAbs
    · rfl
    · simp [hq hS σ hσ]
  · obtain ⟨hW, hl⟩ := (Bool.and_eq_true _ _).mp hσ
    obtain ⟨τ, ha, hs, hA⟩ := h.settled σ hW
    refine ⟨fix τ l, fun v hv => ?_, (hs.keep (keep τ)).or fun i c hc hi => ⟨l, hk i c hc hi, in_or.mpr (.inr hb), fix_same τ h0⟩,
      fun m hm => ?_⟩
    · obtain ⟨hv, hS⟩ := in_and.mp hv
      rcases in_or.mp hv with hv | hv
      · rw [(keep τ v hv).2]; exact ha v (in_and.mpr ⟨hv, hS⟩)
      · have e := (in_bit (by omega) hn).mp hv
        subst e
        rw [hS] at hl
        simp only [Bool.not_true, Bool.false_or] at hl
        rw [fix_true h0 hl]; simp [fix, upd]
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨in_or.mpr (.inr hb), fix_same τ h0⟩
      · obtain ⟨h1, h2⟩ := hA m hm
        obtain ⟨h3, h4⟩ := keep τ _ h1
        exact ⟨h3, by rw [lit_agree h4, h2]⟩

/-- A way does not change if a variable outside of `P` does. -/
theorem agree_upd {n P v : Nat} (hP : P.testBit v = false) (τ : Assignment) (b : Bool) : Agree n P (upd τ v b) τ := fun x hx => by
  have : x ≠ v := fun e => by subst e; rw [hx.2.2] at hP; cases hP
  simp [upd, this]

theorem wt_upd {w : Nat → Bool → Num} {P v : Nat} (hP : P.testBit v = false) (n : Nat) (τ : Assignment) (b : Bool) :
    wt w P n (upd τ v b) = wt w P n τ :=
  wt_agree fun x _ _ hx => by
    have : x ≠ v := fun e => by subst e; rw [hx] at hP; cases hP
    simp [upd, this]

theorem lit_upd (τ : Assignment) {l : Int} (h0 : l ≠ 0) (b : Bool) : lit (upd τ l.natAbs b) l = (b == decide (0 < l)) := by
  unfold lit upd
  by_cases h : l < 0
  · rw [ite_eq_left h, ite_eq_left rfl, decide_eq_false (by omega)]; cases b <;> rfl
  · rw [ite_eq_right h, ite_eq_left rfl, decide_eq_true (by omega)]; cases b <;> rfl

/-- What a literal of a shown variable does to the sum: times its weight. -/
theorem total_lit {n P : Nat} (w : Nat → Bool → Num) {W : Assignment → Bool} {l : Int} (h0 : l ≠ 0) (hn : l.natAbs ≤ n)
    (hP : P.testBit l.natAbs = false) (dep : ∀ σ τ, Agree n P σ τ → W σ = W τ) :
    total n (P ||| 2 ^ l.natAbs) w (fun σ => W σ && lit σ l) = total n P w W * w l.natAbs (decide (0 < l)) := by
  unfold total
  rw [sumOn_insert (by omega) hP hn, mul_comm, ← sumOn_scale]
  refine sumOn_congr (fun τ => ?_) _
  simp only [wt_insert (w := w) (by omega : 1 ≤ l.natAbs) hP hn, wt_upd hP, dep _ _ (agree_upd hP τ _), lit_upd τ h0]
  have e : ∀ b, upd τ l.natAbs b l.natAbs = b := fun b => by simp [upd]
  rw [e, e, mul_comm (w _ _)]
  cases W τ
  · simp only [Bool.false_and, Bool.false_eq_true, ite_false]; exact (zero_add 0).trans (zero_mul _).symm
  · by_cases h : 0 < l
    · simp only [decide_eq_true h, Bool.true_and, ite_true]
      rw [show (false == true) = false from rfl, show (true == true) = true from rfl]
      simp only [Bool.false_eq_true, ite_false, ite_true]
      exact zero_add _
    · simp only [decide_eq_false h, Bool.true_and, ite_true]
      rw [show (false == false) = true from rfl, show (true == false) = false from rfl]
      simp only [Bool.false_eq_true, ite_false, ite_true]
      exact add_zero _

/-- A variable without a constraint -/
theorem Ways.free {cs n S V Q K A W} {v : Nat} (h : Ways cs n S V Q K A W) (h1 : 1 ≤ v) (hn : v ≤ n) (d : V &&& 2 ^ v = 0) :
    Ways cs n S (V ||| 2 ^ v) Q K A W := by
  have hb : In n (2 ^ v) v := (in_bit h1 hn).mpr rfl
  refine ⟨fun σ τ ha => h.dep σ τ (agree_sub ha fun _ => in_part_left), h.cover, fun σ hσ => ?_⟩
  obtain ⟨τ, ha, hs, hA⟩ := h.settled σ hσ
  have keep (w) (hw : In n V w) : In n (V ||| 2 ^ v) w ∧ upd τ v (σ v) w = τ w := by
    refine ⟨in_or.mpr (.inl hw), ?_⟩
    have : w ≠ v := fun e => by subst e; exact in_apart d hw hb
    simp [upd, this]
  refine ⟨upd τ v (σ v), fun x hx => ?_, hs.keep keep, fun m hm => ?_⟩
  · obtain ⟨hx, hS⟩ := in_and.mp hx
    rcases in_or.mp hx with hx | hx
    · rw [(keep x hx).2]; exact ha x (in_and.mpr ⟨hx, hS⟩)
    · rw [(in_bit h1 hn).mp hx]; simp [upd]
  · obtain ⟨h2, h3⟩ := hA m hm
    obtain ⟨h4, h5⟩ := keep _ h2
    exact ⟨h4, by rw [lit_agree h5, h3]⟩

/-- What a free shown variable does to the sum: times the sum of its two weights. -/
theorem total_free {n P v : Nat} (w : Nat → Bool → Num) {W : Assignment → Bool} (h1 : 1 ≤ v) (hn : v ≤ n)
    (hP : P.testBit v = false) (dep : ∀ σ τ, Agree n P σ τ → W σ = W τ) :
    total n (P ||| 2 ^ v) w W = total n P w W * (w v true + w v false) := by
  unfold total
  rw [sumOn_insert h1 hP hn, mul_comm, ← sumOn_scale]
  refine sumOn_congr (fun τ => ?_) _
  simp only [wt_insert (w := w) h1 hP hn, wt_upd hP, dep _ _ (agree_upd hP τ _)]
  have e : ∀ b, upd τ v b v = b := fun b => by simp [upd]
  rw [e, e]
  cases W τ
  · simp only [Bool.false_eq_true, ite_false]; exact (zero_add 0).trans (mul_zero _).symm
  · simp only [ite_true]
    rw [mul_comm (w v true + w v false), mul_add]; ac_rfl

/-- A decision on a shown variable: the two sides have no common way, so the sums add. -/
theorem Ways.split {cs n S V Q1 Q2 R K1 K2 A1 A2 W1 W2} {l : Int} (h1 : Ways cs n S V Q1 K1 A1 W1) (h2 : Ways cs n S V Q2 K2 A2 W2)
    (h0 : l ≠ 0) (hA : l ∈ A1) (hB : -l ∈ A2) (hS : S.testBit l.natAbs = true) (hr : ∀ σ, R σ → Q1 σ ∨ Q2 σ) (w : Nat → Bool → Num) :
    Ways cs n S V R (K1 &&& K2) [] (fun σ => W1 σ || W2 σ) ∧
      total n (V &&& S) w (fun σ => W1 σ || W2 σ) = total n (V &&& S) w W1 + total n (V &&& S) w W2 := by
  have apart (σ) (a : W1 σ = true) (b : W2 σ = true) : False := by
    obtain ⟨τ1, a1, -, a3⟩ := h1.settled σ a
    obtain ⟨τ2, b1, -, b3⟩ := h2.settled σ b
    obtain ⟨i1, t1⟩ := a3 l hA
    have t2 := (b3 _ hB).2
    have hin : In n (V &&& S) l.natAbs := in_and.mpr ⟨i1, hS⟩
    rw [lit_neg h0, ← lit_agree (b1 _ hin), lit_agree (a1 _ hin), t1] at t2
    cases t2
  constructor
  · refine ⟨fun σ τ ha => by rw [h1.dep σ τ ha, h2.dep σ τ ha], fun σ hσ => ?_, fun σ hσ => ?_⟩
    · rcases hr σ hσ with hq | hq
      · rw [h1.cover σ hq]; rfl
      · rw [h2.cover σ hq, Bool.or_true]
    · rcases (Bool.or_eq_true _ _).mp hσ with hw | hw
      · obtain ⟨τ, a1, a2, -⟩ := h1.settled σ hw
        refine ⟨τ, a1, fun i c hc hi => ?_, by simp⟩
        rw [Nat.testBit_and, Bool.and_eq_true] at hi
        exact a2 i c hc hi.1
      · obtain ⟨τ, a1, a2, -⟩ := h2.settled σ hw
        refine ⟨τ, a1, fun i c hc hi => ?_, by simp⟩
        rw [Nat.testBit_and, Bool.and_eq_true] at hi
        exact a2 i c hc hi.2
  · unfold total
    rw [← sumOn_add]
    refine sumOn_congr (fun σ => ?_) _
    cases a : W1 σ <;> cases b : W2 σ
    · simp only [a, b, Bool.or_self, Bool.false_eq_true, ite_false]; exact (zero_add 0).symm
    · simp only [a, b, Bool.false_or, ite_true, Bool.false_eq_true, ite_false]; exact (zero_add _).symm
    · simp only [a, b, Bool.or_false, ite_true, Bool.false_eq_true, ite_false]; exact (add_zero _).symm
    · exact (apart σ a b).elim

theorem bit_union {V V' S i : Nat} : ((V ||| V') &&& S).testBit i = ((V &&& S) ||| (V' &&& S)).testBit i := by
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases V.testBit i <;> cases V'.testBit i <;> cases S.testBit i <;> rfl

/-- Two components without a common variable: the sums multiply. -/
theorem Ways.both {cs n S V V' Q Q' K K' W1 W2} (h1 : Ways cs n S V Q K [] W1) (h2 : Ways cs n S V' Q' K' [] W2) (d : V &&& V' = 0)
    (w : Nat → Bool → Num) :
    Ways cs n S (V ||| V') (fun σ => Q σ ∧ Q' σ) (K ||| K') [] (fun σ => W1 σ && W2 σ) ∧
      total n ((V ||| V') &&& S) w (fun σ => W1 σ && W2 σ) = total n (V &&& S) w W1 * total n (V' &&& S) w W2 := by
  have sub1 (x) (hx : In n (V &&& S) x) : In n ((V ||| V') &&& S) x := in_and.mpr ⟨in_or.mpr (.inl (in_and.mp hx).1), (in_and.mp hx).2⟩
  have sub2 (x) (hx : In n (V' &&& S) x) : In n ((V ||| V') &&& S) x := in_and.mpr ⟨in_or.mpr (.inr (in_and.mp hx).1), (in_and.mp hx).2⟩
  have off {x} (hx : V'.testBit x = true) : V.testBit x = false := by
    have := congrArg (·.testBit x) d
    simp only [Nat.testBit_and, hx, Bool.and_true, Nat.zero_testBit] at this
    exact this
  constructor
  · refine ⟨fun σ τ ha => by rw [h1.dep σ τ (agree_sub ha sub1), h2.dep σ τ (agree_sub ha sub2)],
      fun σ hσ => by rw [h1.cover σ hσ.1, h2.cover σ hσ.2]; rfl, fun σ hσ => ?_⟩
    obtain ⟨a, b⟩ := (Bool.and_eq_true _ _).mp hσ
    obtain ⟨τ1, a1, a2, -⟩ := h1.settled σ a
    obtain ⟨τ2, b1, b2, -⟩ := h2.settled σ b
    have left (v) (hv : In n V v) : In n (V ||| V') v ∧ mix V τ1 τ2 v = τ1 v := ⟨in_or.mpr (.inl hv), mix_in hv⟩
    have right (v) (hv : In n V' v) : In n (V ||| V') v ∧ mix V τ1 τ2 v = τ2 v := ⟨in_or.mpr (.inr hv), mix_out (off hv.2.2)⟩
    refine ⟨mix V τ1 τ2, fun x hx => ?_, (a2.keep left).or (b2.keep right), by simp⟩
    obtain ⟨hx, hS⟩ := in_and.mp hx
    rcases in_or.mp hx with hx | hx
    · rw [(left x hx).2]; exact a1 x (in_and.mpr ⟨hx, hS⟩)
    · rw [(right x hx).2]; exact b1 x (in_and.mpr ⟨hx, hS⟩)
  · rw [total_set w _ (fun v _ _ => bit_union (V := V) (V' := V') (S := S) (i := v))]
    unfold total
    have offP {x} (hx : (V &&& S).testBit x = true) : (V' &&& S).testBit x = false := by
      rw [Nat.testBit_and, Bool.and_eq_true] at hx
      rw [Nat.testBit_and]
      cases e : V'.testBit x
      · rfl
      · rw [off e] at hx; cases hx.1
    have offQ {x} (hx : (V' &&& S).testBit x = true) : (V &&& S).testBit x = false := by
      rw [Nat.testBit_and, Bool.and_eq_true] at hx
      rw [Nat.testBit_and, off hx.1]; rfl
    rw [← sumOn_mul (fun v _ _ hv => ⟨offP hv, fun τ b => ?_⟩) (fun v _ _ hv τ b => ?_)]
    · refine sumOn_congr (fun σ => ?_) _
      rw [wt_or (fun v _ _ hv => offP hv)]
      cases a : W1 σ <;> cases b : W2 σ
      · simp only [a, b, Bool.and_self, Bool.false_eq_true, ite_false]; exact (zero_mul 0).symm
      · simp only [a, b, Bool.false_and, Bool.false_eq_true, ite_false, ite_true]; exact (zero_mul _).symm
      · simp only [a, b, Bool.and_false, Bool.false_eq_true, ite_false, ite_true]; exact (mul_zero _).symm
      · simp only [a, b, Bool.and_self, ite_true]
    · rw [h2.dep _ _ (agree_upd (offP hv) τ b), wt_upd (offP hv)]
    · rw [h1.dep _ _ (agree_upd (offQ hv) τ b), wt_upd (offQ hv)]

/-- At the root, the set has exactly the ways that are part of a model. -/
theorem Ways.root {cs n S V K W} (h : Ways cs n S V (fun σ => cnf σ cs = true ∧ clause σ [] = false) K [] W)
    (hV : ∀ v, 1 ≤ v → v ≤ n → V.testBit v = true)
    (hK : ∀ i c, cs[i]? = some c → K.testBit i = true ∨ ∀ σ, clause σ c = true) (σ : Assignment) :
    W σ = true ↔ ∃ τ, Agree n S σ τ ∧ cnf τ cs = true := by
  have full {v} (hv : In n S v) : In n (V &&& S) v := in_and.mpr ⟨⟨hv.1, hv.2.1, hV v hv.1 hv.2.1⟩, hv.2.2⟩
  constructor
  · intro hσ
    obtain ⟨τ, a1, a2, -⟩ := h.settled σ hσ
    refine ⟨τ, fun v hv => a1 v (full hv), List.all_eq_true.mpr fun c hm => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    rcases hK i _ (List.getElem?_eq_getElem hi) with hk | hk
    · obtain ⟨l, hl, -, e⟩ := a2 i _ (List.getElem?_eq_getElem hi) hk
      exact List.any_eq_true.mpr ⟨l, hl, e⟩
    · exact hk _
  · rintro ⟨τ, ha, hτ⟩
    rw [h.dep σ τ fun v hv => ha v ⟨hv.1, hv.2.1, (in_and.mp hv).2⟩]
    exact h.cover τ ⟨hτ, rfl⟩

/-! What a branch does to the sum -/

/-- The weight of a literal, if its variable is shown. -/
def sw (w : Nat → Bool → Num) (S : Nat) (l : Int) : Num := if S.testBit l.natAbs then w l.natAbs (decide (0 < l)) else 1

/-- The sum of both weights of a variable, if it is shown. -/
def ss (w : Nat → Bool → Num) (S : Nat) (v : Int) : Num := if S.testBit v.natAbs then w v.natAbs true + w v.natAbs false else 1

/-- The factor of a branch with these literals and free variables. -/
def fac (w : Nat → Bool → Num) (S : Nat) (lits free : List Int) : Num :=
  free.foldl (fun x v => x * ss w S v) (lits.foldl (fun x l => x * sw w S l) 1)

theorem Ways.lit_step {cs n S V Q K A W K'} {l : Int} (h : Ways cs n S V Q K A W) (h0 : l ≠ 0) (hn : l.natAbs ≤ n)
    (d : V &&& 2 ^ l.natAbs = 0) (hk : ∀ i c, cs[i]? = some c → K'.testBit i = true → l ∈ c)
    (hq : S.testBit l.natAbs = true → ∀ σ, Q σ → Cnf.lit σ l = true) (w : Nat → Bool → Num) :
    ∃ W', Ways cs n S (V ||| 2 ^ l.natAbs) Q (K ||| K') (l :: A) W' ∧
      total n ((V ||| 2 ^ l.natAbs) &&& S) w W' = total n (V &&& S) w W * sw w S l := by
  refine ⟨_, h.lit h0 hn d hk hq, ?_⟩
  unfold sw
  cases hS : S.testBit l.natAbs
  · rw [total_set w _ (P' := V &&& S) fun v _ _ => by rw [bit_part, hS]; simp]
    simp only [Bool.not_false, Bool.true_or, Bool.and_true, Bool.false_eq_true, ite_false]
    exact (mul_one _).symm
  · rw [total_set w _ (P' := (V &&& S) ||| 2 ^ l.natAbs) fun v _ _ => by rw [bit_part, hS]; rfl]
    simp only [Bool.not_true, Bool.false_or, ite_true]
    refine total_lit w h0 hn ?_ h.dep
    have := congrArg (·.testBit l.natAbs) d
    simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, Nat.zero_testBit] at this
    rw [Nat.testBit_and, this]; rfl

theorem Ways.free_step {cs n S V Q K A W} {v : Nat} (h : Ways cs n S V Q K A W) (h1 : 1 ≤ v) (hn : v ≤ n) (d : V &&& 2 ^ v = 0)
    (w : Nat → Bool → Num) : Ways cs n S (V ||| 2 ^ v) Q K A W ∧
      total n ((V ||| 2 ^ v) &&& S) w W = total n (V &&& S) w W * ss w S v := by
  refine ⟨h.free h1 hn d, ?_⟩
  unfold ss
  rw [Int.natAbs_natCast]
  cases hS : S.testBit v
  · rw [total_set w _ (P' := V &&& S) fun x _ _ => by rw [bit_part, hS]; simp]
    simp only [Bool.false_eq_true, ite_false]
    exact (mul_one _).symm
  · rw [total_set w _ (P' := (V &&& S) ||| 2 ^ v) fun x _ _ => by rw [bit_part, hS]; rfl]
    simp only [ite_true]
    refine total_free w h1 hn ?_ h.dep
    have := congrArg (·.testBit v) d
    simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, Nat.zero_testBit] at this
    rw [Nat.testBit_and, this]; rfl

/-! Both weights of one variable times `c` -/

theorem wt_scale {w w' : Nat → Bool → Num} {P x : Nat} {c : Num} (hx : P.testBit x = true) (hs : ∀ b, w' x b = w x b * c)
    (ho : ∀ u b, 1 ≤ u → u ≠ x → w' u b = w u b) (σ : Assignment) :
    ∀ k, (x ≤ k → 1 ≤ x → wt w' P k σ = wt w P k σ * c) ∧ (k < x → wt w' P k σ = wt w P k σ)
  | 0 => ⟨fun h h1 => by omega, fun _ => rfl⟩
  | k + 1 => by
    obtain ⟨a, b⟩ := wt_scale hx hs ho σ k
    by_cases e : k + 1 = x
    · subst e
      refine ⟨fun _ _ => ?_, fun h => by omega⟩
      show (if P.testBit (k + 1) = true then _ else _) = (if P.testBit (k + 1) = true then _ else _) * c
      rw [if_pos hx, if_pos hx, b (Nat.lt_succ_self k), hs, mul_assoc]
    · have same := ho (k + 1) (σ (k + 1)) (by omega) e
      constructor
      · intro h h1
        show (if P.testBit (k + 1) = true then _ else _) = (if P.testBit (k + 1) = true then _ else _) * c
        cases P.testBit (k + 1)
        · exact a (by omega) h1
        · simp only [ite_true]
          rw [a (by omega) h1, same]; ac_rfl
      · intro h
        show (if P.testBit (k + 1) = true then _ else _) = (if P.testBit (k + 1) = true then _ else _)
        rw [b (by omega), same]

theorem total_scale {w w' : Nat → Bool → Num} {n P x : Nat} {c : Num} (hx : P.testBit x = true) (h1 : 1 ≤ x) (hn : x ≤ n)
    (hs : ∀ b, w' x b = w x b * c) (ho : ∀ u b, 1 ≤ u → u ≠ x → w' u b = w u b) (W : Assignment → Bool) :
    total n P w' W = total n P w W * c := by
  unfold total
  rw [mul_comm, ← sumOn_scale]
  refine sumOn_congr (fun σ => ?_) _
  rw [(wt_scale hx hs ho σ n).1 hn h1]
  cases W σ
  · simp only [Bool.false_eq_true, ite_false]; exact (mul_zero c).symm
  · simp only [ite_true]; exact mul_comm _ _

end Cert.Weights
