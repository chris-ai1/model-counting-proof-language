import Arjun.Proof.Math
import Diagrams.Proof.Rel
/-
Blocked clauses and witness covers, as mathematics.
-/
namespace Cert.Cover
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Diagrams

/-! Blocked clauses -/

/-- The clauses of the set `A` are true. -/
def Holds (cs : List (List Int)) (A : Nat) (σ : Assignment) : Prop :=
  ∀ i c, cs[i]? = some c → A.testBit i = true → clause σ c = true

theorem lit_upd_ne {σ : Assignment} {l : Int} {v : Nat} {b : Bool} (h : l.natAbs ≠ v) : lit (upd σ v b) l = lit σ l :=
  lit_agree (by simp [upd, h])

/-- Clause `i` is blocked on `l` by the clauses of `A`. So what makes the others true can be changed, only in the variable of `l`, so
that it is true as well. -/
theorem blocked_step {cs : List (List Int)} {n A i S : Nat} {c : List Int} {l : Int} (hc : InScope n cs) (hci : cs[i]? = some c)
    (hl : l ∈ c) (hS : S.testBit l.natAbs = false)
    (hb : ∀ j d, cs[j]? = some d → A.testBit j = true → -l ∈ d → ∃ x ∈ d, -x ∈ c ∧ x ≠ -l)
    {σ : Assignment} (hσ : ∀ j d, cs[j]? = some d → A.testBit j = true → j ≠ i → clause σ d = true) :
    ∃ τ, Holds cs A τ ∧ ∀ v, S.testBit v = true → τ v = σ v := by
  by_cases hcl : clause σ c = true
  · refine ⟨σ, fun j d hd hj => ?_, fun _ _ => rfl⟩
    by_cases e : j = i
    · subst e; cases hci.symm.trans hd; exact hcl
    · exact hσ j d hd hj e
  · have hfalse : ∀ y ∈ c, lit σ y = false := by
      intro y hy
      cases e : lit σ y with
      | false => rfl
      | true => exact absurd (List.any_eq_true.mpr ⟨y, hy, e⟩) hcl
    have hl0 : l ≠ 0 := (hc c (List.mem_of_getElem? hci) l hl).1
    have hτl : lit (upd σ l.natAbs (decide (0 < l))) l = true := by
      by_cases h : l < 0
      · simp [lit, upd, h]; omega
      · simp [lit, upd, h]; omega
    refine ⟨upd σ l.natAbs (decide (0 < l)), fun j d hd hj => ?_, fun v hv => ?_⟩
    · by_cases e : j = i
      · subst e; cases hci.symm.trans hd; exact List.any_eq_true.mpr ⟨l, hl, hτl⟩
      · have hd0 : ∀ y ∈ d, y ≠ 0 := fun y hy => (hc d (List.mem_of_getElem? hd) y hy).1
        by_cases hm : -l ∈ d
        · obtain ⟨x, hx, hxc, hne⟩ := hb j d hd hj hm
          have hx0 := hd0 x hx
          have h1 : lit σ x = true := by
            have := hfalse _ hxc
            rw [lit_neg hx0] at this
            simpa using this
          have hxl : x ≠ l := fun e => by rw [e, hfalse l hl] at h1; cases h1
          refine List.any_eq_true.mpr ⟨x, hx, ?_⟩
          rw [lit_upd_ne (by omega)]; exact h1
        · obtain ⟨y, hy, hy1⟩ := List.any_eq_true.mp (hσ j d hd hj e)
          refine List.any_eq_true.mpr ⟨y, hy, ?_⟩
          by_cases e' : y = l
          · rw [e']; exact hτl
          · have : y ≠ -l := fun h => hm (h ▸ hy)
            rw [lit_upd_ne (by omega)]; exact hy1
    · have : v ≠ l.natAbs := fun e => by rw [e, hS] at hv; cases hv
      simp [upd, this]

/-! The ways in a cube -/

def cubeB (r : List Int) (τ : Assignment) : Bool := r.all (lit τ)

theorem cube_congr {r : List Int} {σ τ : Assignment} (h : ∀ l ∈ r, lit σ l = lit τ l) : cubeB r σ = cubeB r τ := by
  unfold cubeB
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact ⟨fun H y hy => by rw [← h y hy]; exact H y hy, fun H y hy => by rw [h y hy]; exact H y hy⟩

/-- Each literal of a cube halves the number of ways. -/
theorem count_cube {xs : List Nat} (hd : xs.Nodup) (σ : Assignment) : ∀ r : List Int, (r.map Int.natAbs).Pairwise (· < ·) →
    (∀ l ∈ r, l ≠ 0 ∧ l.natAbs ∈ xs) → (ways xs σ).countP (cubeB r) * 2 ^ r.length = 2 ^ xs.length
  | [], _, _ => by
    have : cubeB [] = fun _ => true := rfl
    simp [this, ways_length]
  | l :: r, hp, hm => by
    rw [List.map_cons, List.pairwise_cons] at hp
    have ih := count_cube hd σ r hp.2 fun y hy => hm y (List.mem_cons_of_mem _ hy)
    obtain ⟨hl0, hlx⟩ := hm l List.mem_cons_self
    have hind : ∀ τ b, cubeB r (upd τ l.natAbs b) = cubeB r τ := fun τ b =>
      cube_congr fun y hy => lit_upd_ne (Nat.ne_of_gt (hp.1 _ (List.mem_map.mpr ⟨y, hy, rfl⟩)))
    have h2 : 2 * (ways xs σ).countP (cubeB (l :: r)) = (ways xs σ).countP (cubeB r) := by
      by_cases h : l < 0
      · have := count_node (f := cubeB (l :: r)) (g := fun _ => false) (h := cubeB r) (v := l.natAbs)
          (fun τ => by simp [cubeB, lit, h]) (fun _ _ => rfl) hind σ hd hlx
        simpa using this
      · have := count_node (f := cubeB (l :: r)) (g := cubeB r) (h := fun _ => false) (v := l.natAbs)
          (fun τ => by simp [cubeB, lit, h]) hind (fun _ _ => rfl) σ hd hlx
        simpa using this
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (2 ^ r.length) 2, ← Nat.mul_assoc, Nat.mul_comm _ 2, h2, ih]

/-- The ways that are not in the cube. -/
theorem count_out {xs : List Nat} (hd : xs.Nodup) (σ : Assignment) {r : List Int} (hp : (r.map Int.natAbs).Pairwise (· < ·))
    (hm : ∀ l ∈ r, l ≠ 0 ∧ l.natAbs ∈ xs) (hle : r.length ≤ xs.length) (b : Bool) :
    (ways xs σ).countP (fun τ => !(b && cubeB r τ)) = 2 ^ xs.length - (if b then 2 ^ (xs.length - r.length) else 0) := by
  cases b with
  | false => simp [ways_length]
  | true =>
    have h1 := count_cube hd σ r hp hm
    have hc : (ways xs σ).countP (cubeB r) = 2 ^ (xs.length - r.length) :=
      Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos r.length) (h1.trans (by rw [← Nat.pow_add, Nat.sub_add_cancel hle]))
    have h2 := List.length_eq_countP_add_countP (cubeB r) (l := ways xs σ)
    rw [ways_length] at h2
    have e : (fun τ => !(true && cubeB r τ)) = (fun a => decide (¬ cubeB r a = true)) := by
      funext τ; cases cubeB r τ <;> simp
    rw [e]
    simp only [ite_true]
    omega

/-! Witness covers -/

/-- The variable of the question that says: witness `j` leaves clause `c` false. -/
def aux (n m j c : Nat) : Nat := n + 1 + j * m + c

theorem aux_decode {n m j c : Nat} (hc : c < m) : (aux n m j c - n - 1) / m = j ∧ (aux n m j c - n - 1) % m = c := by
  have e : aux n m j c - n - 1 = m * j + c := by unfold aux; rw [Nat.mul_comm]; omega
  rw [e, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hc, Nat.mod_eq_of_lt hc]
  simp

/-- Why a clause of the question may be there: the four kinds. -/
def Just (cs : List (List Int)) (n S : Nat) (ws : List (List Int)) (neg : List Int) (some : Bool) (g : List Int) : Prop :=
  (some = true ∧ g = neg) ∨
  (∃ j, j < ws.length ∧ g = (List.range cs.length).map fun c => (aux n cs.length j c : Int)) ∨
  (∃ j c d l w, ws[j]? = .some w ∧ cs[c]? = .some d ∧ l ∈ d ∧ l ∈ w ∧ g = [-(aux n cs.length j c : Int)]) ∨
  (∃ j c d l, j < ws.length ∧ cs[c]? = .some d ∧ l ∈ d ∧ S.testBit l.natAbs = true ∧ g = [-(aux n cs.length j c : Int), -l])

/-- The question has no model. So for each way to set the shown variables, outside of the cube, one witness makes every clause true. -/
theorem cover_core {cs : List (List Int)} {n S : Nat} {ws : List (List Int)} {neg : List Int} {some : Bool} {gs : List (List Int)}
    (hc : InScope n cs) (hj : ∀ g ∈ gs, Just cs n S ws neg some g) (hu : ∀ ρ, cnf ρ gs = false)
    (hw : ∀ w ∈ ws, ∀ l ∈ w, S.testBit l.natAbs = false ∧ (l ≠ 0 → -l ∉ w)) (hneg : ∀ l ∈ neg, l.natAbs ≤ n)
    (τ : Assignment) (hτ : some = true → clause τ neg = true) :
    ∃ μ, cnf μ cs = true ∧ ∀ v, S.testBit v = true → μ v = τ v := by
  classical
  let m := cs.length
  let good (j c : Nat) : Prop := ∃ d, cs[c]? = .some d ∧ ∃ l ∈ d, (∃ w, ws[j]? = .some w ∧ l ∈ w) ∨ (S.testBit l.natAbs = true ∧ lit τ l = true)
  by_cases h : ∃ j, j < ws.length ∧ ∀ c, c < m → good j c
  · obtain ⟨j, hjl, hg⟩ := h
    obtain ⟨w, hwj⟩ : ∃ w, ws[j]? = .some w := ⟨_, List.getElem?_eq_getElem hjl⟩
    have hww := hw w (List.mem_of_getElem? hwj)
    refine ⟨fun v => if S.testBit v then τ v else decide ((v : Int) ∈ w), List.all_eq_true.mpr fun d hd => ?_, fun v hv => by simp [hv]⟩
    obtain ⟨c, hcl, rfl⟩ := List.getElem_of_mem hd
    obtain ⟨d, hd', l, hl, hcase⟩ := hg c hcl
    rw [List.getElem?_eq_getElem hcl] at hd'
    cases hd'
    have hl0 : l ≠ 0 := (hc _ hd l hl).1
    refine List.any_eq_true.mpr ⟨l, hl, ?_⟩
    rcases hcase with ⟨w', hw', hlw⟩ | ⟨hs, ht⟩
    · cases hwj.symm.trans hw'
      obtain ⟨hS, hno⟩ := hww l hlw
      have hno := hno hl0
      by_cases hn : l < 0
      · have e : (l.natAbs : Int) = -l := by omega
        simp only [lit, hn, hS, e, ↓reduceIte, Bool.false_eq_true]
        simp [hno]
      · have e : (l.natAbs : Int) = l := by omega
        simp only [lit, hn, hS, e, ↓reduceIte, Bool.false_eq_true]
        simp [hlw]
    · exact (lit_agree (by simp [hs])).trans ht
  · have hB : ∀ j, j < ws.length → ∃ c, c < m ∧ ¬ good j c := by
      intro j hjl
      refine Classical.byContradiction fun hno => h ⟨j, hjl, fun c hc => Classical.byContradiction fun hg => hno ⟨c, hc, hg⟩⟩
    let ρ : Assignment := fun v => if v ≤ n then τ v else decide (¬ good ((v - n - 1) / m) ((v - n - 1) % m))
    have ha : ∀ l : Int, l.natAbs ≤ n → lit ρ l = lit τ l := fun l hl => lit_agree (by simp [ρ, hl])
    have hb : ∀ j c, c < m → ρ (aux n m j c) = decide (¬ good j c) := by
      intro j c hcm
      have : ¬ aux n m j c ≤ n := by unfold aux; omega
      simp only [ρ, this, ite_false, (aux_decode (n := n) (j := j) hcm).1, (aux_decode (n := n) (j := j) hcm).2]
    have hpos : ∀ j c, lit ρ (aux n m j c : Int) = ρ (aux n m j c) := fun j c => by
      simp [lit, show ¬ ((aux n m j c : Nat) : Int) < 0 by omega, show aux n m j c ≠ 0 by unfold aux; omega]
    have hnegl : ∀ j c, lit ρ (-(aux n m j c : Int)) = !ρ (aux n m j c) := fun j c => by
      have : -((aux n m j c : Nat) : Int) < 0 := by unfold aux; omega
      simp [lit, this, show aux n m j c ≠ 0 by unfold aux; omega]
    have : cnf ρ gs = true := by
      refine List.all_eq_true.mpr fun g hg => ?_
      rcases hj g hg with ⟨hs, rfl⟩ | ⟨j, hjl, rfl⟩ | ⟨j, c, d, l, w, hw', hd, hl, hlw, rfl⟩ | ⟨j, c, d, l, hjl, hd, hl, hs, rfl⟩
      · obtain ⟨l, hl, ht⟩ := List.any_eq_true.mp (hτ hs)
        exact List.any_eq_true.mpr ⟨l, hl, by rw [ha l (hneg l hl)]; exact ht⟩
      · obtain ⟨c, hcm, hng⟩ := hB j hjl
        refine List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨c, List.mem_range.mpr hcm, rfl⟩, ?_⟩
        rw [hpos, hb j c hcm]
        exact decide_eq_true hng
      · have hcm : c < m := (List.getElem?_eq_some_iff.mp hd).1
        refine List.any_eq_true.mpr ⟨_, List.mem_cons_self, ?_⟩
        rw [hnegl, hb j c hcm]
        have : good j c := ⟨d, hd, l, hl, .inl ⟨w, hw', hlw⟩⟩
        simp [this]
      · have hcm : c < m := (List.getElem?_eq_some_iff.mp hd).1
        obtain ⟨hl0, hln⟩ := hc d (List.mem_of_getElem? hd) l hl
        by_cases hg : good j c
        · refine List.any_eq_true.mpr ⟨_, List.mem_cons_self, ?_⟩
          rw [hnegl, hb j c hcm]
          simp [hg]
        · refine List.any_eq_true.mpr ⟨-l, by simp, ?_⟩
          rw [ha _ (by rw [Int.natAbs_neg]; exact hln), lit_neg hl0]
          cases e : lit τ l with
          | false => rfl
          | true => exact absurd ⟨d, hd, l, hl, .inr ⟨hs, e⟩⟩ hg
    rw [hu ρ] at this
    cases this

/-- The count of a problem that is covered: the ways to set the shown variables, without those in the cube. -/
theorem covered_ok {cs : List (List Int)} {n S O V K : Nat} {ws : List (List Int)} {reject : List Int} {some : Bool} {gs : List (List Int)}
    (hc : InScope n cs) (hSO : S &&& O = S) (hV : ∀ v, 1 ≤ v → v ≤ n → V.testBit v = true)
    (hj : ∀ g ∈ gs, Just cs n S ws (reject.map (- ·)) some g) (hu : ∀ ρ, cnf ρ gs = false)
    (hw : ∀ w ∈ ws, ∀ l ∈ w, S.testBit l.natAbs = false ∧ (l ≠ 0 → -l ∉ w))
    (hr : ∀ l ∈ reject, l ≠ 0 ∧ l.natAbs ≤ n ∧ S.testBit l.natAbs = true)
    (himp : some = true → ∀ σ, cnf σ cs = true → clause σ (reject.map (- ·)) = true)
    {xs : List Nat} (hxs : ∀ v, v ∈ xs ↔ In n S v) (hd : xs.Nodup) :
    ComponentOk cs n S O V [] K ((ways xs (fun _ => false)).countP fun τ => !(some && cubeB reject τ)) := by
  classical
  have hneg : ∀ l ∈ reject.map (- ·), l.natAbs ≤ n := by
    intro l hl
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl
    rw [Int.natAbs_neg]; exact (hr y hy).2.1
  have hin : ∀ l ∈ reject, l.natAbs ∈ xs := fun l hl => (hxs _).mpr ⟨by have := (hr l hl).1; omega, (hr l hl).2.1, (hr l hl).2.2⟩
  -- a cube is false where its negation is true, and the other way round
  have hcube : ∀ τ : Assignment, clause τ (reject.map (- ·)) = true ↔ cubeB reject τ = false := by
    intro τ
    rw [clause, List.any_eq_true, cubeB, List.all_eq_false]
    constructor
    · rintro ⟨l, hl, ht⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl
      rw [lit_neg (hr y hy).1] at ht
      exact ⟨y, hy, by simpa using ht⟩
    · rintro ⟨y, hy, ht⟩
      exact ⟨-y, List.mem_map.mpr ⟨y, hy, rfl⟩, by rw [lit_neg (hr y hy).1]; simpa using ht⟩
  have hext : ∀ τ ∈ (ways xs (fun _ => false)).filter (fun τ => !(some && cubeB reject τ)),
      ∃ μ, cnf μ cs = true ∧ ∀ v, S.testBit v = true → μ v = τ v := by
    intro τ hτ
    have := (List.mem_filter.mp hτ).2
    refine cover_core hc hj hu hw hneg τ fun hs => (hcube τ).mpr ?_
    simpa [hs] using this
  rw [List.countP_eq_length_filter]
  refine ⟨⟨_, rfl, fun σ hσ => ?_⟩, ?_⟩
  · have hag : ∀ l ∈ reject, lit (fun v => if v ∈ xs then σ v else false) l = lit σ l := fun l hl => lit_agree (by simp [hin l hl])
    refine ⟨fun v => if v ∈ xs then σ v else false, List.mem_filter.mpr ⟨ways_all fun v hv => by simp [hv], ?_⟩, fun v hv => ?_⟩
    · cases hs : some with
      | false => rfl
      | true =>
        have := (hcube σ).mp (himp hs σ hσ.1)
        rw [cube_congr hag, this]; rfl
    · have hvx : v ∈ xs := (hxs v).mpr ⟨hv.1, hv.2.1, by
        have := hv.2.2; rw [Nat.testBit_and, Bool.and_eq_true] at this; exact this.2⟩
      simp [hvx]
  · let ext (τ : Assignment) : Assignment :=
      if h : ∃ μ, cnf μ cs = true ∧ ∀ v, S.testBit v = true → μ v = τ v then h.choose else τ
    have hex : ∀ τ ∈ (ways xs (fun _ => false)).filter (fun τ => !(some && cubeB reject τ)),
        cnf (ext τ) cs = true ∧ ∀ v, S.testBit v = true → ext τ v = τ v := by
      intro τ hτ
      have h := hext τ hτ
      simp only [ext, dif_pos h]
      exact h.choose_spec
    refine ⟨((ways xs (fun _ => false)).filter (fun τ => !(some && cubeB reject τ))).map ext, List.length_map _,
      List.pairwise_map.mpr ?_, fun μ hμ => ?_⟩
    · refine List.Pairwise.imp_of_mem ?_ ((ways_distinct (fun _ => false) hd).filter _)
      rintro a b ha hb ⟨x, hx, hne⟩ hag
      have hx' := (hxs x).mp hx
      have hO : O.testBit x = true := by
        have := hx'.2.2; rw [← hSO, Nat.testBit_and, Bool.and_eq_true] at this; exact this.2
      have := hag x ⟨hx'.1, hx'.2.1, by rw [Nat.testBit_and, hV x hx'.1 hx'.2.1, hO]; rfl⟩
      rw [(hex a ha).2 x hx'.2.2, (hex b hb).2 x hx'.2.2] at this
      exact hne this
    · obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hμ
      refine ⟨fun i c hci _ => ?_, fun l hl => nomatch hl⟩
      obtain ⟨l, hl, ht⟩ := List.any_eq_true.mp (List.all_eq_true.mp (hex τ hτ).1 c (List.mem_of_getElem? hci))
      have hsc := hc c (List.mem_of_getElem? hci) l hl
      exact ⟨l, hl, ⟨by omega, hsc.2, hV _ (by omega) hsc.2⟩, ht⟩

end Cert.Cover
