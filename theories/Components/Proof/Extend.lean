import Components.Proof.Dense
import Components.Proof.Words
/-
`extendBy` of `components.lib`: it does what `Extends` says, and so it keeps both bounds of a component.
-/
namespace Cert.Components
open Cert Cert.Count Cert.Cnf

set_option linter.unusedSimpArgs false

variable {C : Calls}

theorem extendBy_spec {n : Nat} {cs : List (List Int)} {S O V K : Nat} {k : Int} {outer lits chosen free hints : List Int} {X v}
    (hX : IndexOk n cs X)
    (h : components.extendBy.call [X, componentValue n cs S O V outer K k, branchValue lits chosen free hints] = some v) :
    ∃ (V' K' : Nat) (k' : Int), v = extendedValue V' K' k' ∧ Extends n cs S O V K k lits chosen free V' K' k' := by
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h3⟩ := seq_some h
  obtain ⟨r1, -, rfl⟩ := set_some h1
  obtain ⟨r2, -, rfl⟩ := set_some h2
  rcases ite_some h3 with ⟨-, h3⟩ | ⟨-, h3⟩
  · obtain ⟨w, hw, rfl⟩ := set_some h3
    have hw := (eval_call (run := components.extendDense.call) rfl rfl).symm.trans hw
    obtain ⟨V', K', k', rfl, hE⟩ := extendDense_spec hX hw
    exact ⟨V', K', k', by simpa [components.extendBy, Expr.eval] using hr.symm, hE⟩
  · obtain ⟨w, hw, rfl⟩ := set_some h3
    have hw := (eval_call (run := components.extendWords.call) rfl rfl).symm.trans hw
    obtain ⟨V', K', k', rfl, hE⟩ := extendWords_spec hX hw
    exact ⟨V', K', k', by simpa [components.extendBy, Expr.eval] using hr.symm, hE⟩

theorem Lower.sub {cs n O V K A B k} (h : Lower cs n O V K A k) (hs : ∀ l ∈ B, l ∈ A) : Lower cs n O V K B k := by
  obtain ⟨L, e, hp, h⟩ := h
  exact ⟨L, e, hp, fun τ hτ => ⟨(h τ hτ).1, fun l hl => (h τ hτ).2 l (hs l hl)⟩⟩

/-- Clauses `G` that each have a literal of `A` are true, with the variables of `V`. -/
theorem Lower.clauses {cs n O V K A k} {G : Nat} (h : Lower cs n O V K A k)
    (hG : ∀ i c, cs[i]? = some c → G.testBit i = true → ∃ l ∈ A, l ∈ c) : Lower cs n O V (K ||| G) A k := by
  obtain ⟨L, e, hp, h⟩ := h
  refine ⟨L, e, hp, fun τ hτ => ⟨(h τ hτ).1.or fun i c hc hi => ?_, (h τ hτ).2⟩⟩
  obtain ⟨l, hl, hlc⟩ := hG i c hc hi
  exact ⟨l, hlc, (h τ hτ).2 l hl⟩

/-- A variable not in `V` and not among `vs`, when `vs` are added to `V` first. -/
theorem fresh_after {V : Nat} {vs : List Nat} {x : Nat} (hV : V.testBit x = false) (hx : x ∉ vs) :
    (addVars V vs).testBit x = false := by
  simp [testBit_addVars, hV, hx]

/-! The bounds, one variable after the other -/

theorem upper_lits {n S : Nat} {Q : Assignment → Prop} {k : Nat} :
    ∀ (ls : List Int) (V : Nat), (∀ l ∈ ls, l ≠ 0 ∧ l.natAbs ≤ n) → (∀ σ, Q σ → ∀ l ∈ ls, lit σ l = true) →
      Upper n (V &&& S) Q k → Upper n (addVars V (ls.map Int.natAbs) &&& S) Q k
  | [], _, _, _, hU => hU
  | l :: ls, V, hl, hQ, hU => by
    have h := hl l List.mem_cons_self
    exact upper_lits ls _ (fun m hm => hl m (List.mem_cons_of_mem _ hm)) (fun σ hσ m hm => hQ σ hσ m (List.mem_cons_of_mem _ hm))
      (hU.lit_part h.1 h.2 fun σ hσ => hQ σ hσ l List.mem_cons_self)

theorem upper_chosen {n S : Nat} {Q : Assignment → Prop} {k : Nat} :
    ∀ (ls : List Int) (V : Nat), (∀ l ∈ ls, l ≠ 0 ∧ l.natAbs ≤ n ∧ S.testBit l.natAbs = false) →
      Upper n (V &&& S) Q k → Upper n (addVars V (ls.map Int.natAbs) &&& S) Q k
  | [], _, _, hU => hU
  | l :: ls, V, hl, hU => by
    have h := hl l List.mem_cons_self
    exact upper_chosen ls _ (fun m hm => hl m (List.mem_cons_of_mem _ hm)) (hU.skip (by omega) h.2.1 h.2.2)

theorem upper_free {n S O : Nat} {Q : Assignment → Prop} (hSO : S &&& O = S) :
    ∀ (fs : List Int) (V k : Nat), (∀ v ∈ fs, 0 < v ∧ v ≤ n) →
      Upper n (V &&& S) Q k → Upper n (addVars V (fs.map Int.toNat) &&& S) Q (k * 2 ^ (fs.countP fun v => O.testBit v.toNat))
  | [], _, k, _, hU => by simpa [addVars] using hU
  | f :: fs, V, k, hf, hU => by
    have h := hf f List.mem_cons_self
    have hf' := fun m hm => hf m (List.mem_cons_of_mem _ hm)
    rw [List.countP_cons]
    by_cases hO : O.testBit f.toNat = true
    · have e : k * 2 ^ (fs.countP (fun v => O.testBit v.toNat) + 1) = 2 * k * 2 ^ (fs.countP fun v => O.testBit v.toNat) := by
        rw [Nat.pow_succ]; ac_rfl
      simp only [hO, decide_true, ite_true]
      rw [e]
      refine upper_free hSO fs _ _ hf' ?_
      cases hS : S.testBit f.toNat
      · exact (hU.skip (by omega) (by omega) hS).more (by omega)
      · exact hU.free_part (by omega) (by omega)
    · have hS : S.testBit f.toNat = false := by
        have := congrArg (·.testBit f.toNat) hSO
        simp only [Nat.testBit_and] at this
        cases h' : S.testBit f.toNat <;> simp_all
      simp only [hO, Bool.false_eq_true, decide_false, ite_false, Nat.add_zero]
      exact upper_free hSO fs _ _ hf' (hU.skip (by omega) (by omega) hS)

theorem lower_lits {cs : List (List Int)} {n O K : Nat} {k : Nat} :
    ∀ (ls : List Int) (V : Nat) (A : List Int), (∀ l ∈ ls, l ≠ 0 ∧ l.natAbs ≤ n) → (ls.map Int.natAbs).Nodup →
      (∀ v ∈ ls.map Int.natAbs, V.testBit v = false) → Lower cs n O V K A k →
      Lower cs n O (addVars V (ls.map Int.natAbs)) K (ls ++ A) k
  | [], _, _, _, _, _, hL => hL
  | l :: ls, V, A, hl, hd, hv, hL => by
    have h := hl l List.mem_cons_self
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hd hv
    have hL' := hL.lit (K' := 0) h.1 h.2 ((and_bit _ _).mpr hv.1) (fun _ _ _ h => by simp at h)
    rw [Nat.or_zero] at hL'
    refine (lower_lits ls _ _ (fun m hm => hl m (List.mem_cons_of_mem _ hm)) hd.2 (fun v hm => ?_) hL').sub fun m hm => ?_
    · have hne : v ≠ l.natAbs := fun e => hd.1 (e ▸ hm)
      simp [Nat.testBit_or, Nat.testBit_two_pow, hv.2 v hm, Ne.symm hne]
    · simp only [List.mem_append, List.mem_cons] at hm ⊢
      rcases hm with (rfl | hm) | hm
      · exact .inr (.inl rfl)
      · exact .inl hm
      · exact .inr (.inr hm)

theorem lower_free {cs : List (List Int)} {n O K : Nat} {A : List Int} :
    ∀ (fs : List Int) (V k : Nat), (∀ v ∈ fs, 0 < v ∧ v ≤ n) → (fs.map Int.toNat).Nodup →
      (∀ v ∈ fs.map Int.toNat, V.testBit v = false) → Lower cs n O V K A k →
      Lower cs n O (addVars V (fs.map Int.toNat)) K A (k * 2 ^ (fs.countP fun v => O.testBit v.toNat))
  | [], _, k, _, _, _, hL => by simpa [addVars] using hL
  | f :: fs, V, k, hf, hd, hv, hL => by
    have h := hf f List.mem_cons_self
    have hf' := fun m hm => hf m (List.mem_cons_of_mem _ hm)
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hd hv
    have hv' : ∀ v ∈ fs.map Int.toNat, (V ||| 2 ^ f.toNat).testBit v = false := fun v hm => by
      have hne : v ≠ f.toNat := fun e => hd.1 (e ▸ hm)
      simp [Nat.testBit_or, Nat.testBit_two_pow, hv.2 v hm, Ne.symm hne]
    rw [List.countP_cons]
    by_cases hO : O.testBit f.toNat = true
    · have e : k * 2 ^ (fs.countP (fun v => O.testBit v.toNat) + 1) = 2 * k * 2 ^ (fs.countP fun v => O.testBit v.toNat) := by
        rw [Nat.pow_succ]; ac_rfl
      simp only [hO, decide_true, ite_true]
      rw [e]
      exact lower_free fs _ _ hf' hd.2 hv' (hL.free (by omega) (by omega) ((and_bit _ _).mpr hv.1) hO)
    · simp only [hO, Bool.false_eq_true, decide_false, ite_false, Nat.add_zero]
      exact lower_free fs _ _ hf' hd.2 hv' hL.skip

theorem extendBy_some {n : Nat} {cs : List (List Int)} {S O V K k : Nat} {outer lits chosen free hints : List Int} {X v}
    (hX : IndexOk n cs X) (hSO : S &&& O = S)
    (h : components.extendBy.call [X, componentValue n cs S O V outer K k, branchValue lits chosen free hints] = some v) :
    ∃ V' K' k' : Nat, v = extendedValue V' K' k' ∧
      (∀ Q, (∀ σ, Q σ → ∀ l ∈ lits, l ≠ 0 → lit σ l = true) → Upper n (V &&& S) Q k → Upper n (V' &&& S) Q k') ∧
      (Lower cs n O V K [] k → Lower cs n O V' K' lits k') ∧ ∀ l ∈ lits, l ≠ 0 := by
  obtain ⟨V', K', k', rfl, E⟩ := extendBy_spec (k := (k : Int)) hX h
  obtain ⟨G, rfl, hG⟩ := E.clausesOk
  have e1 : (lits ++ chosen).map Int.natAbs = lits.map Int.natAbs ++ chosen.map Int.natAbs := List.map_append
  have nd := E.nodup
  have fr := E.fresh
  unfold newVars at nd fr
  rw [← e1] at nd fr
  obtain ⟨nd1, nd2, nd3⟩ := List.nodup_append.mp nd
  refine ⟨V', K ||| G, k * 2 ^ (free.countP fun v => O.testBit v.toNat), ?_, fun Q hQ hU => ?_, fun hL => ?_,
    fun l hl => (E.litsOk l hl).1⟩
  · rw [E.countEq]; simp [extendedValue]
  · rw [E.varsEq, newVars, addVars_append, addVars_append]
    refine upper_free hSO _ _ _ E.freeOk (upper_chosen _ _ E.chosenOk (upper_lits _ _ E.litsOk ?_ hU))
    exact fun σ hσ l hl => hQ σ hσ l hl (E.litsOk l hl).1
  · rw [E.varsEq, newVars, ← e1, addVars_append]
    have hL1 := lower_lits (lits ++ chosen) V [] (fun l hl => ?_) nd1 (fun v hv => fr v (List.mem_append_left _ hv)) hL
    · rw [List.append_nil] at hL1
      refine ((lower_free free _ _ E.freeOk nd2 (fun v hv => ?_) hL1).clauses hG).sub fun l hl => List.mem_append_left _ hl
      exact fresh_after (fr v (List.mem_append_right _ hv)) fun hm => nd3 v hm v hv rfl
    · rcases List.mem_append.mp hl with hl | hl
      · exact E.litsOk l hl
      · exact ⟨(E.chosenOk l hl).1, (E.chosenOk l hl).2.1⟩

end Cert.Components
