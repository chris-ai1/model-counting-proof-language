import Cover.Proof.Math
/-
Blocked clauses under a component, as mathematics: a clause that is blocked on a hidden variable of the component can join its set of
clauses, and the lower bound stays.
-/
namespace Cert.Bce
open Cert Cert.Cnf Cert.Components Cert.Cover

/-- Clause `i` is blocked on `l`, a literal of a variable of `V`, by the clauses of `K`: each one with `-l` has a literal `x` of a
variable of `V` whose negation is in the clause. Then a way that settles the clauses of `K` becomes one that also settles clause `i`,
by a change in the variable of `l` at most. -/
theorem settled_step {cs : List (List Int)} {n V K i : Nat} {c : List Int} {l : Int} (hc : InScope n cs) (hci : cs[i]? = some c)
    (hl : l ∈ c) (hV : V.testBit l.natAbs = true)
    (hb : ∀ j d, cs[j]? = some d → K.testBit j = true → -l ∈ d → ∃ x ∈ d, -x ∈ c ∧ x ≠ -l ∧ V.testBit x.natAbs = true)
    {τ : Assignment} (hτ : Settled cs n V K τ) :
    ∃ τ', Settled cs n V (K ||| 2 ^ i) τ' ∧ ∀ v, v ≠ l.natAbs → τ' v = τ v := by
  have hbit : ∀ j, (K ||| 2 ^ i).testBit j = true → K.testBit j = true ∨ j = i := by
    intro j hj
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hj
    rcases hj with hj | hj
    · exact .inl hj
    · exact .inr hj.symm
  by_cases hs : ∃ y ∈ c, In n V y.natAbs ∧ lit τ y = true
  · refine ⟨τ, fun j d hd hj => ?_, fun _ _ => rfl⟩
    rcases hbit j hj with hj | rfl
    · exact hτ j d hd hj
    · cases hci.symm.trans hd; exact hs
  · have hsc := hc c (List.mem_of_getElem? hci)
    obtain ⟨hl0, hln⟩ := hsc l hl
    have hIl : In n V l.natAbs := ⟨by omega, hln, hV⟩
    have hτl : lit (upd τ l.natAbs (decide (0 < l))) l = true := by
      by_cases h : l < 0
      · simp [lit, upd, h]; omega
      · simp [lit, upd, h]; omega
    refine ⟨upd τ l.natAbs (decide (0 < l)), fun j d hd hj => ?_, fun v hv => by simp [upd, hv]⟩
    rcases hbit j hj with hj | rfl
    · obtain ⟨y, hy, hyV, hyt⟩ := hτ j d hd hj
      have hsd := hc d (List.mem_of_getElem? hd)
      by_cases e : y.natAbs = l.natAbs
      · rcases Int.natAbs_eq_natAbs_iff.mp e with rfl | rfl
        · exact ⟨y, hy, hyV, hτl⟩
        · obtain ⟨x, hx, hxc, hne, hxV⟩ := hb j d hd hj hy
          obtain ⟨hx0, hxn⟩ := hsd x hx
          have hf : lit τ (-x) = false := by
            cases e' : lit τ (-x) with
            | false => rfl
            | true => exact absurd ⟨-x, hxc, by rw [Int.natAbs_neg]; exact ⟨by omega, hxn, hxV⟩, e'⟩ hs
          have h1 : lit τ x = true := by rw [lit_neg hx0] at hf; simpa using hf
          have hxl : x ≠ l := fun e2 => hs ⟨-l, by rw [← e2]; exact hxc, hyV, hyt⟩
          exact ⟨x, hx, ⟨by omega, hxn, hxV⟩, by rw [lit_upd_ne (by omega)]; exact h1⟩
      · exact ⟨y, hy, hyV, by rw [lit_upd_ne e]; exact hyt⟩
    · cases hci.symm.trans hd
      exact ⟨l, hl, hIl, hτl⟩

/-- The lower bound stays when a blocked clause joins the set: the pivot is not in `O`, so the ways stay different on `V &&& O`. -/
theorem lower_step {cs : List (List Int)} {n O V K k i : Nat} {c : List Int} {l : Int} (hc : InScope n cs) (hci : cs[i]? = some c)
    (hl : l ∈ c) (hV : V.testBit l.natAbs = true) (hO : O.testBit l.natAbs = false)
    (hb : ∀ j d, cs[j]? = some d → K.testBit j = true → -l ∈ d → ∃ x ∈ d, -x ∈ c ∧ x ≠ -l ∧ V.testBit x.natAbs = true)
    (h : Lower cs n O V K [] k) : Lower cs n O V (K ||| 2 ^ i) [] k := by
  classical
  obtain ⟨L, e, hp, hL⟩ := h
  let g (τ : Assignment) : Assignment := if h : Settled cs n V K τ then (settled_step hc hci hl hV hb h).choose else τ
  have hg : ∀ τ ∈ L, Settled cs n V (K ||| 2 ^ i) (g τ) ∧ ∀ v, v ≠ l.natAbs → g τ v = τ v := by
    intro τ hτ
    have h := (hL τ hτ).1
    simp only [g, dif_pos h]
    exact (settled_step hc hci hl hV hb h).choose_spec
  refine ⟨L.map g, by rw [List.length_map, e], List.pairwise_map.mpr ?_, fun μ hμ => ?_⟩
  · refine List.Pairwise.imp_of_mem ?_ hp
    intro a b ha hb' hne hag
    refine hne fun v hv => ?_
    have hv0 : v ≠ l.natAbs := fun e => by
      have := (in_and.mp hv).2
      rw [e, hO] at this
      cases this
    rw [← (hg a ha).2 v hv0, ← (hg b hb').2 v hv0]
    exact hag v hv
  · obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hμ
    exact ⟨(hg τ hτ).1, fun l hl => nomatch hl⟩

end Cert.Bce
