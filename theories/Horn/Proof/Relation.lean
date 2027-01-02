import Horn.Proof.Force
/-
`hornRelation`: a part of a Horn whose bad node is false, with `out`, gives a `Relation`.
-/
namespace Cert.Horn
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Diagrams

set_option linter.unusedSimpArgs false

/-- Where the bad node of the part and `out` are false, the clauses of the part are settled in the least assignment. -/
theorem HornD.Ok.rel {H : HornD} (ok : H.Ok) {P : Nat} (hP : P < H.ps.length) {VP KP : Nat}
    (eV : (pget H.ps P).vars = VP) (eK : (pget H.ps P).clauseSet = KP) {R : Nat}
    (hR : ∀ σ, ev (nds H.ds) σ R = !(ev (nds H.ds) σ (pget H.ps P).bad.toNat || ev (nds H.ds) σ H.out)) (W : Nat) :
    RelOk H.cs H.n (VP ||| W) KP (H.G &&& full H.n) (nds H.ds) R := by
  have agree : ∀ σ, ∃ r ∈ table H.n, (∀ i, ev (nds H.ds) (ofRow r) i = ev (nds H.ds) σ i) ∧ cnf (ofRow r) H.cs = cnf σ H.cs ∧
      ∀ v, 1 ≤ v → v ≤ H.n → ofRow r v = σ v := by
    intro σ
    obtain ⟨r, hr, a⟩ := table_all H.n σ
    exact ⟨r, hr, ev_agree ok.shaped a, cnf_agree ok.scope a, a⟩
  refine ⟨fun σ hσ => ?_, fun σ hσ => ?_⟩
  · obtain ⟨r, hr, e, ec, -⟩ := agree σ
    have row := hornedB_iff.mp ok.horned r hr
    have h1 := row.model_out (by rw [ec]; exact hσ)
    have h2 := row.model_bad (by rw [ec]; exact hσ) P hP
    rw [e] at h1 h2
    rw [hR, h1, h2]; rfl
  · obtain ⟨r, hr, e, -, a⟩ := agree σ
    have row := hornedB_iff.mp ok.horned r hr
    rw [hR, Bool.not_eq_true', Bool.or_eq_false_iff] at hσ
    have hs := row.settled P hP (by rw [e]; exact hσ.1) (by rw [e]; exact hσ.2)
    rw [eV, eK, Int.toNat_natCast, Int.toNat_natCast, settledB_iff ok.scope] at hs
    refine ⟨_, hs.keep fun v hv => ⟨in_or.mpr (.inl hv), rfl⟩, fun v h1 h2 hv => ?_⟩
    have hg := ((gatesOkB_facts ok.gates).2.2 v h2).2
    rw [Nat.testBit_and, full_bit, show (decide (1 ≤ v) && decide (v ≤ H.n)) = true by simp [h1, h2], Bool.and_true] at hv
    rw [hv] at hg
    have h0 : iget H.lit v = 0 := by
      apply Classical.byContradiction; intro h0; simp [h0] at hg
    rw [least_free (ok := toGates_ok ok.gates ok.forcing) (σ := ofRow r) h0, a v h1 h2]

variable {C : Calls} (hH : C[79]? = some horn.Horn.invariant.call) (hR : C[51]? = some diagrams.Relation.invariant.call)

include hH hR in
theorem hornRelation_keeps : Keeps C horn.hornRelation horn.hornRelation.call := by
  intro args v ha h
  refine (relation_iff hR).mpr ?_
  obtain ⟨x, y, z, t, u, rfl, hx, ⟨p, rfl⟩, hvs, ⟨R, rfl⟩, hw⟩ := promised5 ha
  obtain ⟨H, ok, rfl⟩ := (horn_iff hH).mp hx
  obtain ⟨vs, rfl⟩ := (ints_ok _).mp hvs
  obtain ⟨w, rfl⟩ := (ints_ok _).mp hw
  have c16 : horn.hornRelation.calls[16]? = some components.setOf.call := rfl
  have c84 : horn.hornRelation.calls[84]? = some horn.look.call := rfl
  let E (a b : Value) : Env := [hornV H, .int p, ints vs, .int R, ints w, a, b]
  obtain ⟨env, h, hr⟩ := call_some h
  have eE : [hornV H, .int p, ints vs, .int R, ints w] ++ List.replicate horn.hornRelation.locals (Value.int 0) =
      E (.int 0) (.int 0) := by simp [E, horn.hornRelation, List.replicate]
  rw [eE] at h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  have hP : 0 ≤ p ∧ p < H.ps.length := by
    apply Classical.byContradiction; intro hP
    ev_at hx [E, hornV, get15, get_parts_none hP]
  obtain ⟨P, rfl⟩ := Int.eq_ofNat_of_zero_le hP.1
  replace hP : P < H.ps.length := by omega
  obtain rfl : x = partV (pget H.ps P) := Option.some.inj (hx.symm.trans (by ev [E, hornV, get15, get_parts hP]))
  obtain ⟨hp0, hp1, hp2, hp3⟩ := ok.partB hP
  obtain ⟨VP, eVP⟩ := Int.eq_ofNat_of_zero_le hp0
  obtain ⟨KP, eKP⟩ := Int.eq_ofNat_of_zero_le hp1
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  obtain ⟨m, rfl, -, -, -, -, hm0, hm1, hm⟩ := look_eval c84 ok.good (w := iget w 0) (both := false) (a := (pget H.ps P).bad)
    (b := H.out) hx (by
      have : 0 < w.length := by
        apply Classical.byContradiction; intro hw0
        ev_at hx [E, hornV, get14, partV, get_ints_none (show ¬ (0 ≤ (0 : Int) ∧ (0 : Int) < w.length) by omega)]
      ev [E, hornV, get14, partV, get9, get_int_ints (cs := w) (j := 0) (by omega) (by omega)])
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  obtain ⟨z, hz, hz0⟩ := eq_true hq
  have hw1 : 1 < w.length := by
    apply Classical.byContradiction; intro hw1
    ev_at hz [E, hornV, get14, get_ints_none (show ¬ (0 ≤ (1 : Int) ∧ (1 : Int) < w.length) by omega)]
  obtain ⟨z0, rfl, hR0, hR1, -, -, -, -, h0⟩ := look_eval c84 ok.good (w := iget w 1) (both := true) (a := R) (b := m) hz
    (by ev [E, hornV, get14, get_int_ints (cs := w) (j := 1) (by omega) (by omega)])
  obtain rfl : z0 = 0 := by ev_at hz0 []; exact hz0.symm
  obtain ⟨hq, rfl⟩ := require_some h
  obtain ⟨z, hz, hz1⟩ := eq_true hq
  have hw2 : 2 < w.length := by
    apply Classical.byContradiction; intro hw2
    ev_at hz [E, hornV, get14, get_ints_none (show ¬ (0 ≤ (2 : Int) ∧ (2 : Int) < w.length) by omega)]
  obtain ⟨z1, rfl, -, -, -, -, -, -, h1⟩ := look_eval c84 ok.good (w := iget w 2) (both := false) (a := R) (b := m) hz
    (by ev [E, hornV, get14, get_int_ints (cs := w) (j := 2) (by omega) (by omega)])
  obtain rfl : z1 = 1 := by ev_at hz1 []; exact hz1.symm
  obtain ⟨RN, rfl⟩ := Int.eq_ofNat_of_zero_le hR0
  have eR : ∀ σ, ev (nds H.ds) σ RN = !(ev (nds H.ds) σ (pget H.ps P).bad.toNat || ev (nds H.ds) σ H.out) := by
    intro σ
    have a0 := h0 σ
    have a1 := h1 σ
    have b := hm σ
    simp only [op, ite_true, ite_false, Bool.false_eq_true, Int.toNat_natCast] at a0 a1 b
    rw [show Int.toNat 0 = 0 from rfl, ok.ev_zero] at a0
    rw [show Int.toNat 1 = 1 from rfl, ok.ev_one] at a1
    rw [← b]
    revert a0 a1
    cases ev (nds H.ds) σ RN <;> cases ev (nds H.ds) σ m.toNat <;> simp
  cases hset : components.setOf.call [.int H.n, ints vs] with
  | none => ev_at hr [E, horn.hornRelation, c16, hset, hornV, cnfValue, partV, get5, get6, get7, get8, get9, get10, get11, get12, get13, get14, get15]
  | some s =>
    obtain ⟨-, rfl⟩ := setOf_some hset
    refine ⟨H.n, H.cs, H.S, H.O, VP ||| setN vs, KP, H.G &&& full H.n, H.ds, RN, ok.scope, ok.so,
      by rw [Nat.and_assoc, Nat.and_self], ok.shaped, by omega, ok.rel hP eVP eKP eR _, ?_⟩
    refine Option.some.inj (hr.symm.trans ?_)
    have eb : Op1.eval .bit (.int ((H.n : Int) + 1)) = some (.int ((2 : Int) ^ (H.n + 1))) := by
      have := op_bit (H.n + 1)
      simpa using this
    have e2 : (2 : Int) ^ (H.n + 1) + -2 = ((full H.n : Nat) : Int) := by
      have : ((2 ^ (H.n + 1) : Nat) : Int) = (2 : Int) ^ (H.n + 1) := by simp
      have := Nat.one_lt_two_pow (show H.n + 1 ≠ 0 by omega)
      unfold full; omega
    ev [eb, e2, op_meet, E, horn.hornRelation, c16, hset, hornV, cnfValue, relV, partV, eVP, eKP, op_join, get15, get5, get6, get7, get8, get9, get10, get11, get12,
      get13, get14]

end Cert.Horn
