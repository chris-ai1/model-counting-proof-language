import Horn.Proof.Sides
/-
The functions that read clauses through `sides`: `hornUpper`, `hornClause`, `hornForce`.
-/
namespace Cert.Horn
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Diagrams

set_option linter.unusedSimpArgs false

/-- In a model, a forced literal that is true in the least assignment is true. -/
theorem HornD.Ok.below {H : HornD} (ok : H.Ok) {σ : Assignment} (hm : cnf σ H.cs = true) {v : Nat} (hz : iget H.lit v ≠ 0)
    (ht : Cnf.lit (H.least σ) (iget H.lit v) = true) : Cnf.lit σ (iget H.lit v) = true := by
  obtain ⟨hfl, -, -, hcl⟩ := forcingOkB_facts ok.forcing
  refine least_below (ok := toGates_ok ok.gates ok.forcing) σ σ (fun _ _ => rfl) (fun y j hj => ?_) v hz ht
  simp only [toGates, List.mem_map] at hj
  obtain ⟨j0, hj0, rfl⟩ := hj
  have hy : y < H.forcing.length := lget_ne (List.ne_nil_of_mem hj0)
  obtain ⟨a, b⟩ := hcl y (by omega) j0 hj0
  have hj : j0.toNat < H.cs.length := by omega
  show clause σ (lget H.cs j0.toNat) = true
  rw [lget_eq hj]
  exact List.all_eq_true.mp hm _ (List.getElem_mem hj)

/-- In a model, a literal that is no head and is true is true in the least assignment. -/
theorem HornD.Ok.true_other {H : HornD} (ok : H.Ok) {σ : Assignment} (hm : cnf σ H.cs = true) {l : Int} (hl0 : l ≠ 0)
    (hln : l.natAbs ≤ H.n) (ht : Cnf.lit σ l = true) (hh : iget H.lit l.natAbs ≠ l) : Cnf.lit (H.least σ) l = true := by
  obtain ⟨hl, -, hlv⟩ := gatesOkB_facts ok.gates
  by_cases hz : iget H.lit l.natAbs = 0
  · rw [HornD.least, ok.free _ hz]; exact ht
  · have hneg : iget H.lit l.natAbs = -l := by rcases (hlv l.natAbs hln).1 with e | e | e <;> omega
    cases e : Cnf.lit (H.least σ) l
    · have t : Cnf.lit (H.least σ) (iget H.lit l.natAbs) = true := by rw [hneg, lit_neg hl0, e]; rfl
      have := ok.below hm hz t
      rw [hneg, lit_neg hl0, ht] at this
      cases this
    · rfl

theorem RowP.func {cs : List (List Int)} {G : Gates} {L fix func func' up : List Int} {out K K' : Nat} {ns : List Nd} {ps : List RPart}
    {σ : Assignment} (h : RowP cs G L fix func up out K ns ps σ)
    (h' : ev ns σ out = false → ∀ v < L.length,
      if K'.testBit v then ev ns σ (iget func' v).toNat = lit (G.least σ) (iget L v) else iget func' v = 0) :
    RowP cs G L fix func' up out K' ns ps σ :=
  ⟨h.model_out, h.model_up, h.fixed, h', h.model_bad, h.settled⟩

theorem promised7 {C : Calls} {t1 t2 t3 t4 t5 t6 t7 : Ty} {args : List Value} (h : Promised C [t1, t2, t3, t4, t5, t6, t7] args) :
    ∃ a b c d e f g, args = [a, b, c, d, e, f, g] ∧ t1.Ok C a ∧ t2.Ok C b ∧ t3.Ok C c ∧ t4.Ok C d ∧ t5.Ok C e ∧ t6.Ok C f ∧
      t7.Ok C g := by
  match args, h with
  | [a, b, c, d, e, f, g], h => exact ⟨a, b, c, d, e, f, g, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1⟩

variable {C : Calls} (hH : C[horn.Horn.invariant.pos]? = some horn.Horn.invariant.call)

theorem sides_eval {H : HornD} (ok : H.Ok) {c : List Int} (hsc : Scope H.n c) {skip : Int} {atoms ws : List Int}
    {args : Expr} {env : Env} {x : Value} {D : Calls} (hD : D[horn.sides.pos]? = some horn.sides.call)
    (h : (Expr.call horn.sides.pos args).eval D env = some x)
    (ha : args.eval D env = some (.list ⟨[hornV H, ints c, .int skip, ints atoms, ints ws]⟩)) :
    ∃ b lo up hd f, x = sidesV b lo up hd f ∧ SidesInv H skip c b lo up hd f := by
  rw [eval_call hD ha] at h
  exact sides_some ok hsc h

include hH in
theorem hornUpper_keeps : Keeps C horn.hornUpper horn.hornUpper.call := by
  intro args v ha h
  obtain ⟨x, y, z, u, a, b, c, rfl, hx, ⟨y, rfl⟩, ⟨i, rfl⟩, hat, hws, ⟨Z, rfl⟩, hw⟩ := promised7 ha
  obtain ⟨H, ok, rfl⟩ := (horn_iff hH).mp hx
  obtain ⟨atoms, rfl⟩ := (ints_ok _).mp hat
  obtain ⟨ws, rfl⟩ := (ints_ok _).mp hws
  obtain ⟨w, rfl⟩ := (ints_ok _).mp hw
  have cLook : horn.hornUpper.calls[horn.look.pos]? = some horn.look.call := rfl
  have cSides : horn.hornUpper.calls[horn.sides.pos]? = some horn.sides.call := rfl
  obtain ⟨hl, -, hlv⟩ := gatesOkB_facts ok.gates
  obtain ⟨-, hfx, hfn, hup, h2, hout, hv, -⟩ := gateShapedB_facts ok.shape
  let E (a b : Value) : Env := [hornV H, .int y, .int i, ints atoms, ints ws, .int Z, ints w, a, b]
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  obtain ⟨hq1, hq2⟩ := and_true hq
  have hy : 0 < y ∧ y ≤ H.n := by ev_at hq1 [horn.hornUpper, hornV, cnfValue, List.replicate]; omega
  obtain ⟨Y, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ y by omega)
  have hY : Y < H.lit.length := by omega
  have hz : iget H.lit Y ≠ 0 := by ev_at hq2 [horn.hornUpper, hornV, cnfValue, List.replicate, get_ints' hY]; exact hq2
  have eE : [hornV H, .int Y, .int i, ints atoms, ints ws, .int Z, ints w] ++ List.replicate horn.hornUpper.locals (Value.int 0) =
      E (.int 0) (.int 0) := by simp [E, horn.hornUpper, List.replicate]
  rw [eE] at h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  have hi : 0 ≤ i ∧ i < H.cs.length := by
    apply Classical.byContradiction; intro hi
    ev_at hx [E, hornV, cnfValue, get_cls_none hi]
  obtain ⟨I, rfl⟩ := Int.eq_ofNat_of_zero_le hi.1
  have hI : I < H.cs.length := by omega
  have hsc := ok.scope _ (List.mem_of_getElem? (lget_get hI))
  obtain ⟨b, lo, up, hd, f, rfl, inv⟩ := sides_eval ok hsc (skip := -iget H.lit Y) (atoms := atoms) (ws := ws) cSides hx
    (by ev [E, hornV, cnfValue, get_cls' hI, get_ints' hY])
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨-, rfl⟩ := require_some h1
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  obtain ⟨z1, hz1, hz2⟩ := eq_true hq
  have hw0 : 0 < w.length := by
    apply Classical.byContradiction; intro hw
    ev_at hz1 [E, hornV, get14, sidesV, get_ints_none (show ¬ (0 ≤ (0 : Int) ∧ (0 : Int) < w.length) by omega)]
  obtain rfl : z1 = .int 1 := Option.some.inj (hz2.symm.trans (by ev [E]))
  obtain ⟨r1, er1, hZ0, hZ1, -, -, -, -, he1⟩ := look_eval cLook ok.good ok.ffit (w := iget w 0) (both := false) (a := Z) (b := b) hz1
    (by ev [E, hornV, get14, sidesV, get0' hw0])
  cases er1
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  obtain ⟨z1, hz1, hz2⟩ := eq_true hq
  have hw1 : 1 < w.length := by
    apply Classical.byContradiction; intro hw
    ev_at hz1 [E, hornV, get14, sidesV, get_ints_none (show ¬ (0 ≤ (1 : Int) ∧ (1 : Int) < w.length) by omega)]
  obtain rfl : z1 = .int up := Option.some.inj (hz2.symm.trans (by ev [E, sidesV]))
  obtain ⟨r2, er2, -, -, -, -, -, -, he2⟩ := look_eval cLook ok.good ok.ffit (w := iget w 1) (both := true) (a := Z) (b := up) hz1
    (by ev [E, hornV, get14, sidesV, get_int_ints (cs := w) (j := 1) (by omega) (by omega)])
  cases er2
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  obtain rfl : x = ints H.up := Option.some.inj (hx.symm.trans (by ev [E, hornV, get12]))
  have huY : Y < H.up.length := by omega
  obtain ⟨x, i', bb, hx, -, -, -⟩ := put_some h (a := (H.up.map Value.int).toArray) (by simp [E, ints])
  have hw2 : 2 < w.length := by
    apply Classical.byContradiction; intro hw
    ev_at hx [E, hornV, get12, get14, get_ints' huY, get_ints_none (show ¬ (0 ≤ (2 : Int) ∧ (2 : Int) < w.length) by omega)]
  obtain ⟨U, rfl, -, -, -, -, hU0, hU1, he3⟩ := look_eval cLook ok.good ok.ffit (w := iget w 2) (both := true) (a := iget H.up Y) (b := Z) hx
    (by ev [E, hornV, get12, get14, get_int_ints (cs := w) (j := 2) (by omega) (by omega), get_ints' huY])
  have := put_step h (old := ints H.up) (i := Y) (x := .int U) (by simp [E]) (by ev [E]) hx (ints_put huY U)
  subst this
  refine (horn_iff hH).mpr ⟨{ H with up := H.up.set Y U }, ?_, ?_⟩
  · refine ⟨ok.nfit, ok.ffit, ok.nall, ok.fall, ok.scope, ok.so, ok.gates, ok.forcing, ok.nodes, ok.facts, ?_, ?_⟩
    · refine gateShapedB_funcs ok.shape rfl rfl (by simp) fun v' hv' => ?_
      have old := gateShapedB_func ok.shape hv'
      dsimp only at old ⊢
      simp only [funcB, iget_set huY] at old ⊢
      split
      · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at old ⊢
        exact ⟨⟨⟨old.1.1.1, by omega⟩, by omega⟩, old.2⟩
      · exact old
    · refine hornedB_iff.mpr fun r hr => ?_
      have row := hornedB_iff.mp ok.horned r hr
      refine row.up fun hm v' hv' h0 hlσ => ?_
      have old := row.model_up hm v' hv' h0 hlσ
      rw [iget_set huY]
      split
      · subst_vars
        have e3 := he3 (ofRow r)
        simp only [op, ite_true] at e3
        simp only [e3, old, Bool.true_and]
        -- z is true: the clause is true in the model, not by the other literal of y
        obtain ⟨l, hlc, hlt⟩ := List.any_eq_true.mp (List.all_eq_true.mp hm _ (List.mem_of_getElem? (lget_get hI)))
        obtain ⟨hl0, hln⟩ := hsc l hlc
        have hs : l ≠ -iget H.lit v' := by
          rintro rfl; rw [lit_neg hz, hlσ] at hlt; cases hlt
        by_cases hh : iget H.lit l.natAbs = l
        · have hu := inv.up r hr hm ⟨l, hlc, hs, hh, hlt⟩
          have e2 := he2 (ofRow r)
          simp only [op, ite_true, HornD.E] at e2 hu
          rw [hu] at e2
          revert e2; cases ev (nds H.ds) (ofRow r) Z.toNat <;> simp
        · have ht := ok.true_other hm hl0 hln hlt hh
          have hb : H.E (ofRow r) b = false := by
            cases e : H.E (ofRow r) b
            · rfl
            · have := (inv.body r hr (row.model_out hm)).mp e l hlc hs hh; rw [ht] at this; cases this
          have e1 := he1 (ofRow r)
          simp only [op, Bool.false_eq_true, ite_false, Int.toNat_one, ok.ev_one, HornD.E] at e1 hb
          rw [hb, Bool.or_false] at e1
          exact e1.symm
      · exact old
  · refine Option.some.inj (hr.symm.trans ?_)
    ev [E, horn.hornUpper, hornV, get5, get6, get7, get8, get9, get10, get11, get12, get13, get14, get15]

include hH in
theorem hornClause_keeps : Keeps C horn.hornClause horn.hornClause.call := by
  intro args v ha h
  obtain ⟨x, y, z, u, a, b, c, rfl, hx, ⟨i, rfl⟩, hat, hws, ⟨p, rfl⟩, ⟨X, rfl⟩, hw⟩ := promised7 ha
  obtain ⟨H, ok, rfl⟩ := (horn_iff hH).mp hx
  obtain ⟨atoms, rfl⟩ := (ints_ok _).mp hat
  obtain ⟨ws, rfl⟩ := (ints_ok _).mp hws
  obtain ⟨w, rfl⟩ := (ints_ok _).mp hw
  have cLook : horn.hornClause.calls[horn.look.pos]? = some horn.look.call := rfl
  have cVarsOf : horn.hornClause.calls[horn.varsOf.pos]? = some horn.varsOf.call := rfl
  have cSides : horn.hornClause.calls[horn.sides.pos]? = some horn.sides.call := rfl
  let E (a b c d e f : Value) : Env := [hornV H, .int i, ints atoms, ints ws, .int p, .int X, ints w, a, b, c, d, e, f]
  obtain ⟨env, h, hr⟩ := call_some h
  have eE : [hornV H, .int i, ints atoms, ints ws, .int p, .int X, ints w] ++ List.replicate horn.hornClause.locals (Value.int 0) =
      E (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) := by simp [E, horn.hornClause, List.replicate]
  rw [eE] at h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  have hi : 0 ≤ i ∧ i < H.cs.length := by
    apply Classical.byContradiction; intro hi
    ev_at hx [E, hornV, cnfValue, get_cls_none hi]
  obtain ⟨I, rfl⟩ := Int.eq_ofNat_of_zero_le hi.1
  have hI : I < H.cs.length := by omega
  obtain rfl : x = ints (lget H.cs I) := Option.some.inj (hx.symm.trans (by ev [E, hornV, cnfValue, get_cls' hI]))
  have hsc := ok.scope _ (List.mem_of_getElem? (lget_get hI))
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  obtain ⟨b, lo, up, hd, f, rfl, inv⟩ := sides_eval ok hsc (skip := 0) (atoms := atoms) (ws := ws) cSides hx (by ev [E])
  -- w[0]: x and up
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  obtain ⟨z1, hz1, hz2⟩ := eq_true hq
  have hw0 : 0 < w.length := by
    apply Classical.byContradiction; intro hw
    ev_at hz1 [E, hornV, get14, sidesV, get_ints_none (show ¬ (0 ≤ (0 : Int) ∧ (0 : Int) < w.length) by omega)]
  obtain rfl : z1 = .int 0 := Option.some.inj (hz2.symm.trans (by ev [E]))
  obtain ⟨r1, er1, hX0, hX1, -, -, -, -, he1⟩ := look_eval cLook ok.good ok.ffit (w := iget w 0) (both := true) (a := X) (b := up) hz1
    (by ev [E, hornV, get14, sidesV, get0' hw0])
  cases er1
  -- w[1]: x and body
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  obtain ⟨z1, hz1, hz2⟩ := eq_true hq
  have hw1 : 1 < w.length := by
    apply Classical.byContradiction; intro hw
    ev_at hz1 [E, hornV, get14, sidesV, get_ints_none (show ¬ (0 ≤ (1 : Int) ∧ (1 : Int) < w.length) by omega)]
  obtain rfl : z1 = .int X := Option.some.inj (hz2.symm.trans (by ev [E]))
  obtain ⟨r2, er2, -, -, -, -, -, -, he2⟩ := look_eval cLook ok.good ok.ffit (w := iget w 1) (both := true) (a := X) (b := b) hz1
    (by ev [E, hornV, get14, sidesV, get_int_ints (cs := w) (j := 1) (by omega) (by omega)])
  cases er2
  -- the part
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  obtain rfl : x = partsV H.ps := Option.some.inj (hx.symm.trans (by ev [E, hornV, get15]))
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  have hp : 0 ≤ p ∧ p < H.ps.length := by
    apply Classical.byContradiction; intro hp
    ev_at hx [E, get_parts_none hp]
  obtain ⟨P', rfl⟩ := Int.eq_ofNat_of_zero_le hp.1
  have hP : P' < H.ps.length := by omega
  obtain rfl : x = partV (pget H.ps P') := Option.some.inj (hx.symm.trans (by ev [E, get_parts hP]))
  -- w[2]: the new bad node
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  have hw2 : 2 < w.length := by
    apply Classical.byContradiction; intro hw
    ev_at hx [E, hornV, get14, partV, get_ints_none (show ¬ (0 ≤ (2 : Int) ∧ (2 : Int) < w.length) by omega)]
  obtain ⟨bad, rfl, -, -, -, -, hbad0, hbad1, he3⟩ := look_eval cLook ok.good ok.ffit (w := iget w 2) (both := false) (a := (pget H.ps P').bad)
    (b := X) hx (by ev [E, hornV, get14, partV, get_int_ints (cs := w) (j := 2) (by omega) (by omega)])
  -- where the body is not x, lo or the bad node is true
  obtain ⟨e1, h1, h⟩ := seq_some h
  have key : (∃ a12, e1 = E (ints (lget H.cs I)) (sidesV b lo up hd f) (partsV H.ps) (partV (pget H.ps P')) (.int bad) a12) ∧
      (X ≠ b → ∀ σ, H.E σ b = true → H.E σ lo = true ∨ H.E σ bad = true) := by
    rcases ite_some h1 with ⟨hc, h1⟩ | ⟨hc, h1⟩
    · have hne : X ≠ b := by ev_at hc [E, sidesV]; exact hc
      obtain ⟨e2, h3, h1⟩ := seq_some h1
      obtain ⟨x, hx, rfl⟩ := set_some h3
      have hw3 : 3 < w.length := by
        apply Classical.byContradiction; intro hw
        ev_at hx [E, hornV, get14, sidesV, get_ints_none (show ¬ (0 ≤ (3 : Int) ∧ (3 : Int) < w.length) by omega)]
      obtain ⟨m, rfl, -, -, -, -, -, -, he4⟩ := look_eval cLook ok.good ok.ffit (w := iget w 3) (both := false) (a := lo) (b := bad) hx
        (by ev [E, hornV, get14, sidesV, get_int_ints (cs := w) (j := 3) (by omega) (by omega)])
      obtain ⟨hq, rfl⟩ := require_some h1
      obtain ⟨z1, hz1, hz2⟩ := eq_true hq
      have hw4 : 4 < w.length := by
        apply Classical.byContradiction; intro hw
        ev_at hz1 [E, hornV, get14, sidesV, get_ints_none (show ¬ (0 ≤ (4 : Int) ∧ (4 : Int) < w.length) by omega)]
      obtain rfl : z1 = .int b := Option.some.inj (hz2.symm.trans (by ev [E, sidesV]))
      obtain ⟨r5, er5, -, -, -, -, -, -, he5⟩ := look_eval cLook ok.good ok.ffit (w := iget w 4) (both := true) (a := b) (b := m) hz1
        (by ev [E, hornV, get14, sidesV, get_int_ints (cs := w) (j := 4) (by omega) (by omega)])
      cases er5
      refine ⟨⟨.int m, by simp [E]⟩, fun _ σ hb => ?_⟩
      have e5 := he5 σ
      have e4 := he4 σ
      simp only [op, ite_true, Bool.false_eq_true, ite_false, HornD.E] at e5 e4 hb ⊢
      rw [hb, Bool.true_and, e4] at e5
      exact (Bool.or_eq_true _ _).mp e5.symm
    · have he : X = b := by ev_at hc [E, sidesV]; exact hc
      simp only [Stmt.exec, Option.some.injEq] at h1
      subst h1
      exact ⟨⟨.int 0, rfl⟩, fun hne => absurd he hne⟩
  obtain ⟨⟨a12, rfl⟩, hkey⟩ := key
  obtain ⟨-, -, hb0, hb1⟩ := ok.partB hP
  have hX' : ∀ r ∈ table H.n, cnf (ofRow r) H.cs = true → H.E (ofRow r) X = false := by
    intro r hr hm
    have row := hornedB_iff.mp ok.horned r hr
    cases eX : H.E (ofRow r) X
    · rfl
    · exfalso
      have e1 := he1 (ofRow r)
      have e2 := he2 (ofRow r)
      simp only [op, ite_true, HornD.E, Int.toNat_zero, ok.ev_zero] at e1 e2 eX
      rw [eX, Bool.true_and] at e1 e2
      -- the body is true, and up is false
      obtain ⟨l, hlc, hlt⟩ := List.any_eq_true.mp (List.all_eq_true.mp hm _ (List.mem_of_getElem? (lget_get hI)))
      obtain ⟨hl0, hln⟩ := hsc l hlc
      by_cases hh : iget H.lit l.natAbs = l
      · have hu := inv.up r hr hm ⟨l, hlc, hl0, hh, hlt⟩
        simp only [HornD.E] at hu
        rw [hu] at e1; cases e1
      · have ht := ok.true_other hm hl0 hln hlt hh
        have := (inv.body r hr (row.model_out hm)).mp (by simp only [HornD.E]; exact e2.symm) l hlc hl0 hh
        rw [ht] at this; cases this
  obtain ⟨VP, KP, eVP, eKP, ok'⟩ := ok.add hP hI hbad0 hbad1
    (fun r hr hm => by
      have e3 := he3 (ofRow r)
      simp only [op, Bool.false_eq_true, ite_false] at e3
      rw [e3, (hornedB_iff.mp ok.horned r hr |>.part hP).model hm]
      have := hX' r hr hm; simp only [HornD.E] at this; rw [this]; rfl)
    (fun r hr hb ho => by
      have e3 := he3 (ofRow r)
      simp only [op, Bool.false_eq_true, ite_false] at e3
      rw [e3, Bool.or_eq_false_iff] at hb
      refine ⟨hb.1, ?_⟩
      cases eb : H.E (ofRow r) b
      · -- the body is false: a literal that is no head is true
        have : ∃ l ∈ lget H.cs I, l ≠ 0 ∧ iget H.lit l.natAbs ≠ l ∧ Cnf.lit (H.least (ofRow r)) l = true := by
          apply Classical.byContradiction; intro hno
          have a : ∀ l ∈ lget H.cs I, l ≠ 0 → iget H.lit l.natAbs ≠ l → Cnf.lit (H.least (ofRow r)) l = false :=
            fun l hl h0 hh => by
              cases e : Cnf.lit (H.least (ofRow r)) l
              · rfl
              · exact absurd ⟨l, hl, h0, hh, e⟩ hno
          have := (inv.body r hr ho).mpr a
          rw [eb] at this; cases this
        obtain ⟨l, hlc, -, -, ht⟩ := this
        exact clause_of hlc ht
      · by_cases hne : X = b
        · subst hne; simp only [HornD.E] at eb; rw [eb] at hb; cases hb.2
        · rcases hkey hne (ofRow r) eb with a | a
          · obtain ⟨l, hlc, -, -, ht⟩ := inv.lo r hr ho a
            exact clause_of hlc ht
          · simp only [HornD.E, e3, hb.1, hb.2] at a; cases a)
  have := put_step h (old := partsV H.ps) (i := P') (x := partV ⟨(VP ||| setN (lget H.cs I) : Nat), (KP ||| 2 ^ I : Nat), bad⟩)
    (by simp [E]) (by ev [E]) (by ev [E, partV, eVP, eKP, cVarsOf, varsOf_run, op_join, join_pow]) (parts_put hP _)
  subst this
  refine (horn_iff hH).mpr ⟨_, ok', ?_⟩
  refine Option.some.inj (hr.symm.trans ?_)
  ev [E, horn.hornClause, hornV, get5, get6, get7, get8, get9, get10, get11, get12, get13, get14, get15]

theorem get_int_cls' {cs : List (List Int)} {k : Nat} (h : ¬ k < cs.length) : Op2.eval .get (cls cs) (.int k) = none :=
  get_cls_none (by omega)

include hH in
theorem hornForce_keeps : Keeps C horn.hornForce horn.hornForce.call := by
  intro args v ha h
  obtain ⟨x, y, z, u, a, rfl, hx, ⟨y, rfl⟩, hat, hws, hors⟩ := promised5 ha
  obtain ⟨H, ok, rfl⟩ := (horn_iff hH).mp hx
  obtain ⟨atoms, rfl⟩ := (cls_ok _).mp hat
  obtain ⟨ws, rfl⟩ := (cls_ok _).mp hws
  obtain ⟨ors, rfl⟩ := (ints_ok _).mp hors
  have cLook : horn.hornForce.calls[horn.look.pos]? = some horn.look.call := rfl
  have cSides : horn.hornForce.calls[horn.sides.pos]? = some horn.sides.call := rfl
  obtain ⟨hl, -, hlv⟩ := gatesOkB_facts ok.gates
  obtain ⟨hfl, -, -, hcl⟩ := forcingOkB_facts ok.forcing
  obtain ⟨-, hfx, hfn, hup, h2, hout, hv, -⟩ := gateShapedB_facts ok.shape
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  obtain rfl : x = cnfValue H.n H.cs := Option.some.inj (hx.symm.trans (by ev [horn.hornForce, hornV, List.replicate]))
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  have hy : 0 < y ∧ y ≤ H.n := by ev_at hq [horn.hornForce, cnfValue, List.replicate]; omega
  obtain ⟨Y, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ y by omega)
  have hY : Y < H.lit.length := by omega
  have hYf : Y < H.forcing.length := by omega
  let E (a b c d : Value) : Env := [hornV H, .int Y, cls atoms, cls ws, ints ors, cnfValue H.n H.cs, a, b, c, d, .int 0]
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  obtain ⟨hq1, -⟩ := and_true hq
  have hz : iget H.lit Y ≠ 0 := by ev_at hq1 [horn.hornForce, hornV, List.replicate, get_ints' hY]; exact hq1
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  obtain rfl : x = ints (lget H.forcing Y) := Option.some.inj (hx.symm.trans (by
    ev [horn.hornForce, hornV, List.replicate, get5, get_cls' hYf]))
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  obtain rfl : x = .int 0 := Option.some.inj (hx.symm.trans (by ev []))
  have eE : ((([hornV H, .int Y, cls atoms, cls ws, ints ors] ++ List.replicate horn.hornForce.locals (Value.int 0)).set 5
      (cnfValue H.n H.cs)).set 6 (ints (lget H.forcing Y))).set 7 (.int 0) =
      E (ints (lget H.forcing Y)) (.int 0) (.int 0) (.int 0) := by simp [E, horn.hornForce, List.replicate]
  rw [eE] at h
  generalize hcls : lget H.forcing Y = cl at *
  have hJ : ∀ k < cl.length, 0 ≤ iget cl k ∧ iget cl k < H.cs.length := fun k hk =>
    hcl Y (by omega) _ (by rw [hcls]; exact iget_mem hk)
  let G := toGates H.cs H.lit H.forcing H.order H.place
  let F (r : List Bool) (k : Nat) : Prop := ∃ j < k, G.fire (H.least (ofRow r)) Y (lget H.cs (iget cl j).toNat) = true
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨u, a8, a9, rfl, hu0, hu1, hu⟩ := loop_inv (n := cl.length)
    (fun k e => ∃ u a b, e = E (ints cl) (.int u) a b ∧ 0 ≤ u ∧ u < H.ds.length ∧
      ∀ r ∈ table H.n, ev (nds H.ds) (ofRow r) H.out = false → (H.E (ofRow r) u = true ↔ F r k))
    h1 (by ev [E]) ⟨0, _, _, rfl, by omega, by omega, fun r _ _ => by
      simp only [HornD.E, Int.toNat_zero, ok.ev_zero, Bool.false_eq_true, false_iff]
      rintro ⟨j, hj, -⟩; omega⟩ (by
      rintro k e e' hk ⟨u, a, b, rfl, hu0, hu1, hu⟩ h
      obtain ⟨j0, j1⟩ := hJ k hk
      have eE : (E (ints cl) (.int u) a b).set 8 (.int k) = E (ints cl) (.int u) (.int k) b := by simp [E]
      rw [eE] at h
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨x, hx, rfl⟩ := set_some h1
      have hka : k < atoms.length := by
        apply Classical.byContradiction; intro hka
        ev_at hx [E, hornV, cnfValue, get_ints' hk, get_int_cls j0 j1, get_ints' hY, get_int_cls' hka]
      have hkw : k < ws.length := by
        apply Classical.byContradiction; intro hkw
        ev_at hx [E, hornV, cnfValue, get_ints' hk, get_int_cls j0 j1, get_ints' hY, get_cls' hka, get_int_cls' hkw]
      have hsc := ok.scope _ (List.mem_of_getElem? (lget_get (show (iget cl k).toNat < H.cs.length by omega)))
      obtain ⟨b', lo, up, hd, f, rfl, inv⟩ := sides_eval ok hsc (skip := iget H.lit Y) (atoms := lget atoms k) (ws := lget ws k)
        cSides hx (by ev [E, hornV, cnfValue, get_ints' hk, get_int_cls j0 j1, get_ints' hY, get_cls' hka, get_cls' hkw])
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨hq, rfl⟩ := require_some h1
      have hd0 : hd = 0 := by ev_at hq [E, sidesV]; exact hq
      subst hd0
      obtain ⟨x, hx, rfl⟩ := set_some h
      have hko : k < ors.length := by
        apply Classical.byContradiction; intro hko
        ev_at hx [E, hornV, get14, sidesV, get_ints_none (show ¬ (0 ≤ (k : Int) ∧ (k : Int) < ors.length) by omega)]
      obtain ⟨u', rfl, -, -, -, -, hu'0, hu'1, he⟩ := look_eval cLook ok.good ok.ffit (w := iget ors k) (both := false) (a := u) (b := b') hx
        (by ev [E, hornV, get14, sidesV, get_ints' hko])
      refine ⟨u', .int k, sidesV b' lo up 0 f, by simp [E], hu'0, hu'1, fun r hr ho => ?_⟩
      have e := he (ofRow r)
      simp only [op, Bool.false_eq_true, ite_false] at e
      simp only [HornD.E] at hu ⊢
      rw [e, Bool.or_eq_true, hu r hr ho]
      have hb : H.E (ofRow r) b' = true ↔ G.fire (H.least (ofRow r)) Y (lget H.cs (iget cl k).toNat) = true := by
        rw [inv.body r hr ho]
        simp only [Gates.fire, G, toGates, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
        constructor
        · intro a l hl
          by_cases e : l = iget H.lit Y
          · exact .inl e
          · exact .inr (a l hl e (inv.heads rfl l hl e))
        · intro a l hl hs _
          exact (a l hl).resolve_left hs
      simp only [HornD.E] at hb
      rw [hb]
      constructor
      · rintro (⟨j, hj, hf⟩ | hf)
        · exact ⟨j, by omega, hf⟩
        · exact ⟨k, by omega, hf⟩
      · rintro ⟨j, hj, hf⟩
        by_cases e : j = k
        · subst e; exact .inr hf
        · exact .inl ⟨j, by omega, hf⟩)
  -- the function of y
  have hdef : ∀ r ∈ table H.n, ev (nds H.ds) (ofRow r) H.out = false →
      H.E (ofRow r) u = Cnf.lit (H.least (ofRow r)) (iget H.lit Y) := by
    intro r hr ho
    have hg := least_gate (ok := toGates_ok ok.gates ok.forcing) (σ := ofRow r) (y := Y) hz
    apply Bool.eq_iff_iff.mpr
    rw [hu r hr ho]
    show F r cl.length ↔ Cnf.lit (G.least (ofRow r)) (G.forced Y) = true
    rw [hg]
    simp only [F, G, toGates, hcls, List.mem_map]
    constructor
    · rintro ⟨j, hj, hf⟩
      exact ⟨_, ⟨_, iget_mem hj, rfl⟩, hf⟩
    · rintro ⟨_, ⟨j0, hj0, rfl⟩, hf⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj0
      exact ⟨k, hk, by rw [iget_eq hk]; exact hf⟩
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  obtain rfl : x = ints H.func := Option.some.inj (hx.symm.trans (by ev [E, hornV, get11]))
  have hfY : Y < H.func.length := by omega
  have := put_step h (old := ints H.func) (i := Y) (x := .int u) (by simp [E]) (by ev [E]) (by ev [E]) (ints_put hfY u)
  subst this
  obtain ⟨U, rfl⟩ := Int.eq_ofNat_of_zero_le hu0
  refine (horn_iff hH).mpr ⟨{ H with K := H.K ||| 2 ^ Y, func := H.func.set Y U }, ?_, ?_⟩
  · refine ⟨ok.nfit, ok.ffit, ok.nall, ok.fall, ok.scope, ok.so, ok.gates, ok.forcing, ok.nodes, ok.facts, ?_, ?_⟩
    · refine gateShapedB_funcs ok.shape rfl (by simp) rfl fun v' hv' => ?_
      have old := gateShapedB_func ok.shape hv'
      dsimp only at old ⊢
      simp only [funcB, iget_set hfY] at old ⊢
      split
      · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at old ⊢
        exact ⟨⟨⟨⟨by omega, by omega⟩, old.1.1.2⟩, old.1.2⟩, old.2⟩
      · exact old
    · refine hornedB_iff.mpr fun r hr => ?_
      have row := hornedB_iff.mp ok.horned r hr
      refine row.func fun ho v' hv' => ?_
      have old := row.defined ho v' hv'
      rw [iget_set hfY, Nat.testBit_or, Nat.testBit_two_pow]
      by_cases e : v' = Y
      · subst e
        simp only [decide_true, Bool.or_true, ite_true]
        have := hdef r hr ho
        simp only [HornD.E, Int.toNat_natCast] at this
        exact this
      · have e' : decide (Y = v') = false := by simp; omega
        simp only [e', Bool.or_false, ifn e]
        exact old
  · refine Option.some.inj (hr.symm.trans ?_)
    ev [E, horn.hornForce, hornV, get5, get6, get7, get8, get9, get10, get11, get12, get13, get14, get15, join_pow]

end Cert.Horn
