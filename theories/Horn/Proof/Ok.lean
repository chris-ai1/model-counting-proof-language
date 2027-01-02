import Horn.Proof.More
/-
What the type `Horn` promises about data.
-/
namespace Cert.Horn
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Diagrams

set_option linter.unusedSimpArgs false

/-- A `Horn` as the proofs see it. -/
structure HornD where
  n : Nat
  cs : List (List Int)
  S : Nat
  O : Nat
  lit : List Int
  G : Nat
  forcing : List (List Int)
  order : List Int
  place : List Int
  fix : List Int
  out : Nat
  K : Nat
  func : List Int
  up : List Int
  ds : List Raw
  fs : List RFact
  ps : List RPart
  /-- `ds` and `fs`, in pieces -/
  np : Pieces Raw
  fp : Pieces RFact

def hornV (h : HornD) : Value :=
  .list #[cnfValue h.n h.cs, .int h.S, .int h.O, ints h.lit, .int h.G, cls h.forcing, ints h.order, ints h.place, ints h.fix,
    .int h.out, .int h.K, ints h.func, ints h.up, piecesV nodeV h.np, piecesV factV h.fp, partsV h.ps]

/-- The gates of a Horn, as `Math.lean` has them. -/
def HornD.gates (h : HornD) : Gates := toGates h.cs h.lit h.forcing h.order h.place

/-- The invariant of `Horn`, with the checks of the library as they are. -/
structure HornD.Ok (h : HornD) : Prop where
  nfit : h.np.fit = true
  ffit : h.fp.fit = true
  nall : h.np.all = h.ds
  fall : h.fp.all = h.fs
  scope : InScope h.n h.cs
  so : h.S &&& h.O = h.S
  gates : gatesOkB h.n h.lit h.G = true
  forcing : forcingOkB h.n h.cs h.lit h.forcing h.order h.place = true
  nodes : nodesOkB h.n h.lit h.ds 0 = true
  facts : factsOkB h.ds h.fs 0 = true
  shape : gateShapedB h.n h.lit h.fix h.out h.func h.up h.ds.length h.ps = true
  horned : hornedB h.n h.cs h.lit h.forcing h.order h.place h.fix h.out h.K h.func h.up h.ds h.ps = true

def IsHorn (v : Value) : Prop := ∃ h : HornD, h.Ok ∧ v = hornV h

variable {C : Calls}

theorem nodesR_ok (v : Value) : horn.Nodes.Ok C v ↔ ∃ p, v = piecesV nodeV p := pieces_ok node_ok v
theorem factsR_ok (v : Value) : horn.Facts.Ok C v ↔ ∃ p, v = piecesV factV p := pieces_ok fact_ok v

theorem horn_iff (hC : C[horn.Horn.invariant.pos]? = some horn.Horn.invariant.call) {v : Value} : horn.Horn.Ok C v ↔ IsHorn v := by
  have cWellFormed : horn.Horn.invariant.calls[cnf.wellFormed.pos]? = some cnf.wellFormed.call := rfl
  have cNodeList : horn.Horn.invariant.calls[horn.nodeList.pos]? = some horn.nodeList.call := rfl
  have cFactList : horn.Horn.invariant.calls[horn.factList.pos]? = some horn.factList.call := rfl
  have cNodesFit : horn.Horn.invariant.calls[horn.nodesFit.pos]? = some horn.nodesFit.call := rfl
  have cFactsFit : horn.Horn.invariant.calls[horn.factsFit.pos]? = some horn.factsFit.call := rfl
  have cGatesOk : horn.Horn.invariant.calls[horn.gatesOk.pos]? = some horn.gatesOk.call := rfl
  have cForcingOk : horn.Horn.invariant.calls[horn.forcingOk.pos]? = some horn.forcingOk.call := rfl
  have cNodesOk : horn.Horn.invariant.calls[horn.nodesOk.pos]? = some horn.nodesOk.call := rfl
  have cFactsOk : horn.Horn.invariant.calls[horn.factsOk.pos]? = some horn.factsOk.call := rfl
  have cGateShaped : horn.Horn.invariant.calls[horn.gateShaped.pos]? = some horn.gateShaped.call := rfl
  have cHorned : horn.Horn.invariant.calls[horn.horned.pos]? = some horn.horned.call := rfl
  constructor
  · rintro ⟨⟨x1, _, rfl, hF, x2, _, e1, ⟨S, rfl⟩, x3, _, e2, ⟨O, rfl⟩, x4, _, e3, hlit, x5, _, e4, ⟨G, rfl⟩, x6, _, e5, hforcing, x7, _, e6, horder, x8, _, e7, hplace, x9, _, e8, hfix, x10, _, e9, ⟨out, rfl⟩, x11, _, e10, ⟨K, rfl⟩, x12, _, e11, hfunc, x13, _, e12, hup, x14, _, e13, hds, x15, _, e14, hfs, x16, _, e15, hps, e16⟩, _, _, hr, e17, h⟩
    cases e1; cases e2; cases e3; cases e4; cases e5; cases e6; cases e7; cases e8; cases e9; cases e10; cases e11; cases e12; cases e13; cases e14; cases e15; cases e16; cases e17;
    cases hC.symm.trans hr
    obtain ⟨_, h1, h⟩ := call_some h
    cases h1
    obtain ⟨n, cs, rfl⟩ := cnf_ok.mp hF
    obtain ⟨lit, rfl⟩ := (ints_ok _).mp hlit
    obtain ⟨forcing, rfl⟩ := (cls_ok _).mp hforcing
    obtain ⟨order, rfl⟩ := (ints_ok _).mp horder
    obtain ⟨place, rfl⟩ := (ints_ok _).mp hplace
    obtain ⟨fix, rfl⟩ := (ints_ok _).mp hfix
    obtain ⟨func, rfl⟩ := (ints_ok _).mp hfunc
    obtain ⟨up, rfl⟩ := (ints_ok _).mp hup
    obtain ⟨np, rfl⟩ := (nodesR_ok _).mp hds
    obtain ⟨fp, rfl⟩ := (factsR_ok _).mp hfs
    obtain ⟨ps, rfl⟩ := (parts_ok _).mp hps
    obtain ⟨h, h12⟩ := and_true h
    obtain ⟨h, h11⟩ := and_true h
    obtain ⟨h, h10⟩ := and_true h
    obtain ⟨h, h9⟩ := and_true h
    obtain ⟨h, h8⟩ := and_true h
    obtain ⟨h, h7⟩ := and_true h
    obtain ⟨h, h6⟩ := and_true h
    obtain ⟨h, h5⟩ := and_true h
    obtain ⟨h, h4⟩ := and_true h
    obtain ⟨h, h3⟩ := and_true h
    obtain ⟨h1, h2⟩ := and_true h
    rw [eval_call cWellFormed (vs := [cnfValue n cs]) rfl, wellFormed_run] at h1
    obtain ⟨n, rfl, hc⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj h1))
    obtain ⟨S, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h2)
    obtain ⟨O, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h3)
    have hSO := subset_some h4 rfl rfl
    have hG : 0 ≤ G := by
      apply Classical.byContradiction; intro hG
      rw [eval_call cGatesOk (vs := [.int n, ints lit, .int G]) (by ev [cnfValue]), gatesOk_neg _ _ (by omega)] at h5
      cases h5
    obtain ⟨G, rfl⟩ := Int.eq_ofNat_of_zero_le hG
    rw [eval_call cGatesOk (vs := [.int n, ints lit, .int G]) (by ev [cnfValue]), gatesOk_run] at h5
    have hg := Value.bool.inj (Option.some.inj h5)
    have hl := (gatesOkB_facts hg).1
    rw [eval_call cForcingOk (vs := [cnfValue n cs, ints lit, cls forcing, ints order, ints place]) rfl, forcingOk_run hc] at h6
    have hf := Value.bool.inj (Option.some.inj h6)
    rw [eval_call cNodesFit (vs := [piecesV nodeV np]) rfl, nodesFit_run] at h7
    have hnf := Value.bool.inj (Option.some.inj h7)
    rw [eval_call cFactsFit (vs := [piecesV factV fp]) rfl, factsFit_run] at h8
    have hff := Value.bool.inj (Option.some.inj h8)
    rw [eval_call cNodesOk (vs := [.int n, ints lit, nodesV np.all, .int (0 : Nat)]) (by ev [cnfValue, cNodeList, nodeList_run]), nodesOk_run hl] at h9
    have hn := Value.bool.inj (Option.some.inj h9)
    rw [eval_call cFactsOk (vs := [nodesV np.all, factsV fp.all, .int (0 : Nat)]) (by ev [cNodeList, nodeList_run, cFactList, factList_run]),
      factsOk_run (by omega)] at h10
    have hfa := Value.bool.inj (Option.some.inj h10)
    have hsz := Pieces.size_eq hnf
    have hOK : 0 ≤ out ∧ 0 ≤ K := by
      apply Classical.byContradiction; intro hneg
      rw [eval_call cGateShaped (vs := [.int n, ints lit, ints fix, .int out, .int K, ints func, ints up, .int np.size, partsV ps])
        (by ev [cnfValue, piecesV]), gateShaped_neg _ _ _ _ _ _ _ (by omega)] at h11
      cases h11
    obtain ⟨out, rfl⟩ := Int.eq_ofNat_of_zero_le hOK.1
    obtain ⟨K, rfl⟩ := Int.eq_ofNat_of_zero_le hOK.2
    rw [eval_call cGateShaped (vs := [.int n, ints lit, ints fix, .int out, .int K, ints func, ints up, .int (np.all.length : Nat), partsV ps])
      (by ev [cnfValue, piecesV, hsz]), gateShaped_run] at h11
    have hsh := Value.bool.inj (Option.some.inj h11)
    have hs := nodesOkB_shaped hn (gateShapedB_facts hsh).2.2.2.2.1
    rw [eval_call cHorned (vs := [cnfValue n cs, ints lit, cls forcing, ints order, ints fix, .int out, .int K, ints func, ints up, nodesV np.all,
      partsV ps]) (by ev [cNodeList, nodeList_run]), horned_run (place := place) hc hg hf hs hsh] at h12
    exact ⟨⟨n, cs, S, O, lit, G, forcing, order, place, fix, out, K, func, up, np.all, fp.all, ps, np, fp⟩,
      ⟨hnf, hff, rfl, rfl, hc, hSO, hg, hf, hn, hfa, hsh, Value.bool.inj (Option.some.inj h12)⟩, rfl⟩
  · rintro ⟨⟨n, cs, S, O, lit, G, forcing, order, place, fix, out, K, func, up, ds, fs, ps, np, fp⟩,
      ⟨hnf, hff, hna, hfa', hc, hSO, hg, hf, hn, hfa, hsh, hh⟩, rfl⟩
    dsimp only at hnf hff hna hfa' hc hSO hg hf hn hfa hsh hh
    subst hna hfa'
    have hl := (gatesOkB_facts hg).1
    have hs := nodesOkB_shaped hn (gateShapedB_facts hsh).2.2.2.2.1
    have hsz := Pieces.size_eq hnf
    refine ⟨⟨_, _, rfl, cnf_ok.mpr ⟨_, _, rfl⟩, _, _, rfl, ⟨_, rfl⟩, _, _, rfl, ⟨_, rfl⟩, _, _, rfl, (ints_ok _).mpr ⟨_, rfl⟩, _, _, rfl, ⟨_, rfl⟩, _, _, rfl, (cls_ok _).mpr ⟨_, rfl⟩, _, _, rfl, (ints_ok _).mpr ⟨_, rfl⟩, _, _, rfl, (ints_ok _).mpr ⟨_, rfl⟩, _, _, rfl, (ints_ok _).mpr ⟨_, rfl⟩, _, _, rfl, ⟨_, rfl⟩, _, _, rfl, ⟨_, rfl⟩, _, _, rfl, (ints_ok _).mpr ⟨_, rfl⟩, _, _, rfl, (ints_ok _).mpr ⟨_, rfl⟩, _, _, rfl, (nodesR_ok _).mpr ⟨_, rfl⟩, _, _, rfl, (factsR_ok _).mpr ⟨_, rfl⟩, _, _, rfl, (parts_ok _).mpr ⟨_, rfl⟩, rfl⟩, _, _, hC, rfl, call_run rfl ?_⟩
    refine and_eval (and_eval (and_eval (and_eval (and_eval (and_eval (and_eval (and_eval (and_eval (and_eval (and_eval ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · rw [eval_call cWellFormed (vs := [cnfValue n cs]) rfl, wellFormed_run, wellFormedB_iff.mpr ⟨n, rfl, hc⟩]
    · exact le_eval rfl rfl (Int.natCast_nonneg _)
    · exact le_eval rfl rfl (Int.natCast_nonneg _)
    · exact subset_eval hSO rfl rfl
    · rw [eval_call cGatesOk (vs := [.int n, ints lit, .int G]) (by ev [cnfValue]), gatesOk_run, hg]
    · rw [eval_call cForcingOk (vs := [cnfValue n cs, ints lit, cls forcing, ints order, ints place]) rfl, forcingOk_run hc, hf]
    · rw [eval_call cNodesFit (vs := [piecesV nodeV np]) rfl, nodesFit_run, hnf]
    · rw [eval_call cFactsFit (vs := [piecesV factV fp]) rfl, factsFit_run, hff]
    · rw [eval_call cNodesOk (vs := [.int n, ints lit, nodesV np.all, .int (0 : Nat)]) (by ev [cnfValue, cNodeList, nodeList_run]), nodesOk_run hl]
      exact congrArg _ (congrArg _ hn)
    · rw [eval_call cFactsOk (vs := [nodesV np.all, factsV fp.all, .int (0 : Nat)]) (by ev [cNodeList, nodeList_run, cFactList, factList_run]),
        factsOk_run (by omega)]
      exact congrArg _ (congrArg _ hfa)
    · rw [eval_call cGateShaped (vs := [.int n, ints lit, ints fix, .int out, .int K, ints func, ints up, .int (np.all.length : Nat), partsV ps])
        (by ev [cnfValue, piecesV, hsz]), gateShaped_run]
      exact congrArg _ (congrArg _ hsh)
    · rw [eval_call cHorned (vs := [cnfValue n cs, ints lit, cls forcing, ints order, ints fix, .int out, .int K, ints func, ints up, nodesV np.all,
        partsV ps]) (by ev [cNodeList, nodeList_run]), horned_run (place := place) hc hg hf hs hsh]
      exact congrArg _ (congrArg _ hh)

end Cert.Horn
