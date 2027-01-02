import Horn.Proof.Pieces
/-
What `hornFacts` checks of the new facts: `factOf`, `side`, and `newFactOk`, which checks what `factOk` does, with the nodes
and the facts in pieces.
-/
namespace Cert.Horn
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Diagrams

set_option linter.unusedSimpArgs false

variable {C : Calls}

theorem rget_append {ds ms : List Raw} {i : Nat} (h : i < ds.length) : rget (ds ++ ms) i = rget ds i := by
  unfold rget; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem fget_append {fs more : List RFact} {i : Nat} (h : i < fs.length) : fget (fs ++ more) i = fget fs i := by
  unfold fget; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem fget_append_right {fs more : List RFact} {i : Nat} (h : fs.length ≤ i) : fget (fs ++ more) i = fget more (i - fs.length) := by
  unfold fget; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem factOf_some {fp : Pieces RFact} (hf : fp.fit = true) {more : List RFact} {i : Int} {y : Value}
    (h : horn.factOf.call [piecesV factV fp, factsV more, .int i] = some y) :
    ∃ k : Nat, i = k ∧ k < fp.all.length + more.length ∧ y = factV (fget (fp.all ++ more) k) := by
  have cFactAt : horn.factOf.calls[horn.factAt.pos]? = some horn.factAt.call := rfl
  have hsz := Pieces.size_eq hf
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, -, rfl⟩ := set_some h1
  rcases ite_some h with ⟨hc, h⟩ | ⟨hc, h⟩
  · obtain ⟨x, hx, rfl⟩ := set_some h
    rw [eval_call cFactAt (vs := [piecesV factV fp, .int i]) (by ev [horn.factOf, List.replicate])] at hx
    obtain ⟨k, rfl, hk, rfl⟩ := factAt_some hf hx
    refine ⟨k, rfl, by omega, ?_⟩
    ev_at hr [horn.factOf, List.replicate]
    rw [← hr, fget_append hk]
  · obtain ⟨x, hx, rfl⟩ := set_some h
    have hi : ¬ i < fp.all.length := by ev_at hc [horn.factOf, List.replicate, piecesV, hsz]; omega
    obtain ⟨m, hm, a, ha, rfl⟩ := map_get (f := factV) (xs := more) (i := .int (i + -(fp.all.length : Int)))
      (by ev_at hx [horn.factOf, List.replicate, piecesV, hsz, factsV]; rw [op_get]; exact hx)
    obtain ⟨hml, ea⟩ := fget_of ha
    refine ⟨fp.all.length + m, by have := Value.int.inj hm; omega, by omega, ?_⟩
    ev_at hr [horn.factOf, List.replicate]
    rw [← hr, fget_append_right (by omega), Nat.add_sub_cancel_left, ea]

theorem side_run (ds : List Raw) (a : Nat) (v : Int) (t : Bool) :
    horn.side.call [nodeV (rget ds a), .int a, .int v, .bool t] = some (.int (belowI ds a v t)) := by
  have e : ds.getD a (0, 0, 0) = rget ds a := rfl
  unfold horn.side.call Fn.run horn.side belowI
  rw [e]
  by_cases e : (rget ds a).1 = v
  · cases t <;> ev [Stmt.exec, List.replicate, update, Value.put, node0, node1, node2, e]
  · cases t <;> ev [Stmt.exec, List.replicate, update, Value.put, node0, node1, node2, e]

/-- If `newFactOk` says yes for fact `k` of `more`, `factOk` does for it after the facts. -/
theorem newFactOk_true {np : Pieces Raw} {fp : Pieces RFact} (hnf : np.fit = true) (hff : fp.fit = true) {more : List RFact} {k : Nat}
    (hk : k < more.length) (h : horn.newFactOk.call [piecesV nodeV np, piecesV factV fp, factsV more, .int k] = some (.bool true)) :
    factOkB np.all (fp.all ++ more) (fp.all.length + k) = true := by
  have cFactOf : horn.newFactOk.calls[horn.factOf.pos]? = some horn.factOf.call := rfl
  have cNodeAt : horn.newFactOk.calls[horn.nodeAt.pos]? = some horn.nodeAt.call := rfl
  have cSide : horn.newFactOk.calls[horn.side.pos]? = some horn.side.call := rfl
  have hns := Pieces.size_eq hnf
  have hfs := Pieces.size_eq hff
  have gs := get_facts hk
  have es : fget (fp.all ++ more) (fp.all.length + k) = fget more k := by
    rw [fget_append_right (by omega), Nat.add_sub_cancel_left]
  unfold factOkB
  rw [es]
  generalize fget more k = s at gs ⊢
  obtain ⟨both, a, b, v, r, lo, hi⟩ := s
  obtain ⟨env, h, hr⟩ := call_some h
  rw [show horn.newFactOk.locals = 12 from rfl] at h
  simp only [List.replicate, List.cons_append, List.nil_append] at h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨y, hy, rfl⟩ := set_some h1
  obtain rfl : y = factV ⟨both, a, b, v, r, lo, hi⟩ := by ev_at hy [horn.newFactOk, List.replicate, gs]; exact hy.symm
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨y, hy, rfl⟩ := set_some h1
  ev_at hy [horn.newFactOk, List.replicate, factV, piecesV, hns]
  subst hy
  rcases ite_some h with ⟨hc, h⟩ | ⟨hc, h⟩
  · ev_at hc [horn.newFactOk, factV, piecesV, hns]
    have hB : 0 ≤ a ∧ a < np.all.length ∧ 0 ≤ b ∧ b < np.all.length ∧ 0 ≤ r ∧ r < np.all.length := by omega
    rw [ifp hB]
    obtain ⟨A, rfl⟩ := Int.eq_ofNat_of_zero_le hB.1
    obtain ⟨B, rfl⟩ := Int.eq_ofNat_of_zero_le hB.2.2.1
    obtain ⟨R, rfl⟩ := Int.eq_ofNat_of_zero_le hB.2.2.2.2.1
    have hA : A < np.all.length := by omega
    have hB' : B < np.all.length := by omega
    have hR : R < np.all.length := by omega
    simp only [ite_true]
    by_cases hv : v = 0
    · subst hv
      simp only [ite_true]
      cases both <;>
      · ev_at h [horn.newFactOk, Stmt.exec, noPath, update, Value.put, fact0, fact1, fact2, fact3, fact4, fact5, fact6]
        subst h
        ev_at hr [horn.newFactOk]
        simp [plainB] at hr ⊢
        omega
    · simp only [hv, ite_false]
      by_cases hl : 0 ≤ lo ∧ lo < fp.all.length + k ∧ 0 ≤ hi ∧ hi < fp.all.length + k
      · obtain ⟨L, rfl⟩ := Int.eq_ofNat_of_zero_le hl.1
        obtain ⟨H, rfl⟩ := Int.eq_ofNat_of_zero_le hl.2.2.1
        have hL : L < fp.all.length + k := by omega
        have hH : H < fp.all.length + k := by omega
        rw [ifp (by push_cast; omega)]
        have hb : (!decide ((L : Int) < 0) && decide ((L : Int) < fp.all.length + k) && !decide ((H : Int) < 0) &&
            decide ((H : Int) < fp.all.length + k)) = true := by simp; omega
        ev_at h [horn.newFactOk, Stmt.exec, noPath, update, Value.put, fact0, fact1, fact2, fact3, fact4, fact5, fact6, hv, hfs, pieces_size, hb]
        obtain ⟨l, el⟩ : ∃ l, horn.factOf.call [piecesV factV fp, factsV more, .int L] = some l := by
          cases e : horn.factOf.call [piecesV factV fp, factsV more, .int L]
          · ev_at h [cFactOf, e, fact6]
          · exact ⟨_, rfl⟩
        obtain ⟨u, eu⟩ : ∃ u, horn.factOf.call [piecesV factV fp, factsV more, .int H] = some u := by
          cases e : horn.factOf.call [piecesV factV fp, factsV more, .int H]
          · ev_at h [cFactOf, el, e, Value.put, fact0, fact1, fact2, fact3, fact4, fact5, fact6]
          · exact ⟨_, rfl⟩
        obtain ⟨da, ea⟩ : ∃ d, horn.nodeAt.call [piecesV nodeV np, .int A] = some d := by
          cases e : horn.nodeAt.call [piecesV nodeV np, .int A]
          · ev_at h [cFactOf, el, eu, cNodeAt, e, Value.put, fact0, fact1, fact2, fact3, fact4, fact5, fact6]
          · exact ⟨_, rfl⟩
        obtain ⟨db, eb⟩ : ∃ d, horn.nodeAt.call [piecesV nodeV np, .int B] = some d := by
          cases e : horn.nodeAt.call [piecesV nodeV np, .int B]
          · ev_at h [cFactOf, el, eu, cNodeAt, ea, e, Value.put, fact0, fact1, fact2, fact3, fact4, fact5, fact6]
          · exact ⟨_, rfl⟩
        obtain ⟨dr, er⟩ : ∃ d, horn.nodeAt.call [piecesV nodeV np, .int R] = some d := by
          cases e : horn.nodeAt.call [piecesV nodeV np, .int R]
          · ev_at h [cFactOf, el, eu, cNodeAt, ea, eb, e, Value.put, fact0, fact1, fact2, fact3, fact4, fact5, fact6]
          · exact ⟨_, rfl⟩
        obtain ⟨L', hL', -, rfl⟩ := factOf_some hff el
        obtain ⟨H', hH', -, rfl⟩ := factOf_some hff eu
        obtain ⟨A', hA', -, rfl⟩ := nodeAt_some hnf ea
        obtain ⟨B', hB'', -, rfl⟩ := nodeAt_some hnf eb
        obtain ⟨R', hR', -, rfl⟩ := nodeAt_some hnf er
        obtain rfl : L' = L := by omega
        obtain rfl : H' = H := by omega
        obtain rfl : A' = A := by omega
        obtain rfl : B' = B := by omega
        obtain rfl : R' = R := by omega
        ev_at h [cFactOf, el, eu, cNodeAt, ea, eb, er, cSide, side_run np.all, Value.put, fact0, fact1, fact2, fact3, fact4, fact5, fact6]
        subst h
        ev_at hr [horn.newFactOk]
        simp only [sideB, Int.toNat_natCast, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        exact ⟨hr.1.1.1, ⟨hr.1.1.2, hr.1.2⟩, hr.2⟩
      · rw [ifn (by push_cast; omega)]
        have hb : (!decide (lo < 0) && decide (lo < fp.all.length + k) && !decide (hi < 0) &&
            decide (hi < fp.all.length + k)) = false := by
          simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not]; omega
        ev_at h [horn.newFactOk, Stmt.exec, noPath, update, Value.put, fact0, fact1, fact2, fact3, fact4, fact5, fact6, hv, hfs, pieces_size, hb]
        subst h
        ev_at hr [horn.newFactOk]
  · simp only [Stmt.exec] at h
    cases h
    ev_at hc []
    ev_at hr [horn.newFactOk]
    omega

end Cert.Horn
