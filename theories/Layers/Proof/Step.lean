import Layers.Proof.Ok
/-
`sweepStep`, `sweepSplit` and `sweepEnd` keep the invariant of `Sweep`.
-/
namespace Cert.Layers
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Diagrams Cert.Horn

set_option linter.unusedSimpArgs false

theorem promised_one {C : Calls} {t1 : Ty} {args : List Value} (h : Promised C [t1] args) : ∃ a, args = [a] ∧ t1.Ok C a := by
  match args, h with
  | [a], h => exact ⟨a, rfl, h.1⟩

/-- A node that `chunksOk` accepts at level `L`. -/
theorem atB_at {ds : List Raw} {rank : List Int} {L a : Int} (h : atB ds rank L a = true) (hL : 0 ≤ L) :
    0 ≤ a ∧ At (nds ds) (fun v => iget rank v) L.toNat a.toNat := by
  simp only [atB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨by omega, by simp; omega, ?_⟩
  rw [nds_getD]
  rcases h3 with h3 | h3
  · left; omega
  · right; dsimp only; omega

theorem pendT_concat (n : Nat) (ds : List Raw) (order : List Int) (init : List RChunk) (q : RChunk) :
    pendT n ds order (init ++ [q]) = pendT n ds order init + chunkT n ds order q := by
  simp [pendT]

/-- What the end adds to `done`. -/
def endT (q : RChunk) : Int :=
  ((List.range q.states.length).map fun i => if (lget q.states i).all (· == 0) then iget q.counts i else 0).sum

theorem chunkT_end {n S : Nat} {ds : List Raw} {order rank : List Int} (R : RankedF n S ds order rank) {q : RChunk}
    (hq : chunkOkB ds order rank q = true) (hl : q.level = order.length) : chunkT n ds order q = endT q := by
  unfold chunkT endT
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hi : i < q.states.length := List.mem_range.mp hi
  have ht : ∀ a ∈ q.states[i], atB ds rank q.level a = true := by
    simp only [chunkOkB, Bool.and_eq_true, List.all_eq_true] at hq
    exact hq.2 _ (List.getElem_mem hi)
  have hL : q.level.toNat = (ordN order).length := by simp [ordN, hl]
  rw [lget_eq hi, R.waysT_eq, hL, R.ranked.ways_end]
  · have e : (q.states[i].map Int.toNat).all (· == 0) = q.states[i].all (· == 0) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_map, List.all_eq_true, Function.comp, beq_iff_eq]
      refine forall_congr' fun a => imp_congr_right fun ha => ?_
      have := (atB_at (ht a ha) (by omega)).1
      omega
    rw [e]
    split <;> simp
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    have := (atB_at (ht b hb) (by omega)).2
    rwa [← hL]

theorem qget_last (init : List RChunk) (q : RChunk) : qget (init ++ [q]) init.length = q := by
  simp [qget, List.getD_eq_getElem?_getD]

theorem get_last (init : List RChunk) (q : RChunk) :
    Op2.eval .get (chunksV (init ++ [q])) (.int (((init ++ [q]).length : Int) + -1 * 1)) = some (chunkV q) := by
  have : ((init ++ [q]).length : Int) + -1 * 1 = (init.length : Nat) := by simp; omega
  rw [this, get_chunks (by simp), qget_last]

theorem qget_init {init : List RChunk} {q : RChunk} {c : Nat} (h : c < init.length) : qget (init ++ [q]) c = init[c] := by
  simp [qget, List.getD_eq_getElem?_getD, List.getElem?_append_left h, List.getElem?_eq_getElem h]

variable {C : Calls} (hS : C[98]? = some layers.Sweep.invariant.call)

include hS in
theorem sweepEnd_keeps : Keeps C layers.sweepEnd layers.sweepEnd.call := by
  intro args v ha h
  obtain ⟨x, rfl, hx⟩ := promised_one ha
  obtain ⟨s, ok, rfl⟩ := (sweep_iff hS).mp hx
  obtain ⟨S', eS, R⟩ := ranked_facts ok.ranked
  let E (a1 a2 a3 a4 a5 a6 a7 a8 : Value) : Env := [sweepV s, a1, a2, a3, a4, a5, a6, a7, a8]
  obtain ⟨env, h, hr⟩ := call_some h
  rw [show [sweepV s] ++ List.replicate layers.sweepEnd.locals (Value.int 0) =
    E (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) by simp [E, layers.sweepEnd, List.replicate]] at h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨y, hy, rfl⟩ := set_some h1
  rcases List.eq_nil_or_concat s.ch with e | ⟨init, q, e⟩
  · exfalso
    ev_at hy [E, sweepV, e, chunksV, Value.get]
  rw [List.concat_eq_append] at e
  obtain rfl : y = chunkV q := Option.some.inj (hy.symm.trans (by
    ev [E, sweepV, e, len_chunks, get8, Int.add_neg_cancel_right, get_chunks (show init.length < (init ++ [q]).length by simp), qget_last]))
  have hq : chunkOkB s.ds s.order s.rank q = true := by
    have := ok.chunks; rw [e, List.all_append] at this; simp at this; exact this.2
  have hqi := chunkOkB_in hq
  have hlen : q.counts.length = q.states.length := by
    simp only [chunkOkB, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.2
  rw [show (E (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0)).set 1 (chunkV q) =
    E (chunkV q) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) by simp [E]] at h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨hc, rfl⟩ := require_some h2
  have hl : q.level = s.order.length := by ev_at hc [E, sweepV, chunk0, Horn.get6]; exact hc
  obtain ⟨e3, h3, h⟩ := seq_some h
  obtain ⟨y, hy, rfl⟩ := set_some h3
  obtain rfl : y = .int s.done := Option.some.inj (hy.symm.trans (by ev [E, sweepV, get9]))
  rw [show (E (chunkV q) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0)).set 2 (.int s.done) =
    E (chunkV q) (.int s.done) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) by simp [E]] at h
  obtain ⟨e4, h4, h⟩ := seq_some h
  let f (i : Nat) : Int := if (lget q.states i).all (· == 0) then iget q.counts i else 0
  obtain ⟨w3, w4, w5, w6, rfl⟩ := loop_inv (n := q.states.length)
    (fun j e => ∃ w3 w4 w5 w6, e = E (chunkV q) (.int (s.done + ((List.range j).map f).sum)) w3 w4 w5 w6 (.int 0) (.int 0)) h4
    (by ev [E, chunk1]) ⟨.int 0, .int 0, .int 0, .int 0, by simp [E]⟩ (by
      rintro j e e' hj ⟨w3, w4, w5, w6, rfl⟩ h
      generalize hD : s.done + ((List.range j).map f).sum = D at h
      rw [show (E (chunkV q) (.int D) w3 w4 w5 w6 (.int 0) (.int 0)).set 3 (.int j) =
        E (chunkV q) (.int D) (.int j) w4 w5 w6 (.int 0) (.int 0) by simp [E]] at h
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨y, hy, rfl⟩ := set_some h1
      obtain rfl : y = ints q.states[j] := Option.some.inj (hy.symm.trans (by ev [E, chunk1, get_cls hj]))
      generalize ht : q.states[j] = t at h
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨y, hy, rfl⟩ := set_some h1
      cases hy
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨w6, rfl⟩ := loop_inv (n := t.length)
        (fun k e => ∃ w6, e = E (chunkV q) (.int D) (.int j) (ints t) (.bool ((t.take k).all (· == 0))) w6 (.int 0) (.int 0)) h1
        (by ev [E]) ⟨w6, by simp [E]⟩ (by
          rintro k e e' hk ⟨w6, rfl⟩ h
          obtain ⟨y, hy, rfl⟩ := set_some h
          obtain rfl : y = .bool ((t.take k).all (· == 0) && decide (t[k] = 0)) :=
            Option.some.inj (hy.symm.trans (by ev [E, get_ints hk]))
          refine ⟨.int k, ?_⟩
          rw [List.take_succ_eq_append_getElem hk, List.all_append]
          by_cases hk0 : t[k] = 0 <;> simp [E, hk0])
      rw [List.take_of_length_le (Nat.le_refl _)] at h
      have fj : f j = if t.all (· == 0) then q.counts[j] else 0 := by
        simp only [f, lget_eq hj, ht, iget_eq (show j < q.counts.length by omega)]
      have hsum : s.done + ((List.range (j + 1)).map f).sum = D + f j := by
        rw [List.range_succ, List.map_append, List.sum_append, ← hD]; simp; omega
      rcases ite_some h with ⟨hc, h⟩ | ⟨hc, h⟩
      · obtain ⟨y, hy, rfl⟩ := set_some h
        have hz : t.all (· == 0) = true := by ev_at hc [E]; simpa using hc
        obtain rfl : y = .int (D + q.counts[j]) := Option.some.inj (hy.symm.trans (by
          ev [E, chunk2, get_ints (show j < q.counts.length by omega)]))
        refine ⟨.int j, ints t, .bool (t.all (· == 0)), w6, ?_⟩
        rw [hsum, fj, if_pos hz]
        simp [E]
      · cases h
        have hz : t.all (· == 0) = false := by ev_at hc [E]; simpa using hc
        refine ⟨.int j, ints t, .bool (t.all (· == 0)), w6, ?_⟩
        rw [hsum, fj, if_neg (by simp [hz])]
        simp [E])
  generalize hD : s.done + ((List.range q.states.length).map f).sum = D at h
  obtain ⟨e5, h5, h⟩ := seq_some h
  obtain ⟨y, hy, rfl⟩ := set_some h5
  cases hy
  rw [show (E (chunkV q) (.int D) w3 w4 w5 w6 (.int 0) (.int 0)).set 7 (.list #[]) =
    E (chunkV q) (.int D) w3 w4 w5 w6 (.list #[]) (.int 0) by simp [E]] at h
  obtain ⟨w8, hw⟩ := push_loop (C := layers.sweepEnd.calls) init chunkV (E := fun a w => E (chunkV q) (.int D) w3 w4 w5 w6 a w)
    (s := 7) (i := 8) (bound := .op2 .add (.op1 .len (.op2 .get (.var 0) (.const (.int 8)))) (.op2 .mul (.const (.int (-1))) (.const (.int 1))))
    (e := .op2 .get (.op2 .get (.var 0) (.const (.int 8))) (.var 8)) places
    (by ev [E, sweepV, Horn.get8, e, len_chunks, Int.add_neg_cancel_right]) (fun k hk a => by
      ev [E, sweepV, Horn.get8, e, get_chunks (show k < (init ++ [q]).length by simp; omega), qget_init hk])
  cases h.symm.trans hw
  obtain rfl : v = sweepV { s with ch := init, done := D } := Option.some.inj (hr.symm.trans (by
    ev [E, layers.sweepEnd, sweepV, Horn.get5, Horn.get6, Horn.get7, Horn.get8, Horn.get9, chunksV]))
  have hend : chunkT s.n s.ds s.order q = endT q := chunkT_end R hq hl
  have hp : D + pendT s.n s.ds s.order init = s.done + pendT s.n s.ds s.order s.ch := by
    have : endT q = ((List.range q.states.length).map f).sum := rfl
    rw [e, pendT_concat, hend, ← hD, this]; omega
  refine (sweep_iff hS).mpr ⟨{ s with ch := init, done := D }, ⟨ok.scope, ok.so, ok.ranked, ?_, ?_, ?_⟩, rfl⟩
  · have := ok.chunks; rw [e, List.all_append] at this; simp at this ⊢; exact this.1
  · dsimp only; rw [hp]; exact ok.lo
  · dsimp only; rw [hp]; exact ok.hi

end Cert.Layers
