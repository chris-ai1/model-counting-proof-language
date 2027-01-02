import Layers.Proof.Meaning
/-
The invariant of `Sweep`, and the link from what the library computes to the mathematics of `Math.lean`.
-/
namespace Cert.Layers
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Diagrams Cert.Horn

set_option linter.unusedSimpArgs false

theorem nds_getD (ds : List Raw) (x : Nat) :
    (nds ds).getD x (0, 0, 0) = ((rget ds x).1.toNat, (rget ds x).2.1.toNat, (rget ds x).2.2.toNat) := by
  by_cases h : x < ds.length
  · rw [getD_nd (by simpa using h), nds_get h, rget, getD_eq h]
  · have h' : ¬ x < (nds ds).length := by simpa using h
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h'), rget,
      List.getElem?_eq_none (Nat.le_of_not_lt h)]

/-- The order as a list of variables. -/
def ordN (order : List Int) : List Nat := order.map Int.toNat

theorem RankedF.ranked {n S : Nat} {ds : List Raw} {order rank : List Int} (R : RankedF n S ds order rank) :
    Ranked (nds ds) (ordN order) (fun v => iget rank v) := by
  have hS := shapedB_in R.shaped
  refine ⟨hS.1, fun i hi => ?_, fun v hv => ?_, fun i hi h2 => ?_, fun i hi h2 => ?_⟩
  · have hi' : i < order.length := by simpa [ordN] using hi
    simp only [ordN, List.getElem_map]
    rw [(R.ord i hi').2.2.2]
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have := (R.ord i hi).1
    omega
  · have hi' : i < ds.length := by simpa using hi
    rw [nds_get hi']
    obtain ⟨hb, -⟩ := R.nodes i hi' h2
    obtain ⟨v0, v1⟩ := shapedB_var R.shaped hi'
    obtain ⟨r0, r1, r2⟩ := R.inv _ (by omega) hb
    obtain ⟨r, er⟩ := Int.eq_ofNat_of_zero_le r0
    have hr : r < order.length := by omega
    have e : order[r] = ds[i].1 := by
      have := r2
      rw [er, iget, Int.toNat_natCast, getD_eq hr] at this
      rw [this]; omega
    exact List.mem_map.mpr ⟨order[r], List.getElem_mem hr, by rw [e]⟩
  · have hi' : i < ds.length := by simpa using hi
    obtain ⟨-, o1, o2⟩ := R.nodes i hi' h2
    obtain ⟨v, lo, hi'', hd, -, -, -, -⟩ := shapedB_inner R.shaped hi' h2
    rw [nds_get hi', nds_getD, nds_getD]
    rw [hd] at o1 o2 ⊢
    simp only [Int.toNat_natCast] at o1 o2 ⊢
    refine ⟨?_, ?_⟩
    · rcases o1 with o | o
      · left; omega
      · right; exact o
    · rcases o2 with o | o
      · left; omega
      · right; exact o

theorem RankedF.pos {n S : Nat} {ds : List Raw} {order rank : List Int} (R : RankedF n S ds order rank) : ∀ v ∈ order, 0 < v := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  exact (R.ord i hi).1

theorem RankedF.le {n S : Nat} {ds : List Raw} {order rank : List Int} (R : RankedF n S ds order rank) : ∀ v ∈ ordN order, v ≤ n := by
  intro v hv
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  have := (R.ord i hi).2.1
  omega

/-- `waysFrom` is `waysN`. -/
theorem RankedF.waysT_eq {n S : Nat} {ds : List Raw} {order rank : List Int} (R : RankedF n S ds order rank) (L : Nat) (t : List Int) :
    waysT n ds order L t = waysN (nds ds) (ordN order) L (t.map Int.toNat) := by
  unfold waysT waysN
  refine waysN_table (late := setN (order.drop L)) (L := L) R.ranked R.le (fun v => ?_) (fun σ => aliveB (nds ds) σ (t.map Int.toNat))
  rw [setN_bit, ordN, ← List.map_drop, List.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have := R.pos w (List.mem_of_mem_drop hw)
    exact ⟨w, hw, by omega⟩
  · rintro ⟨w, hw, rfl⟩
    have := R.pos w (List.mem_of_mem_drop hw)
    exact ⟨w, hw, by omega⟩

theorem chunkOkB_in {ds : List Raw} {order rank : List Int} {q : RChunk} (h : chunkOkB ds order rank q = true) : ChunkIn ds order q := by
  simp only [chunkOkB, atB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨by omega, by omega, by omega, fun t ht a ha => by have := (h4 t ht a ha).1; omega⟩

/-! The invariant of `Sweep` -/

theorem sget0 (a : Array Value) : Value.get a 0 = a[0]? := rfl
theorem sget1 (a : Array Value) : Value.get a 1 = a[1]? := rfl
theorem sget2 (a : Array Value) : Value.get a 2 = a[2]? := rfl
theorem sget3 (a : Array Value) : Value.get a 3 = a[3]? := rfl
theorem sget4 (a : Array Value) : Value.get a 4 = a[4]? := rfl
theorem sget5 (a : Array Value) : Value.get a 5 = a[5]? := rfl
theorem sget6 (a : Array Value) : Value.get a 6 = a[6]? := rfl
theorem sget7 (a : Array Value) : Value.get a 7 = a[7]? := rfl
theorem sget8 (a : Array Value) : Value.get a 8 = a[8]? := rfl
theorem sget9 (a : Array Value) : Value.get a 9 = a[9]? := rfl


structure SweepD where
  n : Nat
  cs : List (List Int)
  S : Nat
  O : Nat
  V : Nat
  K : Nat
  ds : List Raw
  order : List Int
  rank : List Int
  ch : List RChunk
  done : Int

def sweepV (s : SweepD) : Value :=
  .list #[cnfValue s.n s.cs, .int s.S, .int s.O, .int s.V, .int s.K, nodesV s.ds, ints s.order, ints s.rank, chunksV s.ch, .int s.done]

/-- The invariant of `Sweep`, with the checks of the library as they are. -/
structure SweepD.Ok (s : SweepD) : Prop where
  scope : InScope s.n s.cs
  so : s.S &&& s.O = s.S
  ranked : layers.ranked.call [.int s.n, .int (s.V &&& s.S : Nat), nodesV s.ds, ints s.order, ints s.rank] = some (.bool true)
  chunks : s.ch.all (chunkOkB s.ds s.order s.rank) = true
  lo : ((table s.n).countP (extB s.cs s.n (s.V &&& s.S) []) : Int) ≤ s.done + pendT s.n s.ds s.order s.ch
  hi : s.done + pendT s.n s.ds s.order s.ch ≤ ((table s.n).countP (wayB s.cs s.n s.V (s.V &&& s.O) s.K) : Int)

def IsSweep (v : Value) : Prop := ∃ s : SweepD, s.Ok ∧ v = sweepV s

variable {C : Calls}

theorem sweep_iff (hC : C[98]? = some layers.Sweep.invariant.call) {v : Value} : layers.Sweep.Ok C v ↔ IsSweep v := by
  have c2 : layers.Sweep.invariant.calls[2]? = some cnf.wellFormed.call := rfl
  have c15 : layers.Sweep.invariant.calls[15]? = some components.extendableCount.call := rfl
  have c19 : layers.Sweep.invariant.calls[19]? = some components.settledCount.call := rfl
  have c95 : layers.Sweep.invariant.calls[95]? = some layers.pending.call := rfl
  have c96 : layers.Sweep.invariant.calls[96]? = some layers.ranked.call := rfl
  have c97 : layers.Sweep.invariant.calls[97]? = some layers.chunksOk.call := rfl
  constructor
  · rintro ⟨⟨x1, _, rfl, hF, x2, _, e1, ⟨S, rfl⟩, x3, _, e2, ⟨O, rfl⟩, x4, _, e3, ⟨V, rfl⟩, x5, _, e4, ⟨K, rfl⟩,
      x6, _, e5, hds, x7, _, e6, horder, x8, _, e7, hrank, x9, _, e8, hch, x10, _, e9, ⟨done, rfl⟩, e10⟩, _, _, hr, e11, h⟩
    cases e1; cases e2; cases e3; cases e4; cases e5; cases e6; cases e7; cases e8; cases e9; cases e10; cases e11
    cases hC.symm.trans hr
    obtain ⟨_, h1, h⟩ := call_some h
    cases h1
    obtain ⟨n, cs, rfl⟩ := cnf_ok.mp hF
    obtain ⟨ds, rfl⟩ := (nodes_ok _).mp hds
    obtain ⟨order, rfl⟩ := (ints_ok _).mp horder
    obtain ⟨rank, rfl⟩ := (ints_ok _).mp hrank
    obtain ⟨ch, rfl⟩ := (chunks_ok _).mp hch
    obtain ⟨h, h10⟩ := and_true h
    obtain ⟨h, h9⟩ := and_true h
    obtain ⟨h, h8⟩ := and_true h
    obtain ⟨h, h7⟩ := and_true h
    obtain ⟨h, h6⟩ := and_true h
    obtain ⟨h, h5⟩ := and_true h
    obtain ⟨h, h4⟩ := and_true h
    obtain ⟨h, h3⟩ := and_true h
    obtain ⟨h1, h2⟩ := and_true h
    rw [eval_call c2 (vs := [cnfValue n cs]) rfl, wellFormed_run] at h1
    obtain ⟨n, rfl, hc⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj h1))
    obtain ⟨S, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h2)
    obtain ⟨O, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h3)
    have hSO := subset_some h4 rfl rfl
    obtain ⟨V, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h5)
    obtain ⟨K, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h6)
    rw [eval_call c96 (vs := [.int n, .int (V &&& S : Nat), nodesV ds, ints order, ints rank]) (by ev [cnfValue, op_meet])] at h7
    obtain ⟨S', eS, R⟩ := ranked_facts h7
    rw [eval_call c97 (vs := [nodesV ds, ints order, ints rank, chunksV ch]) rfl, chunksOk_run R.shaped R.len] at h8
    have hq := Value.bool.inj (Option.some.inj h8)
    have hp := pending_run R.shaped (fun v hv => Int.le_of_lt (R.pos v hv)) fun q hq' => chunkOkB_in (List.all_eq_true.mp hq q hq')
    have ho : Scope n ([] : List Int) := by simp [Scope]
    have hlo := not_lt_some h9 ((eval_op2 rfl ((eval_call c95 (vs := [.int n, nodesV ds, ints order, chunksV ch]) (by ev [cnfValue])).trans hp)).trans (op_add _ _))
      ((eval_call c15 (vs := [cnfValue n cs, .int (V &&& S : Nat), ints []]) (part_args rfl rfl)).trans (extendableCount_run hc ho))
    have hhi := not_lt_some h10 ((eval_call c19 (vs := [cnfValue n cs, .int V, .int (V &&& O : Nat), .int K]) (part_args' rfl rfl)).trans (settledCount_run hc))
      ((eval_op2 rfl ((eval_call c95 (vs := [.int n, nodesV ds, ints order, chunksV ch]) (by ev [cnfValue])).trans hp)).trans (op_add _ _))
    exact ⟨⟨n, cs, S, O, V, K, ds, order, rank, ch, done⟩, ⟨hc, hSO, h7, hq, hlo, hhi⟩, rfl⟩
  · rintro ⟨⟨n, cs, S, O, V, K, ds, order, rank, ch, done⟩, ⟨hc, hSO, hR, hq, hlo, hhi⟩, rfl⟩
    obtain ⟨S', eS, R⟩ := ranked_facts hR
    have hp := pending_run R.shaped (fun v hv => Int.le_of_lt (R.pos v hv)) fun q hq' => chunkOkB_in (List.all_eq_true.mp hq q hq')
    have ho : Scope n ([] : List Int) := by simp [Scope]
    refine ⟨⟨_, _, rfl, cnf_ok.mpr ⟨_, _, rfl⟩, _, _, rfl, ⟨_, rfl⟩, _, _, rfl, ⟨_, rfl⟩, _, _, rfl, ⟨_, rfl⟩, _, _, rfl, ⟨_, rfl⟩,
      _, _, rfl, (nodes_ok _).mpr ⟨_, rfl⟩, _, _, rfl, (ints_ok _).mpr ⟨_, rfl⟩, _, _, rfl, (ints_ok _).mpr ⟨_, rfl⟩,
      _, _, rfl, (chunks_ok _).mpr ⟨_, rfl⟩, _, _, rfl, ⟨_, rfl⟩, rfl⟩, _, _, hC, rfl, call_run rfl ?_⟩
    refine and_eval (and_eval (and_eval (and_eval (and_eval (and_eval (and_eval (and_eval (and_eval ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · rw [eval_call c2 (vs := [cnfValue n cs]) rfl, wellFormed_run, wellFormedB_iff.mpr ⟨n, rfl, hc⟩]
    · exact le_eval rfl rfl (Int.natCast_nonneg _)
    · exact le_eval rfl rfl (Int.natCast_nonneg _)
    · exact subset_eval hSO rfl rfl
    · exact le_eval rfl rfl (Int.natCast_nonneg _)
    · exact le_eval rfl rfl (Int.natCast_nonneg _)
    · rw [eval_call c96 (vs := [.int n, .int (V &&& S : Nat), nodesV ds, ints order, ints rank]) (by ev [cnfValue, op_meet]), hR]
    · rw [eval_call c97 (vs := [nodesV ds, ints order, ints rank, chunksV ch]) rfl, chunksOk_run R.shaped R.len, hq]
    · exact le_eval ((eval_op2 rfl ((eval_call c95 (vs := [.int n, nodesV ds, ints order, chunksV ch]) (by ev [cnfValue])).trans hp)).trans (op_add _ _))
        ((eval_call c15 (vs := [cnfValue n cs, .int (V &&& S : Nat), ints []]) (part_args rfl rfl)).trans (extendableCount_run hc ho)) hlo
    · exact le_eval ((eval_call c19 (vs := [cnfValue n cs, .int V, .int (V &&& O : Nat), .int K]) (part_args' rfl rfl)).trans (settledCount_run hc))
        ((eval_op2 rfl ((eval_call c95 (vs := [.int n, nodesV ds, ints order, chunksV ch]) (by ev [cnfValue])).trans hp)).trans (op_add _ _)) hhi

end Cert.Layers
