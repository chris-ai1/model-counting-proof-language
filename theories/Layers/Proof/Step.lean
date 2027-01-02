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

theorem tt_lt {α} {l : List α} {j a : Nat} (hj : j < l.length) (h : j < a) : (l.take (j + 1)).take a = (l.take j).take a ++ [l[j]] := by
  rw [List.take_take, List.take_take, Nat.min_eq_right (by omega), Nat.min_eq_right (by omega), List.take_succ_eq_append_getElem hj]

theorem dt_lt {α} {l : List α} {j a : Nat} (h : j < a) : (l.take (j + 1)).drop a = (l.take j).drop a := by
  rw [List.drop_take, List.drop_take, show j + 1 - a = 0 by omega, show j - a = 0 by omega]

theorem tt_ge {α} {l : List α} {j a : Nat} (h : a ≤ j) : (l.take (j + 1)).take a = (l.take j).take a := by
  rw [List.take_take, List.take_take, Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]

theorem dt_ge {α} {l : List α} {j a : Nat} (hj : j < l.length) (h : a ≤ j) : (l.take (j + 1)).drop a = (l.take j).drop a ++ [l[j]] := by
  rw [List.take_succ_eq_append_getElem hj, List.drop_append_of_le_length (by simp; omega)]

/-- The sum of a chunk, with as many numbers as states. -/
theorem chunkT_zip (n : Nat) (ds : List Raw) (order : List Int) {q : RChunk} (h : q.counts.length = q.states.length) :
    chunkT n ds order q = (List.zipWith (fun t c => c * (waysT n ds order q.level.toNat t : Int)) q.states q.counts).sum := by
  unfold chunkT
  congr 1
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    rw [List.getElem_map, List.getElem_range, List.getElem_zipWith, lget_eq h1, iget_eq (by omega)]

theorem chunkT_split (n : Nat) (ds : List Raw) (order : List Int) {q : RChunk} (h : q.counts.length = q.states.length) (a : Nat) :
    chunkT n ds order q = chunkT n ds order ⟨q.level, q.states.drop a, q.counts.drop a⟩ +
      chunkT n ds order ⟨q.level, q.states.take a, q.counts.take a⟩ := by
  rw [chunkT_zip n ds order h, chunkT_zip n ds order (q := ⟨_, _, _⟩) (by simp [h]), chunkT_zip n ds order (q := ⟨_, _, _⟩) (by simp [h])]
  dsimp only
  rw [← List.drop_zipWith, ← List.take_zipWith, Int.add_comm, ← List.sum_append, List.take_append_drop]

/-! The step, as mathematics -/

/-- The next state, as `sweepStep` makes it. -/
def nextI (ds : List Raw) (x : Int) (t : List Int) (b : Bool) : List Int :=
  (t.map fun a => belowI ds a.toNat x b).filter (1 < ·)

/-- The next state is dead, as `sweepStep` finds it. -/
def deadI (ds : List Raw) (x : Int) (t : List Int) (b : Bool) : Bool :=
  t.any fun a => belowI ds a.toNat x b == 1

theorem belowI_eq {n : Nat} {ds : List Raw} (hs : shapedB n ds = true) {a : Nat} (ha : a < ds.length) {x : Int} (hx : 0 < x)
    (b : Bool) : 0 ≤ belowI ds a x b ∧ (belowI ds a x b).toNat = below (nds ds) a x.toNat b := by
  have hg : ds.getD a (0, 0, 0) = ds[a] := getD_eq ha
  have hn : (nds ds).getD a (0, 0, 0) = (ds[a].1.toNat, ds[a].2.1.toNat, ds[a].2.2.toNat) := by rw [nds_getD, rget, hg]
  unfold belowI below
  rw [hg, hn]
  by_cases h2 : 2 ≤ a
  · obtain ⟨v, lo, hi, hd, -⟩ := shapedB_inner hs ha h2
    rw [hd]
    simp only [Int.toNat_natCast]
    by_cases e : (v : Int) = x
    · subst e
      cases b <;> simp
    · have e' : ¬ v = x.toNat := by omega
      simp [e, e']
  · have h0 : ds[a].1 = 0 := by
      have := shapedB_node hs ha
      simp only [nodeB, show a < 2 by omega, ite_true, decide_eq_true_eq] at this
      exact this
    have e : ¬ ds[a].1 = x := by omega
    have e' : ¬ ds[a].1.toNat = x.toNat := by omega
    simp [e, e']

theorem deadI_iff {n : Nat} {ds : List Raw} (hs : shapedB n ds = true) {x : Int} (hx : 0 < x) {t : List Int}
    (ht : ∀ a ∈ t, 0 ≤ a ∧ a < ds.length) (b : Bool) :
    deadI ds x t b = true ↔ Dead (nds ds) (t.map Int.toNat) x.toNat b := by
  simp only [deadI, List.any_eq_true, beq_iff_eq, Dead, List.mem_map]
  constructor
  · rintro ⟨a, ha, e⟩
    obtain ⟨b0, b1⟩ := belowI_eq hs (show a.toNat < ds.length by have := ht a ha; omega) hx b
    exact ⟨a.toNat, ⟨a, ha, rfl⟩, by rw [← b1, e]; rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, e⟩
    obtain ⟨b0, b1⟩ := belowI_eq hs (show a.toNat < ds.length by have := ht a ha; omega) hx b
    exact ⟨a, ha, by omega⟩

theorem nextI_map {n : Nat} {ds : List Raw} (hs : shapedB n ds = true) {x : Int} (hx : 0 < x) {t : List Int}
    (ht : ∀ a ∈ t, 0 ≤ a ∧ a < ds.length) (b : Bool) :
    (nextI ds x t b).map Int.toNat = next (nds ds) (t.map Int.toNat) x.toNat b := by
  unfold nextI next
  rw [List.map_map, List.filter_map, List.filter_map, List.map_map]
  have e1 : List.filter ((fun a => decide (1 < a)) ∘ fun a => belowI ds a.toNat x b) t =
      List.filter ((fun a => decide (1 < a)) ∘ (fun a => below (nds ds) a x.toNat b) ∘ Int.toNat) t := by
    refine List.filter_congr fun a ha => ?_
    obtain ⟨b0, b1⟩ := belowI_eq hs (show a.toNat < ds.length by have := ht a ha; omega) hx b
    simp only [Function.comp]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  rw [e1]
  refine List.map_congr_left fun a ha => ?_
  have ha := (List.mem_filter.mp ha).1
  exact (belowI_eq hs (show a.toNat < ds.length by have := ht a ha; omega) hx b).2

theorem mem_nextI {ds : List Raw} {x : Int} {t : List Int} {b : Bool} {a : Int} (h : a ∈ nextI ds x t b) :
    1 < a ∧ ∃ a0 ∈ t, a = belowI ds a0.toNat x b := by
  obtain ⟨h1, h2⟩ := List.mem_filter.mp h
  obtain ⟨a0, h0, rfl⟩ := List.mem_map.mp h1
  exact ⟨by simpa using h2, a0, h0, rfl⟩

theorem at_atB {ds : List Raw} {rank : List Int} {L a : Int} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (h : At (nds ds) (fun v => iget rank v) L.toNat a.toNat) : atB ds rank L a = true := by
  obtain ⟨h1, h2⟩ := h
  rw [nds_getD] at h2
  simp only [nds_length] at h1
  simp only [atB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Bool.or_eq_true]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rcases h2 with h2 | h2
  · left; omega
  · right; dsimp only at h2; omega

/-- The ways from a state are those from its two next states. -/
theorem RankedF.waysT_split {n S : Nat} {ds : List Raw} {order rank : List Int} (R : RankedF n S ds order rank) {L : Int}
    (hL0 : 0 ≤ L) (hL : L < order.length) {t : List Int} (ht : ∀ a ∈ t, atB ds rank L a = true) :
    (waysT n ds order L.toNat t : Int) =
      (if deadI ds (iget order L.toNat) t false = true then 0 else (waysT n ds order (L.toNat + 1) (nextI ds (iget order L.toNat) t false) : Int)) +
      (if deadI ds (iget order L.toNat) t true = true then 0 else (waysT n ds order (L.toNat + 1) (nextI ds (iget order L.toNat) t true) : Int)) := by
  have hL' : L.toNat < (ordN order).length := by simp [ordN]; omega
  have hx : 0 < iget order L.toNat := by rw [iget_eq (by omega)]; exact (R.ord _ (by omega)).1
  have ex : (ordN order)[L.toNat] = (iget order L.toNat).toNat := by simp [ordN, iget_eq (show L.toNat < order.length by omega)]
  have ht' : ∀ a ∈ t, 0 ≤ a ∧ a < ds.length := fun a ha => by
    have := atB_at (ht a ha) hL0; have := this.2.1; simp at this; omega
  have hA : ∀ a ∈ t.map Int.toNat, At (nds ds) (fun v => iget rank v) L.toNat a := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact (atB_at (ht b hb) hL0).2
  rw [R.waysT_eq, R.ranked.ways_split hL' hA, R.waysT_eq, R.waysT_eq, ex, nextI_map R.shaped hx ht', nextI_map R.shaped hx ht']
  have d : ∀ b, (deadI ds (iget order L.toNat) t b = true) = Dead (nds ds) (t.map Int.toNat) (iget order L.toNat).toNat b :=
    fun b => propext (deadI_iff R.shaped hx ht' b)
  simp only [d]
  push_cast
  split <;> split <;> simp

/-- The nodes of a next state are at the next level. -/
theorem RankedF.nextI_at {n S : Nat} {ds : List Raw} {order rank : List Int} (R : RankedF n S ds order rank) {L : Int}
    (hL0 : 0 ≤ L) (hL : L < order.length) {t : List Int} (ht : ∀ a ∈ t, atB ds rank L a = true) (b : Bool) :
    ∀ a ∈ nextI ds (iget order L.toNat) t b, atB ds rank (L + 1) a = true := by
  have hL' : L.toNat < (ordN order).length := by simp [ordN]; omega
  have hx : 0 < iget order L.toNat := by rw [iget_eq (by omega)]; exact (R.ord _ (by omega)).1
  have ex : (ordN order)[L.toNat] = (iget order L.toNat).toNat := by simp [ordN, iget_eq (show L.toNat < order.length by omega)]
  have ht' : ∀ a ∈ t, 0 ≤ a ∧ a < ds.length := fun a ha => by
    have := atB_at (ht a ha) hL0; have := this.2.1; simp at this; omega
  have hA : ∀ a ∈ t.map Int.toNat, At (nds ds) (fun v => iget rank v) L.toNat a := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact (atB_at (ht b hb) hL0).2
  intro a ha
  have h1 := (mem_nextI ha).1
  have := R.ranked.next_at hL' hA b a.toNat (by rw [ex, ← nextI_map R.shaped hx ht']; exact List.mem_map.mpr ⟨a, ha, rfl⟩)
  refine at_atB (by omega) (by omega) ?_
  rwa [show (L + 1).toNat = L.toNat + 1 by omega]

theorem sum_range_update {N j : Nat} (hj : j < N) (g g' : Nat → Int) (he : ∀ i, i ≠ j → g' i = g i) :
    ((List.range N).map g').sum = ((List.range N).map g).sum + (g' j - g j) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append]
    by_cases h : j < N
    · rw [ih h]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, he N (by omega)]
      omega
    · have hjN : j = N := by omega
      subst hjN
      have : (List.range j).map g' = (List.range j).map g :=
        List.map_congr_left fun i hi => he i (by have := List.mem_range.mp hi; omega)
      rw [this]; simp; omega

/-- A state of the next layer gets more ways to reach it: it was free, or it is the same state. -/
theorem chunkT_add (n : Nat) (ds : List Raw) (order : List Int) (L : Int) {st : List (List Int)} {cn : List Int} {j : Nat}
    (hj : j < st.length) (hc : j < cn.length) (u : List Int) (c : Int) (h : (st[j] = [1] ∧ cn[j] = 0) ∨ st[j] = u) :
    chunkT n ds order ⟨L, st.set j u, cn.set j (cn[j] + c)⟩ =
      chunkT n ds order ⟨L, st, cn⟩ + c * (waysT n ds order L.toNat u : Int) := by
  unfold chunkT
  dsimp only
  rw [List.length_set, sum_range_update hj (fun i => iget cn i * (waysT n ds order L.toNat (lget st i) : Int))
    (fun i => iget (cn.set j (cn[j] + c)) i * (waysT n ds order L.toNat (lget (st.set j u) i) : Int)) (fun i hi => by
    simp only [iget, lget, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hi)])]
  simp only [iget, lget, List.getD_eq_getElem?_getD, List.getElem?_set_self hj, List.getElem?_set_self hc,
    List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hc, Option.getD_some]
  rcases h with ⟨h1, h2⟩ | h
  · rw [h2, h1]; simp
  · rw [h, Int.add_mul]; omega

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

theorem chunks_set (init : List RChunk) (q q' : RChunk) : (init ++ [q]).set init.length q' = init ++ [q'] := by
  simp [List.set_append_right]

include hS in
theorem sweepSplit_keeps : Keeps C layers.sweepSplit layers.sweepSplit.call := by
  intro args v ha h
  obtain ⟨x, y, rfl, hx, ⟨at', rfl⟩⟩ := promised2 ha
  obtain ⟨s, ok, rfl⟩ := (sweep_iff hS).mp hx
  obtain ⟨S', eS, R⟩ := ranked_facts ok.ranked
  let E (a2 a3 a4 a5 a6 a7 a8 : Value) : Env := [sweepV s, .int at', a2, a3, a4, a5, a6, a7, a8]
  obtain ⟨env, h, hr⟩ := call_some h
  rw [show [sweepV s, .int at'] ++ List.replicate layers.sweepSplit.locals (Value.int 0) =
    E (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) by simp [E, layers.sweepSplit, List.replicate]] at h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨y, hy, rfl⟩ := set_some h1
  obtain rfl : y = chunksV s.ch := Option.some.inj (hy.symm.trans (by ev [E, sweepV, Horn.get8]))
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨y, hy, rfl⟩ := set_some h1
  rcases List.eq_nil_or_concat s.ch with e | ⟨init, q, e⟩
  · exfalso
    ev_at hy [E, e, chunksV, Value.get]
  rw [List.concat_eq_append] at e
  obtain rfl : y = chunkV q := Option.some.inj (hy.symm.trans (by
    ev [E, e, len_chunks, Int.add_neg_cancel_right, get_chunks (show init.length < (init ++ [q]).length by simp), qget_last]))
  have hq : chunkOkB s.ds s.order s.rank q = true := by
    have := ok.chunks; rw [e, List.all_append] at this; simp at this; exact this.2
  have hlen : q.counts.length = q.states.length := by
    simp only [chunkOkB, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.2
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨y, hy, rfl⟩ := set_some h1
  cases hy
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨y, hy, rfl⟩ := set_some h1
  cases hy
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨y, hy, rfl⟩ := set_some h1
  cases hy
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨y, hy, rfl⟩ := set_some h1
  cases hy
  obtain ⟨e1, h1, h⟩ := seq_some h
  let a := at'.toNat
  obtain ⟨w8, rfl⟩ := loop_inv (n := q.states.length)
    (fun j e => ∃ w8, e = E (chunksV s.ch) (chunkV q) (cls ((q.states.take j).take a)) (ints ((q.counts.take j).take a))
      (cls ((q.states.take j).drop a)) (ints ((q.counts.take j).drop a)) w8) h1
    (by ev [E, chunk1]) ⟨.int 0, by simp [E, cls, ints]⟩ (by
      rintro j e e' hj ⟨w8, rfl⟩ h
      have hj' : j < q.counts.length := by omega
      rw [show (E (chunksV s.ch) (chunkV q) (cls ((q.states.take j).take a)) (ints ((q.counts.take j).take a))
          (cls ((q.states.take j).drop a)) (ints ((q.counts.take j).drop a)) w8).set 8 (.int j) =
        E (chunksV s.ch) (chunkV q) (cls ((q.states.take j).take a)) (ints ((q.counts.take j).take a))
          (cls ((q.states.take j).drop a)) (ints ((q.counts.take j).drop a)) (.int j) by simp [E]] at h
      rcases ite_some h with ⟨hc, h⟩ | ⟨hc, h⟩
      · have hja : j < a := by ev_at hc [E]; omega
        obtain ⟨e1, h1, h⟩ := seq_some h
        obtain ⟨y, hy, rfl⟩ := set_some h1
        obtain rfl : y = cls ((q.states.take j).take a ++ [q.states[j]]) := Option.some.inj (hy.symm.trans (by
          ev [E, chunk1, get_cls hj]; simp [cls, op_push]))
        obtain ⟨y, hy, rfl⟩ := set_some h
        obtain rfl : y = ints ((q.counts.take j).take a ++ [q.counts[j]]) := Option.some.inj (hy.symm.trans (by
          ev [E, chunk2, get_ints hj']; simp [ints, op_push]))
        refine ⟨.int j, ?_⟩
        rw [tt_lt hj hja, tt_lt hj' hja, dt_lt hja, dt_lt hja]
        simp [E]
      · have hja : a ≤ j := by ev_at hc [E]; omega
        obtain ⟨e1, h1, h⟩ := seq_some h
        obtain ⟨y, hy, rfl⟩ := set_some h1
        obtain rfl : y = cls ((q.states.take j).drop a ++ [q.states[j]]) := Option.some.inj (hy.symm.trans (by
          ev [E, chunk1, get_cls hj]; simp [cls, op_push]))
        obtain ⟨y, hy, rfl⟩ := set_some h
        obtain rfl : y = ints ((q.counts.take j).drop a ++ [q.counts[j]]) := Option.some.inj (hy.symm.trans (by
          ev [E, chunk2, get_ints hj']; simp [ints, op_push]))
        refine ⟨.int j, ?_⟩
        rw [tt_ge hja, tt_ge hja, dt_ge hj hja, dt_ge hj' hja]
        simp [E])
  have hcl : q.counts.take q.states.length = q.counts := by rw [← hlen]; exact List.take_length
  rw [List.take_of_length_le (Nat.le_refl _), hcl] at h
  let q1 : RChunk := ⟨q.level, q.states.drop a, q.counts.drop a⟩
  let q2 : RChunk := ⟨q.level, q.states.take a, q.counts.take a⟩
  rw [put_run (v := chunkV q1) (is := [.int init.length]) (by ev [E, chunk0, chunkV, q1])
    (by ev [E, e, len_chunks, Int.add_neg_cancel_right])] at h
  have hp : Value.put (chunkV q1) [.int init.length] (chunksV (init ++ [q])) = some (chunksV (init ++ [q1])) := by
    rw [chunksV, put_map chunkV (init ++ [q]) (by simp) (y := q1) rfl, chunks_set]; rfl
  simp only [update, E, e, List.getElem?_cons_succ, List.getElem?_cons_zero, hp] at h
  cases h
  obtain rfl : v = sweepV { s with ch := init ++ [q1, q2] } := Option.some.inj (hr.symm.trans (by
    ev [layers.sweepSplit, sweepV, sget0, sget1, sget2, sget3, sget4, sget5, sget6, sget7, sget9, chunksV, chunkV, q2, op_push]))
  have hp : pendT s.n s.ds s.order (init ++ [q1, q2]) = pendT s.n s.ds s.order s.ch := by
    rw [e, pendT_concat, chunkT_split s.n s.ds s.order hlen a]
    simp [pendT, q1, q2]
  have hq' : ∀ q' : RChunk, q'.level = q.level → q'.counts.length = q'.states.length → (∀ t ∈ q'.states, t ∈ q.states) →
      chunkOkB s.ds s.order s.rank q' = true := by
    intro q' e1 e2 e3
    simp only [chunkOkB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hq ⊢
    rw [e1]
    exact ⟨⟨hq.1.1, e2⟩, fun t ht => hq.2 t (e3 t ht)⟩
  refine (sweep_iff hS).mpr ⟨{ s with ch := init ++ [q1, q2] }, ⟨ok.scope, ok.so, ok.ranked, ?_, ?_, ?_⟩, rfl⟩
  · have := ok.chunks
    rw [e, List.all_append] at this
    simp only [Bool.and_eq_true] at this
    simp only [List.all_append, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true]
    refine ⟨this.1, hq' q1 rfl (by simp [q1, hlen]) fun t ht => List.mem_of_mem_drop ht,
      hq' q2 rfl (by simp [q2, hlen]) fun t ht => List.mem_of_mem_take ht⟩
  · dsimp only; rw [hp]; exact ok.lo
  · dsimp only; rw [hp]; exact ok.hi

end Cert.Layers
