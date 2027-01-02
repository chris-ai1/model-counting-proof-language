import Horn.Proof.Admitted
import Layers.Proof.Math
/-
What the helper functions of `layers.lib` compute.
-/
namespace Cert.Layers
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Diagrams Cert.Horn

set_option linter.unusedSimpArgs false

load_library layers

variable {C : Calls}

/-! `allFalse` -/

theorem allFalse_run {vs : List Bool} {t : List Int} (ht : ∀ a ∈ t, 0 ≤ a ∧ a < vs.length) :
    layers.allFalse.call [rowValue vs, ints t] = some (.bool (t.all fun a => !ofRow vs a.toNat)) := by
  refine (all_loop t (fun a => !ofRow vs a.toNat) (b := true) (E := fun a w => [rowValue vs, ints t, a, w])
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run rfl h) ?_
  · exact places
  · ev []
  · intro k hk b
    obtain ⟨h0, h1⟩ := ht _ (List.getElem_mem hk)
    obtain ⟨a, ea⟩ := Int.eq_ofNat_of_zero_le h0
    have g : Op2.eval .get (rowValue vs) (.int t[k]) = some (.bool (ofRow vs t[k].toNat)) := by
      rw [ea, rowValue, op_get, row_get (by omega)]; simp
    ev [get_ints hk, g]
  · ev [layers.allFalse]

/-! `waysFrom` -/

/-- What `waysFrom` counts: the rows that are false outside the variables `order[L..]`, where the state is alive. -/
def waysT (n : Nat) (ds : List Raw) (order : List Int) (L : Nat) (t : List Int) : Nat :=
  (table n).countP fun r => decide (cut n (setN (order.drop L)) (ofRow r) = r) && aliveB (nds ds) (ofRow r) (t.map Int.toNat)

theorem waysFrom_run {n : Nat} {ds : List Raw} {order t : List Int} {L : Nat} (hs : shapedB n ds = true)
    (hL : L ≤ order.length) (ho : ∀ v ∈ order, 0 ≤ v) (ht : ∀ a ∈ t, 0 ≤ a ∧ a < ds.length) :
    layers.waysFrom.call [.int n, nodesV ds, ints order, .int L, ints t] = some (.int (waysT n ds order L t)) := by
  have cAssignments : layers.waysFrom.calls[cnf.assignments.pos]? = some cnf.assignments.call := rfl
  have cRestrict : layers.waysFrom.calls[components.restrict.pos]? = some components.restrict.call := rfl
  have cValues : layers.waysFrom.calls[diagrams.values.pos]? = some diagrams.values.call := rfl
  have cAllFalse : layers.waysFrom.calls[layers.allFalse.pos]? = some layers.allFalse.call := rfl
  let E (a b c d e f : Value) : Env := [.int n, nodesV ds, ints order, .int L, ints t, a, b, c, d, e, f]
  obtain ⟨e1, h1, w1, rfl⟩ := loop_total (C := layers.waysFrom.calls) (n := order.length - L) (s := 6)
    (bound := .op2 .add (.op1 .len (.var 2)) (.op2 .mul (.const (.int (-1))) (.var 3)))
    (body := (layers.waysFrom.body.nth 1).round)
    (env := E (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0))
    (fun k e => ∃ w, e = E (.int (setN ((order.drop L).take k) : Nat)) w (.int 0) (.int 0) (.int 0) (.int 0))
    (by ev [E]; omega) ⟨.int 0, by simp [setN, E]⟩ (by
      rintro k e hk ⟨w, rfl⟩
      refine ⟨_, ?_, .int k, rfl⟩
      have hk' : k < (order.drop L).length := by simp; omega
      rw [setN_take_succ hk']
      have hv := ho _ (List.mem_of_mem_drop (List.getElem_mem hk'))
      obtain ⟨m, em⟩ := Int.eq_ofNat_of_zero_le hv
      have g : Op2.eval .get (ints order) (.int ((L : Int) + (k : Int))) = some (.int (m : Int)) := by
        rw [show (L : Int) + k = ((L + k : Nat) : Int) by push_cast; rfl, get_ints (by simp at hk'; omega), ← em,
          List.getElem_drop]
      have ea : order[L + k].natAbs = m := by rw [show order[L + k] = (order.drop L)[k] by simp, em]; simp
      ev [E, layers.waysFrom, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, noPath, update, Value.put, g, op_bit, join_pow, ea])
  have hlate : (order.drop L).take (order.length - L) = order.drop L := List.take_of_length_le (by simp)
  rw [hlate] at h1
  let p (r : List Bool) : Bool := decide (cut n (setN (order.drop L)) (ofRow r) = r) && aliveB (nds ds) (ofRow r) (t.map Int.toNat)
  obtain ⟨e2, h2, w2, w3, rfl⟩ := loop_total (C := layers.waysFrom.calls) (n := (table n).length) (s := 9)
    (bound := .op1 .len (.var 7))
    (body := (layers.waysFrom.body.nth 4).round)
    (env := E (.int (setN (order.drop L) : Nat)) w1 (rowsValue (table n)) (.int 0) (.int 0) (.int 0))
    (fun k e => ∃ w w', e = E (.int (setN (order.drop L) : Nat)) w1 (rowsValue (table n)) (.int ((table n).take k |>.countP p : Nat)) w w')
    (by ev [E, rowsValue]) ⟨.int 0, .int 0, by simp [E]⟩ (by
      rintro k e hk ⟨w, w', rfl⟩
      have hm := List.getElem_mem hk
      have hl := table_length hm
      have hv : ∀ a ∈ t, 0 ≤ a ∧ a < (vals (nds ds) (ofRow (table n)[k])).length := by
        intro a ha; rw [vals_length, nds_length]; exact ht a ha
      have ea : (t.all fun a => !ofRow (vals (nds ds) (ofRow (table n)[k])) a.toNat) = aliveB (nds ds) (ofRow (table n)[k]) (t.map Int.toNat) := by
        simp [aliveB, List.all_map, ofRow, ev, Function.comp_def]
      refine ⟨_, ?_, .int k, rowValue (table n)[k], rfl⟩
      rw [List.take_succ_eq_append_getElem hk, List.countP_append]
      cases hp : p (table n)[k]
      · simp only [p, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hp
        rcases hp with hp | hp
        · ev [E, layers.waysFrom, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, noPath, update, Value.put, get_rows hk, cRestrict,
            restrict_run hm, row_inj, hp]
          simp [p, hp]
        · have hc : cut n (setN (order.drop L)) (ofRow (table n)[k]) = (table n)[k] ∨ ¬ _ := Classical.em _
          rcases hc with hc | hc
          · ev [E, layers.waysFrom, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, noPath, update, Value.put, get_rows hk, cRestrict,
              restrict_run hm, row_inj, hc, cValues, values_run hs hl, cAllFalse, allFalse_run hv, ea, hp]
            simp [p, hp]
          · ev [E, layers.waysFrom, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, noPath, update, Value.put, get_rows hk, cRestrict,
              restrict_run hm, row_inj, hc]
            simp [p, hc]
      · simp only [p, Bool.and_eq_true, decide_eq_true_eq] at hp
        ev [E, layers.waysFrom, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, noPath, update, Value.put, get_rows hk, cRestrict,
          restrict_run hm, row_inj, hp.1, cValues, values_run hs hl, cAllFalse, allFalse_run hv, ea, hp.2]
        simp [p, hp])
  rw [List.take_of_length_le (Nat.le_refl _)] at h2
  refine call_run (seq_run rfl (seq_run h1 (seq_run (e := E (.int (setN (order.drop L) : Nat)) w1 (rowsValue (table n)) (.int 0) (.int 0) (.int 0)) ?_ (seq_run rfl h2)))) ?_
  · ev [E, layers.waysFrom, Stmt.nth, Stmt.drop, Stmt.exec, noPath, update, Value.put, cAssignments, assignments_run]
  · ev [E, layers.waysFrom, waysT]
    rfl

/-! Chunks -/

structure RChunk where
  level : Int
  states : List (List Int)
  counts : List Int

def chunkV (q : RChunk) : Value := .list #[.int q.level, cls q.states, ints q.counts]
def chunksV (ch : List RChunk) : Value := .list (ch.map chunkV).toArray
def dchunk : RChunk := ⟨0, [], []⟩
def qget (ch : List RChunk) (i : Nat) : RChunk := ch.getD i dchunk

theorem len_chunks (ch : List RChunk) : Op1.eval .len (chunksV ch) = some (.int ch.length) := by simp [Op1.eval, chunksV]
theorem get_chunks {ch : List RChunk} {k : Nat} (h : k < ch.length) : Op2.eval .get (chunksV ch) (.int k) = some (chunkV (qget ch k)) := by
  rw [chunksV, op_get, get_map _ _ h, qget, getD_eq h]
theorem chunk0 (q : RChunk) : Op2.eval .get (chunkV q) (.int 0) = some (.int q.level) := rfl
theorem chunk1 (q : RChunk) : Op2.eval .get (chunkV q) (.int 1) = some (cls q.states) := rfl
theorem chunk2 (q : RChunk) : Op2.eval .get (chunkV q) (.int 2) = some (ints q.counts) := rfl

theorem chunk_ok (v : Value) : layers.Chunk.Ok C v ↔ ∃ q, v = chunkV q := by
  constructor
  · rintro ⟨x1, _, rfl, ⟨a, rfl⟩, x2, _, e1, hb, x3, _, e2, hc, e3⟩
    cases e1; cases e2; cases e3
    obtain ⟨b, rfl⟩ := (cls_ok _).mp hb
    obtain ⟨c, rfl⟩ := (ints_ok _).mp hc
    exact ⟨⟨a, b, c⟩, rfl⟩
  · rintro ⟨⟨a, b, c⟩, rfl⟩
    exact ⟨_, _, rfl, ⟨a, rfl⟩, _, _, rfl, (cls_ok _).mpr ⟨b, rfl⟩, _, _, rfl, (ints_ok _).mpr ⟨c, rfl⟩, rfl⟩

theorem chunks_ok (v : Value) : (Ty.list layers.Chunk).Ok C v ↔ ∃ ch, v = chunksV ch := list_ok chunk_ok v

/-! `pending` -/

/-- The sum over the states of a chunk of their numbers times the ways from them. -/
def chunkT (n : Nat) (ds : List Raw) (order : List Int) (q : RChunk) : Int :=
  ((List.range q.states.length).map fun i => iget q.counts i * (waysT n ds order q.level.toNat (lget q.states i) : Int)).sum

def pendT (n : Nat) (ds : List Raw) (order : List Int) (ch : List RChunk) : Int := (ch.map (chunkT n ds order)).sum

/-- What `pending` needs of a chunk. -/
def ChunkIn (ds : List Raw) (order : List Int) (q : RChunk) : Prop :=
  0 ≤ q.level ∧ q.level ≤ order.length ∧ q.states.length ≤ q.counts.length ∧ ∀ t ∈ q.states, ∀ a ∈ t, 0 ≤ a ∧ a < ds.length

theorem pending_run {n : Nat} {ds : List Raw} {order : List Int} {ch : List RChunk} (hs : shapedB n ds = true)
    (ho : ∀ v ∈ order, 0 ≤ v) (hq : ∀ q ∈ ch, ChunkIn ds order q) :
    layers.pending.call [.int n, nodesV ds, ints order, chunksV ch] = some (.int (pendT n ds order ch)) := by
  have cWaysFrom : layers.pending.calls[layers.waysFrom.pos]? = some layers.waysFrom.call := rfl
  let E (a b c d : Value) : Env := [.int n, nodesV ds, ints order, chunksV ch, a, b, c, d]
  obtain ⟨e1, h1, w1, w2, w3, rfl⟩ := loop_total (C := layers.pending.calls) (n := ch.length) (s := 5)
    (bound := .op1 .len (.var 3)) (body := (layers.pending.body.nth 1).round) (env := E (.int 0) (.int 0) (.int 0) (.int 0))
    (fun k e => ∃ w w' w'', e = E (.int (pendT n ds order (ch.take k))) w w' w'') (by ev [E, len_chunks])
    ⟨.int 0, .int 0, .int 0, by simp [E, pendT]⟩ (by
      rintro k e hk ⟨w, w', w'', rfl⟩
      have hm := List.getElem_mem hk
      obtain ⟨l0, l1, l2, l3⟩ := hq _ hm
      obtain ⟨L, eL⟩ := Int.eq_ofNat_of_zero_le l0
      have eq : qget ch k = ch[k] := getD_eq hk
      obtain ⟨e2, h2, v1, rfl⟩ := loop_total (C := layers.pending.calls) (n := ch[k].states.length) (s := 7)
        (bound := .op1 .len (.op2 .get (.var 6) (.const (.int 1)))) (body := ((layers.pending.body.nth 1).round.nth 1).round)
        (env := E (.int (pendT n ds order (ch.take k))) (.int k) (chunkV ch[k]) w'')
        (fun i e => ∃ v, e = E (.int (pendT n ds order (ch.take k) +
          ((List.range i).map fun j => iget ch[k].counts j * (waysT n ds order ch[k].level.toNat (lget ch[k].states j) : Int)).sum))
          (.int k) (chunkV ch[k]) v) (by ev [E, chunk1]) ⟨w'', by simp [E]⟩ (by
          rintro i e hi ⟨v, rfl⟩
          refine ⟨_, ?_, .int i, rfl⟩
          have hst : ∀ a ∈ ch[k].states[i], 0 ≤ a ∧ a < ds.length := l3 _ (List.getElem_mem hi)
          have hw := waysFrom_run (L := L) hs (by omega) ho hst
          have ec : iget ch[k].counts i = ch[k].counts[i] := iget_eq (by omega)
          have es : lget ch[k].states i = ch[k].states[i] := lget_eq hi
          rw [List.range_succ, List.map_append, List.sum_append]
          ev [E, layers.pending, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, noPath, update, Value.put, chunk0, chunk1, chunk2,
            get_ints (show i < ch[k].counts.length by omega), get_cls hi, cWaysFrom, eL, hw, ec, es]
          simp [Int.add_assoc])
      refine ⟨_, seq_run ?_ h2, .int k, chunkV ch[k], v1, ?_⟩
      · ev [E, layers.pending, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, noPath, update, Value.put, get_chunks hk, eq]
      · rw [List.take_succ_eq_append_getElem hk]
        simp only [E, pendT, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, chunkT,
          Int.add_zero])
  rw [List.take_of_length_le (Nat.le_refl _)] at h1
  exact call_run (seq_run (e := E (.int 0) (.int 0) (.int 0) (.int 0)) rfl h1) (by ev [E, layers.pending])

/-! `chunksOk` -/

theorem shapedB_var {n : Nat} {ds : List Raw} (h : shapedB n ds = true) {i : Nat} (hi : i < ds.length) :
    0 ≤ ds[i].1 ∧ ds[i].1 ≤ n := by
  have := shapedB_node h hi
  unfold nodeB at this
  split at this
  · simp at this; omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at this; omega

/-- Node `a` is there, and tests no variable before level `L`, as `chunksOk` checks it. -/
def atB (ds : List Raw) (rank : List Int) (L a : Int) : Bool :=
  (!decide (a < 0) && decide (a < ds.length)) && (decide (a < 2) || !decide (iget rank (rget ds a.toNat).1.toNat < L))

def chunkOkB (ds : List Raw) (order rank : List Int) (q : RChunk) : Bool :=
  ((!decide (q.level < 0) && !decide ((order.length : Int) < q.level)) && decide (q.counts.length = q.states.length)) &&
    q.states.all fun t => t.all (atB ds rank q.level)

theorem chunksOk_run {n : Nat} {ds : List Raw} {order rank : List Int} {ch : List RChunk} (hs : shapedB n ds = true)
    (hr : rank.length = n + 1) :
    layers.chunksOk.call [nodesV ds, ints order, ints rank, chunksV ch] = some (.bool (ch.all (chunkOkB ds order rank))) := by
  let E (a4 a5 a6 a7 a8 a9 a10 a11 : Value) : Env := [nodesV ds, ints order, ints rank, chunksV ch, a4, a5, a6, a7, a8, a9, a10, a11]
  obtain ⟨e1, h1, w5, w6, w7, w8, w9, w10, w11, rfl⟩ := loop_total (C := layers.chunksOk.calls) (n := ch.length) (s := 5)
    (bound := .op1 .len (.var 3)) (body := (layers.chunksOk.body.nth 1).round)
    (env := E (.bool true) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0))
    (fun c e => ∃ w5 w6 w7 w8 w9 w10 w11, e = E (.bool ((ch.take c).all (chunkOkB ds order rank))) w5 w6 w7 w8 w9 w10 w11)
    (by ev [E, len_chunks]) ⟨.int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, by simp [E]⟩ (by
      rintro c e hc ⟨w5, w6, w7, w8, w9, w10, w11, rfl⟩
      have eq : qget ch c = ch[c] := getD_eq hc
      generalize hq : ch[c] = q at eq
      let B0 := (ch.take c).all (chunkOkB ds order rank) &&
        ((!decide (q.level < 0) && !decide ((order.length : Int) < q.level)) && decide (q.counts.length = q.states.length))
      -- the loop over the states
      obtain ⟨e2, h2, v7, v8, v9, v10, v11, rfl⟩ := loop_total (C := layers.chunksOk.calls) (n := q.states.length) (s := 7)
        (bound := .op1 .len (.op2 .get (.var 6) (.const (.int 1)))) (body := ((layers.chunksOk.body.nth 1).round.nth 2).round)
        (env := E (.bool B0) (.int c) (chunkV q) w7 w8 w9 w10 w11)
        (fun i e => ∃ v7 v8 v9 v10 v11, e = E (.bool (B0 && (q.states.take i).all fun t => t.all (atB ds rank q.level)))
          (.int c) (chunkV q) v7 v8 v9 v10 v11) (by ev [E, chunk1]) ⟨w7, w8, w9, w10, w11, by simp [E]⟩ (by
          rintro i e hi ⟨v7, v8, v9, v10, v11, rfl⟩
          generalize ht : q.states[i] = t
          let B1 := B0 && (q.states.take i).all fun t => t.all (atB ds rank q.level)
          obtain ⟨e3, h3, u9, u10, u11, rfl⟩ := loop_total (C := layers.chunksOk.calls) (n := t.length) (s := 9)
            (bound := .op1 .len (.var 8)) (body := (((layers.chunksOk.body.nth 1).round.nth 2).round.nth 1).round)
            (env := E (.bool B1) (.int c) (chunkV q) (.int i) (ints t) v9 v10 v11)
            (fun k e => ∃ u9 u10 u11, e = E (.bool (B1 && (t.take k).all (atB ds rank q.level)))
              (.int c) (chunkV q) (.int i) (ints t) u9 u10 u11) (by ev [E]) ⟨v9, v10, v11, by simp [E]⟩ (by
              rintro k e hk ⟨u9, u10, u11, rfl⟩
              generalize ha : t[k] = a
              have g := get_ints hk
              rw [ha] at g
              refine ⟨E (.bool ((B1 && (t.take k).all (atB ds rank q.level)) && atB ds rank q.level a)) (.int c) (chunkV q) (.int i)
                (ints t) (.int k) (.int a) (.bool (atB ds rank q.level a)), ?_, .int k, .int a, .bool (atB ds rank q.level a), ?_⟩
              · by_cases h0 : ¬ a < 0 ∧ a < ds.length
                · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a by omega)
                  have hm : m < ds.length := by omega
                  obtain ⟨v0, v1⟩ := shapedB_var hs hm
                  have gv := get_int_ints (cs := rank) (j := ds[m].1) v0 (by omega)
                  have er : rget ds m = ds[m] := getD_eq hm
                  ev [E, layers.chunksOk, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, noPath, update, Value.put, g, get_nodes hm,
                    node0, gv, chunk0, atB, er, h0, hm, len_nodes]
                · by_cases h1 : a < 0
                  · ev [E, layers.chunksOk, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, noPath, update, Value.put, g, atB, h1, len_nodes]
                  · have h2 : ¬ a < ds.length := fun h => h0 ⟨h1, h⟩
                    ev [E, layers.chunksOk, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, noPath, update, Value.put, g, atB, h1, h2,
                      len_nodes]
              · rw [List.take_succ_eq_append_getElem hk, List.all_append, ha]; simp [Bool.and_assoc])
          refine ⟨_, seq_run ?_ h3, .int i, ints t, u9, u10, u11, ?_⟩
          · ev [E, layers.chunksOk, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, noPath, update, Value.put, chunk1, get_cls hi, ht]
            rfl
          · have eb : (B1 && (t.take t.length).all (atB ds rank q.level)) =
                (B0 && (q.states.take (i + 1)).all fun t => t.all (atB ds rank q.level)) := by
              rw [List.take_of_length_le (Nat.le_refl _), List.take_succ_eq_append_getElem hi, List.all_append, ht]
              simp [B1, Bool.and_assoc]
            rw [eb])
      refine ⟨_, seq_run (e := E (.bool ((ch.take c).all (chunkOkB ds order rank))) (.int c) (chunkV q) w7 w8 w9 w10 w11) ?_
        (seq_run ?_ h2), .int c, chunkV q, v7, v8, v9, v10, v11, ?_⟩
      · ev [E, layers.chunksOk, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, noPath, update, Value.put, get_chunks hc, eq]
      · ev [E, layers.chunksOk, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, noPath, update, Value.put, chunk0, chunk1, chunk2, B0]
        simp [Bool.and_assoc, Int.natCast_inj]
      · have eb : (B0 && (q.states.take q.states.length).all fun t => t.all (atB ds rank q.level)) =
            (ch.take (c + 1)).all (chunkOkB ds order rank) := by
          rw [List.take_of_length_le (Nat.le_refl _), List.take_succ_eq_append_getElem hc, List.all_append, hq]
          simp [B0, chunkOkB, Bool.and_assoc]
        rw [eb])
  rw [List.take_of_length_le (Nat.le_refl _)] at h1
  exact call_run (seq_run (e := E (.bool true) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0)) rfl h1)
    (by ev [E, layers.chunksOk])

/-! `ranked` -/

/-- What `ranked` says, if it says true. -/
structure RankedF (n S : Nat) (ds : List Raw) (order rank : List Int) : Prop where
  len : rank.length = n + 1
  shaped : shapedB n ds = true
  ord : ∀ i (h : i < order.length), 0 < order[i] ∧ order[i] ≤ n ∧ S.testBit order[i].toNat = true ∧ iget rank order[i].toNat = i
  inv : ∀ v, v ≤ n → S.testBit v = true → 0 ≤ iget rank v ∧ iget rank v < order.length ∧ iget order (iget rank v).toNat = v
  nodes : ∀ i (h : i < ds.length), 2 ≤ i → S.testBit ds[i].1.toNat = true ∧
    (ds[i].2.1 < 2 ∨ iget rank ds[i].1.toNat < iget rank (rget ds ds[i].2.1.toNat).1.toNat) ∧
    (ds[i].2.2 < 2 ∨ iget rank ds[i].1.toNat < iget rank (rget ds ds[i].2.2.toNat).1.toNat)

theorem ranked_facts {n : Nat} {set : Int} {ds : List Raw} {order rank : List Int}
    (h : layers.ranked.call [.int n, .int set, nodesV ds, ints order, ints rank] = some (.bool true)) :
    ∃ S : Nat, set = S ∧ RankedF n S ds order rank := by
  have cHas : layers.ranked.calls[components.has.pos]? = some components.has.call := rfl
  have cShaped : layers.ranked.calls[diagrams.shaped.pos]? = some diagrams.shaped.call := rfl
  let E (a5 a6 a7 a8 a9 : Value) : Env := [.int n, .int set, nodesV ds, ints order, ints rank, a5, a6, a7, a8, a9]
  obtain ⟨env, h, hr⟩ := call_some h
  have e0 : [.int n, .int set, nodesV ds, ints order, ints rank] ++ List.replicate layers.ranked.locals (Value.int 0) =
      E (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) := by simp [E, layers.ranked, List.replicate]
  rw [e0] at h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  obtain rfl : x = .bool (decide (rank.length = n + 1) && shapedB n ds && !decide (set < 0)) :=
    Option.some.inj (hx.symm.trans (by
      ev [E, cShaped, shaped_run]
      have : ((rank.length : Int) = (n : Int) + 1) ↔ rank.length = n + 1 := by omega
      simp only [this]))
  rcases ite_some h with ⟨hc, h⟩ | ⟨hc, h⟩
  rotate_left
  · cases h
    ev_at hr [E, layers.ranked]
    ev_at hc [E]
    exact absurd (hc hr.1.1 hr.1.2) (by omega)
  ev_at hc [E]
  obtain ⟨⟨hlen, hs⟩, hset⟩ := hc
  obtain ⟨S, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ set by omega)
  have eE : (E (.int 0) (.int 0) (.int 0) (.int 0) (.int 0)).set 5
      (.bool (decide (rank.length = n + 1) && shapedB n ds && !decide ((S : Int) < 0))) = E (.bool true) (.int 0) (.int 0) (.int 0) (.int 0) := by
    simp [E, hlen, hs]
  rw [eE] at h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨e3, h3, h4⟩ := seq_some h
  -- the order
  obtain ⟨b1, w6, w7, w8, w9, rfl, f1⟩ := loop_inv (n := order.length)
    (fun j e => ∃ b w6 w7 w8 w9, e = E (.bool b) w6 w7 w8 w9 ∧ (b = true → ∀ i (hi : i < order.length), i < j →
      0 < order[i] ∧ order[i] ≤ n ∧ S.testBit order[i].toNat = true ∧ iget rank order[i].toNat = i)) h2 (by ev [E])
    ⟨true, _, _, _, _, rfl, fun _ i _ hi => absurd hi (by omega)⟩ (by
      rintro j e e' hj ⟨b, w6, w7, w8, w9, rfl, ih⟩ h
      rw [show (E (.bool b) w6 w7 w8 w9).set 6 (.int j) = E (.bool b) (.int j) w7 w8 w9 by simp [E]] at h
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨x, hx, rfl⟩ := set_some h1
      obtain rfl : x = .int order[j] := Option.some.inj (hx.symm.trans (by ev [E, get_ints hj]))
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨y, hy, rfl⟩ := set_some h1
      obtain rfl : y = .bool (decide (0 < order[j]) && !decide ((n : Int) < order[j])) := Option.some.inj (hy.symm.trans (by ev [E]))
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨z, hz, rfl⟩ := set_some h
      rcases ite_some h1 with ⟨hc, h1⟩ | ⟨hc, h1⟩
      · ev_at hc [E]
        obtain ⟨m, em⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ order[j] by omega)
        obtain ⟨u, hu, rfl⟩ := set_some h1
        have gr := get_ints' (c := rank) (k := m) (by omega)
        obtain rfl : u = .bool (S.testBit m && decide (iget rank m = j)) :=
          Option.some.inj (hu.symm.trans (by ev [E, em, cHas, has_run, gr]))
        obtain rfl : z = .bool (b && (S.testBit m && decide (iget rank m = j))) := Option.some.inj (hz.symm.trans (by ev [E]))
        refine ⟨b && (S.testBit m && decide (iget rank m = j)), .int j, .int order[j], .bool (S.testBit m && decide (iget rank m = j)),
          w9, by simp [E], fun hb i hi hij => ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        by_cases e : i = j
        · subst e
          rw [em] at hc ⊢
          exact ⟨hc.1, hc.2, by simpa using hb.2.1, by simpa using hb.2.2⟩
        · exact ih hb.1 i hi (by omega)
      · cases h1
        obtain rfl : z = .bool (b && (decide (0 < order[j]) && !decide ((n : Int) < order[j]))) := Option.some.inj (hz.symm.trans (by ev [E]))
        refine ⟨b && (decide (0 < order[j]) && !decide ((n : Int) < order[j])), .int j, .int order[j],
          .bool (decide (0 < order[j]) && !decide ((n : Int) < order[j])), w9, by simp [E], fun hb i hi hij => ?_⟩
        ev_at hc [E]
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hb
        exact absurd (hc hb.2.1) (by omega))
  replace f1 : b1 = true → ∀ i (hi : i < order.length), 0 < order[i] ∧ order[i] ≤ n ∧ S.testBit order[i].toNat = true ∧ iget rank order[i].toNat = i := fun hb i hi => f1 hb i hi hi
  -- the places
  obtain ⟨b2, v6, v7, v8, v9, rfl, f2, g1⟩ := loop_inv (n := rank.length)
    (fun j e => ∃ b v6 v7 v8 v9, e = E (.bool b) v6 v7 v8 v9 ∧ (b = true → ∀ v, v < j → v ≤ n → S.testBit v = true →
      0 ≤ iget rank v ∧ iget rank v < order.length ∧ iget order (iget rank v).toNat = v) ∧ (b = true → ∀ i (hi : i < order.length), 0 < order[i] ∧ order[i] ≤ n ∧ S.testBit order[i].toNat = true ∧ iget rank order[i].toNat = i)) h3 (by ev [E])
    ⟨b1, w6, w7, w8, w9, rfl, fun _ v hv => absurd hv (by omega), f1⟩ (by
      rintro j e e' hj ⟨b, v6, v7, v8, v9, rfl, ih, ih1⟩ h
      rw [show (E (.bool b) v6 v7 v8 v9).set 7 (.int j) = E (.bool b) v6 (.int j) v8 v9 by simp [E]] at h
      rcases ite_some h with ⟨hc, h⟩ | ⟨hc, h⟩
      · have hb : S.testBit j = true := by ev_at hc [E, cHas, has_run]; exact hc
        have gr := get_ints' (c := rank) (k := j) hj
        obtain ⟨e1, h1, h⟩ := seq_some h
        obtain ⟨x, hx, rfl⟩ := set_some h1
        obtain rfl : x = .bool (!decide (iget rank j < 0) && decide (iget rank j < order.length)) :=
          Option.some.inj (hx.symm.trans (by ev [E, gr]))
        obtain ⟨e1, h1, h⟩ := seq_some h
        obtain ⟨z, hz, rfl⟩ := set_some h
        rcases ite_some h1 with ⟨hc2, h1⟩ | ⟨hc2, h1⟩
        · ev_at hc2 [E]
          obtain ⟨r, er⟩ := Int.eq_ofNat_of_zero_le hc2.1
          have go := get_ints' (c := order) (k := r) (by omega)
          obtain ⟨u, hu, rfl⟩ := set_some h1
          obtain rfl : u = .bool (decide (iget order r = j)) := Option.some.inj (hu.symm.trans (by ev [E, gr, er, go]))
          obtain rfl : z = .bool (b && decide (iget order r = j)) := Option.some.inj (hz.symm.trans (by ev [E]))
          refine ⟨b && decide (iget order r = j), v6, .int j, .bool (decide (iget order r = j)), v9, by simp [E], fun hb' v hv hvn hvb => ?_,
            fun hb' => ih1 (by simp at hb'; exact hb'.1)⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'
          by_cases e : v = j
          · subst e
            refine ⟨hc2.1, hc2.2, ?_⟩
            rw [er]; simpa using hb'.2
          · exact ih hb'.1 v (by omega) hvn hvb
        · cases h1
          obtain rfl : z = .bool (b && (!decide (iget rank j < 0) && decide (iget rank j < order.length))) :=
            Option.some.inj (hz.symm.trans (by ev [E]))
          refine ⟨b && (!decide (iget rank j < 0) && decide (iget rank j < order.length)), v6, .int j,
            .bool (!decide (iget rank j < 0) && decide (iget rank j < order.length)), v9, by simp [E],
            fun hb' => ?_, fun hb' => ?_⟩
          · ev_at hc2 [E]
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hb'
            exact absurd (hc2 (by omega)) (by omega)
          · exact ih1 (by simp at hb'; exact hb'.1)
      · cases h
        have hb : S.testBit j = false := by ev_at hc [E, cHas, has_run]; exact hc
        refine ⟨b, v6, .int j, v8, v9, by simp [E], fun hb' v hv hvn hvb => ?_, ih1⟩
        by_cases e : v = j
        · subst e; rw [hb] at hvb; cases hvb
        · exact ih hb' v (by omega) hvn hvb)
  replace f2 : b2 = true → ∀ v, v ≤ n → S.testBit v = true →
      0 ≤ iget rank v ∧ iget rank v < order.length ∧ iget order (iget rank v).toNat = v := fun hb v hvn => f2 hb v (by omega) hvn
  obtain ⟨b3, u6, u7, u8, u9, rfl, f3, g3⟩ := loop_inv (n := ds.length)
    (fun j e => ∃ b u6 u7 u8 u9, e = E (.bool b) u6 u7 u8 u9 ∧ (b = true → ∀ i (hi : i < ds.length), i < j → (2 ≤ i → S.testBit ds[i].1.toNat = true ∧ (ds[i].2.1 < 2 ∨ iget rank ds[i].1.toNat < iget rank (rget ds ds[i].2.1.toNat).1.toNat) ∧ (ds[i].2.2 < 2 ∨ iget rank ds[i].1.toNat < iget rank (rget ds ds[i].2.2.toNat).1.toNat))) ∧
      (b = true → b2 = true)) h4 (by ev [E, len_nodes])
    ⟨b2, v6, v7, v8, v9, rfl, fun _ i _ hi => absurd hi (by omega), id⟩ (by
      rintro j e e' hj ⟨b, u6, u7, u8, u9, rfl, ih, ih1⟩ h
      rw [show (E (.bool b) u6 u7 u8 u9).set 6 (.int j) = E (.bool b) (.int j) u7 u8 u9 by simp [E]] at h
      rcases ite_some h with ⟨hc, h⟩ | ⟨hc, h⟩
      · have hj2 : 2 ≤ j := by ev_at hc [E]; omega
        obtain ⟨v, lo, hi', hd, v0, v1, hlo, hhi⟩ := shapedB_inner hs hj hj2
        have gd := get_nodes hj
        rw [hd] at gd
        have glo := get_nodes (show lo < ds.length by omega)
        have ghi := get_nodes (show hi' < ds.length by omega)
        obtain ⟨l0, l1⟩ := shapedB_var hs (show lo < ds.length by omega)
        obtain ⟨k0, k1⟩ := shapedB_var hs (show hi' < ds.length by omega)
        have gv := get_int_ints (cs := rank) (j := (v : Int)) (by omega) (by omega)
        have gl := get_int_ints (cs := rank) (j := ds[lo].1) l0 (by omega)
        have gh := get_int_ints (cs := rank) (j := ds[hi'].1) k0 (by omega)
        have er1 : rget ds lo = ds[lo] := getD_eq (by omega)
        have er2 : rget ds hi' = ds[hi'] := getD_eq (by omega)
        by_cases hv : S.testBit v = true
        · ev_at h [E, Stmt.exec, noPath, update, Value.put, cHas, has_run, gd, node0, node1, node2, glo, ghi, gv, gl, gh, hv]
          subst h
          refine ⟨_, .int j, u7, _, nodeV (↑v, ↑lo, ↑hi'), rfl, fun hb i hi hij hi2 => ?_, fun hb => ih1 (by simp at hb; exact hb.1)⟩
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hb
          by_cases e : i = j
          · subst e
            rw [hd]
            simp only [Int.toNat_natCast, er1, er2]
            exact ⟨hv, hb.2.1, hb.2.2⟩
          · exact ih hb.1 i hi (by omega) hi2
        · ev_at h [E, Stmt.exec, noPath, update, Value.put, cHas, has_run, gd, node0, node1, node2, glo, ghi, gv, gl, gh, hv]
          subst h
          exact ⟨false, .int j, u7, .bool false, nodeV (↑v, ↑lo, ↑hi'), rfl, fun hb => absurd hb (by simp),
            fun hb => absurd hb (by simp)⟩
      · cases h
        have hj2 : j < 2 := by ev_at hc [E]; omega
        refine ⟨b, .int j, u7, u8, u9, by simp [E], fun hb i hi hij hi2 => ih hb i hi (by omega) hi2, ih1⟩)
  have hb3 : b3 = true := by ev_at hr [E, layers.ranked]; exact hr
  exact ⟨S, rfl, hlen, hs, g1 (g3 hb3), f2 (g3 hb3), fun i hi hi2 => f3 hb3 i hi hi hi2⟩

end Cert.Layers