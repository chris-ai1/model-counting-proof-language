import Horn.Proof.Rows
/-
The lists of nodes and facts in pieces: the data, and what the functions that read them and add to them compute. The functions for
`Nodes` and for `Facts` have the same bodies, so each proof here is for both.
-/
namespace Cert.Horn
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Diagrams

set_option linter.unusedSimpArgs false

variable {α : Type} {C : Calls}

/-- `Nodes` or `Facts`, as the proofs see them. -/
structure Pieces (α : Type) where
  pieces : List (List α)
  starts : List Int
  size : Int
  rounds : Int

/-- The whole list. -/
def Pieces.all (p : Pieces α) : List α := p.pieces.flatten

/-- What `nodesFit` checks: each piece starts where `starts` says, `size` is the length of the whole list, and `rounds` is not below 0. -/
def Pieces.fit (p : Pieces α) : Bool :=
  decide (p.starts.length = p.pieces.length) &&
    (List.range p.pieces.length).all (fun c => decide (iget p.starts c = ((p.pieces.take c).flatten.length : Int))) &&
    decide (p.size = p.all.length) && decide (0 ≤ p.rounds)

theorem Pieces.fit_iff (p : Pieces α) : p.fit = true ↔ p.starts.length = p.pieces.length ∧
    (∀ c < p.pieces.length, iget p.starts c = ((p.pieces.take c).flatten.length : Int)) ∧ p.size = p.all.length ∧ 0 ≤ p.rounds := by
  simp only [Pieces.fit, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, and_assoc]

def listV (e : α → Value) (xs : List α) : Value := .list (xs.map e).toArray

def piecesV (e : α → Value) (p : Pieces α) : Value :=
  .list #[.list (p.pieces.map (listV e)).toArray, ints p.starts, .int p.size, .int p.rounds]

/-- What `moreNodes` gives. -/
def Pieces.grow (p : Pieces α) (ms : List α) : Pieces α :=
  if ms.length = 0 then p
  else ⟨p.pieces ++ [ms], p.starts ++ [p.size], p.size + ms.length,
    if (2 : Int) ^ p.rounds.toNat < p.starts.length + 1 then p.rounds + 1 else p.rounds⟩

theorem nodesV_eq : nodesV = listV nodeV := rfl
theorem factsV_eq : factsV = listV factV := rfl

theorem len_list (e : α → Value) (xs : List α) : Op1.eval .len (listV e xs) = some (.int xs.length) := by simp [Op1.eval, listV]

theorem get_pieces (e : α → Value) {ps : List (List α)} {k : Nat} (h : k < ps.length) :
    Op2.eval .get (.list (ps.map (listV e)).toArray) (.int k) = some (listV e (ps.getD k [])) := by
  rw [op_get, get_map _ _ h, getD_eq h]

theorem len_pieces (e : α → Value) (ps : List (List α)) :
    Op1.eval .len (.list (ps.map (listV e)).toArray) = some (.int ps.length) := by simp [Op1.eval]

/-! The data -/

theorem pieces_ok {t : Ty} {e : α → Value} (he : ∀ v, t.Ok C v ↔ ∃ a, v = e a) (v : Value) :
    (Ty.cons (Ty.list (Ty.list t)) (Ty.cons (Ty.list Ty.int) (Ty.cons Ty.int (Ty.cons Ty.int Ty.nil)))).Ok C v ↔
      ∃ p : Pieces α, v = piecesV e p := by
  have hl := list_ok (list_ok he)
  constructor
  · rintro ⟨x1, _, rfl, h1, x2, _, e1, h2, x3, _, e2, ⟨size, rfl⟩, x4, _, e3, ⟨r, rfl⟩, e4⟩
    cases e1; cases e2; cases e3; cases e4
    obtain ⟨ps, rfl⟩ := (hl _).mp h1
    obtain ⟨starts, rfl⟩ := (ints_ok _).mp h2
    exact ⟨⟨ps, starts, size, r⟩, rfl⟩
  · rintro ⟨⟨ps, starts, size, r⟩, rfl⟩
    exact ⟨_, _, rfl, (hl _).mpr ⟨ps, rfl⟩, _, _, rfl, (ints_ok _).mpr ⟨_, rfl⟩, _, _, rfl, ⟨size, rfl⟩, _, _, rfl, ⟨r, rfl⟩, rfl⟩

/-! The whole list -/

theorem flatten_split (ps : List (List α)) {c : Nat} (hc : c < ps.length) :
    ps.flatten = (ps.take c).flatten ++ (ps[c] ++ (ps.drop (c + 1)).flatten) := by
  conv => lhs; rw [← List.take_append_drop c ps]
  rw [List.flatten_append, List.drop_eq_getElem_cons hc, List.flatten_cons]

/-- Element `j` of piece `c` is element `starts[c] + j` of the whole list. -/
theorem Pieces.get_all {p : Pieces α} (hf : p.fit = true) {c j : Nat} (hc : c < p.pieces.length) (hj : j < (p.pieces.getD c []).length) :
    iget p.starts c = ((p.pieces.take c).flatten.length : Int) ∧ (p.pieces.take c).flatten.length + j < p.all.length ∧
      p.all[(p.pieces.take c).flatten.length + j]? = (p.pieces.getD c [])[j]? := by
  rw [Pieces.fit_iff] at hf
  rw [getD_eq hc] at hj ⊢
  refine ⟨hf.2.1 c hc, ?_, ?_⟩
  · rw [Pieces.all, flatten_split _ hc]; simp; omega
  · rw [Pieces.all, flatten_split _ hc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left hj]

/-! `nodesFit` -/

def fitStep (ps : List (List α)) (starts : List Int) (k : Nat) (acc : Bool × Nat) : Bool × Nat :=
  (acc.1 && decide (iget starts k = (acc.2 : Int)), acc.2 + (ps.getD k []).length)

theorem fitStep_fold (ps : List (List α)) (starts : List Int) : ∀ n, n ≤ ps.length →
    (List.range n).foldl (fun acc k => fitStep ps starts k acc) (true, 0) =
      ((List.range n).all (fun c => decide (iget starts c = ((ps.take c).flatten.length : Int))), (ps.take n).flatten.length)
  | 0, _ => by simp
  | n + 1, h => by
    rw [range_fold_succ, fitStep_fold ps starts n (by omega), fitStep, List.range_succ, List.all_append,
      List.take_succ_eq_append_getElem (by omega), getD_eq (by omega)]
    simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, List.flatten_append, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.length_append]

theorem fit_run {f : Fn} (hb : f.body = horn.nodesFit.body) (hr : f.ret = horn.nodesFit.ret) (hl : f.locals = 3)
    (e : α → Value) (p : Pieces α) : f.run C [piecesV e p] = some (.bool p.fit) := by
  obtain ⟨ps, starts, size, r⟩ := p
  let P := piecesV e ⟨ps, starts, size, r⟩
  by_cases hlen : starts.length = ps.length
  · obtain ⟨env, h1, hp⟩ := loop_acc (C := C) (n := ps.length) (s := 3)
      (bound := .op1 .len (.op2 .get (.var 0) (.const (.int 0))))
      (body := .seq
        (.set 1 (.const (.list #[])) (.op2 .and (.var 1) (.op2 .eq (.op2 .get (.op2 .get (.var 0) (.const (.int 1))) (.var 3)) (.var 2))))
        (.set 2 (.const (.list #[])) (.op2 .add (.var 2) (.op1 .len (.op2 .get (.op2 .get (.var 0) (.const (.int 0))) (.var 3))))))
      (env := [P, .bool true, .int 0, .int 0])
      (fun k acc => fitStep ps starts k acc)
      (fun acc env => ∃ w, env = [P, .bool acc.1, .int acc.2, w]) (true, 0)
      (by ev [P, piecesV]) ⟨_, rfl⟩ (by
        rintro k ⟨b, s⟩ env hk ⟨w, rfl⟩
        refine ⟨_, ?_, .int k, rfl⟩
        ev [P, Stmt.exec, noPath, update, Value.put, piecesV, fitStep, get_ints' (show k < starts.length by omega), get_pieces e hk, len_list])
    obtain ⟨w, rfl⟩ := hp
    rw [fitStep_fold ps starts ps.length (Nat.le_refl _), List.take_length] at h1
    refine call_run (e := [P, .bool ((List.range ps.length).all fun c => decide (iget starts c = ((ps.take c).flatten.length : Int))),
      .int ps.flatten.length, w]) ?_ ?_
    · rw [hb, hl]; unfold horn.nodesFit; dsimp only
      refine seq_run (e := [P, .bool true, .int 0, .int 0]) ?_ (seq_run (e := [P, .bool true, .int 0, .int 0]) ?_ (ite_yes rfl h1))
      · rw [exec_put]; ev [P, piecesV, len_ints, len_pieces, hlen, noPath, update, Value.put, List.replicate]
      · ev [Stmt.exec, noPath, update, Value.put]
    · rw [hr]; unfold horn.nodesFit; dsimp only; ev [P, piecesV, Pieces.fit, Pieces.all, hlen]
      by_cases h : r < 0
      · simp [h, show ¬ 0 ≤ r by omega]
      · simp [h, show 0 ≤ r by omega]
  · refine call_run (e := [P, .bool false, .int 0, .int 0]) ?_ ?_
    · rw [hb, hl]; unfold horn.nodesFit; dsimp only
      refine seq_run (e := [P, .bool false, .int 0, .int 0]) ?_ (seq_run (e := [P, .bool false, .int 0, .int 0]) ?_ (ite_no rfl rfl))
      · rw [exec_put]; ev [P, piecesV, len_ints, len_pieces, hlen, noPath, update, Value.put, List.replicate]; omega
      · ev [Stmt.exec, noPath, update, Value.put]
    · rw [hr]; unfold horn.nodesFit; dsimp only; ev [P, piecesV, Pieces.fit, Pieces.all, hlen]

/-! `nodeList` -/

theorem cat_fold (ps : List (List α)) : ∀ n, n ≤ ps.length →
    (List.range n).foldl (fun acc k => acc ++ ps.getD k []) [] = (ps.take n).flatten
  | 0, _ => by simp
  | n + 1, h => by
    rw [range_fold_succ, cat_fold ps n (by omega), List.take_succ_eq_append_getElem (show n < ps.length by omega),
      getD_eq (show n < ps.length by omega), List.flatten_append]
    simp

theorem list_cat (e : α → Value) (xs ys : List α) : Op2.eval .cat (listV e xs) (listV e ys) = some (listV e (xs ++ ys)) := by
  simp [listV, op_cat]

theorem list_run {f : Fn} (hb : f.body = horn.nodeList.body) (hr : f.ret = horn.nodeList.ret) (hl : f.locals = 2)
    (e : α → Value) (p : Pieces α) : f.run C [piecesV e p] = some (listV e p.all) := by
  obtain ⟨ps, starts, size, r⟩ := p
  let P := piecesV e ⟨ps, starts, size, r⟩
  obtain ⟨env, h1, hp⟩ := loop_acc (C := C) (n := ps.length) (s := 2)
    (bound := .op1 .len (.op2 .get (.var 0) (.const (.int 0))))
    (body := .set 1 (.const (.list #[])) (.op2 .cat (.var 1) (.op2 .get (.op2 .get (.var 0) (.const (.int 0))) (.var 2))))
    (env := [P, listV e [], .int 0])
    (fun k acc => acc ++ ps.getD k [])
    (fun acc env => ∃ w, env = [P, listV e acc, w]) []
    (by ev [P, piecesV]) ⟨_, rfl⟩ (by
      rintro k acc env hk ⟨w, rfl⟩
      refine ⟨_, ?_, .int k, rfl⟩
      ev [P, Stmt.exec, noPath, update, Value.put, piecesV, get_pieces e hk, list_cat])
  obtain ⟨w, rfl⟩ := hp
  rw [cat_fold ps ps.length (Nat.le_refl _), List.take_length] at h1
  refine call_run (e := [P, listV e ps.flatten, w]) ?_ ?_
  · rw [hb, hl]; unfold horn.nodeList; dsimp only
    exact seq_run (e := [P, listV e [], .int 0]) (by rw [exec_put]; ev [P, List.replicate, listV]) h1
  · rw [hr]; unfold horn.nodeList; dsimp only; ev [Pieces.all]

/-! `moreNodes` -/

theorem Pieces.grow_fit {p : Pieces α} (hf : p.fit = true) (ms : List α) : (p.grow ms).fit = true := by
  unfold Pieces.grow
  split
  · exact hf
  · rw [Pieces.fit_iff] at hf ⊢
    obtain ⟨hl, hs, hz, hr⟩ := hf
    simp only [Pieces.all] at hz ⊢
    refine ⟨by simp [hl], fun c hc => ?_, by rw [hz]; simp, by split <;> omega⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hc
    by_cases hc' : c < p.pieces.length
    · rw [List.take_append_of_le_length (by omega), iget, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      have := hs c hc'
      rwa [iget, List.getD_eq_getElem?_getD] at this
    · have : c = p.pieces.length := by omega
      subst this
      rw [List.take_left, iget, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      simp [hl, hz]

theorem more_run {f : Fn} (hb : f.body = horn.moreNodes.body) (hr : f.ret = horn.moreNodes.ret) (hl : f.locals = 2)
    (e : α → Value) (p : Pieces α) (h0 : 0 ≤ p.rounds) (ms : List α) :
    f.run C [piecesV e p, listV e ms] = some (piecesV e (p.grow ms)) := by
  obtain ⟨ps, starts, size, R⟩ := p
  obtain ⟨R, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  let P := piecesV e ⟨ps, starts, size, R⟩
  let M := listV e ms
  let r' : Int := if (2 : Int) ^ R < starts.length + 1 then R + 1 else R
  have e2 : (Stmt.ite (.op2 .lt (.op1 .bit (.var 2)) (.op2 .add (.op1 .len (.op2 .get (.var 0) (.const (.int 1)))) (.const (.int 1))))
      (.set 2 (.const (.list #[])) (.op2 .add (.var 2) (.const (.int 1)))) .skip).exec C [P, M, .int R, .int 0] =
      some [P, M, .int r', .int 0] := by
    by_cases hc : (2 : Int) ^ R < starts.length + 1
    · refine ite_yes (by ev [P, piecesV, hc]) ?_
      rw [exec_put]; ev [r', hc]
    · refine ite_no (by ev [P, piecesV, hc]) ?_
      dsimp only [r']; rw [ite_eq_right_iff.mpr (fun h => absurd h hc)]; simp [Stmt.exec]
  refine call_run (e := [P, M, .int r', piecesV e (Pieces.grow ⟨ps, starts, size, R⟩ ms)]) ?_ ?_
  · rw [hb, hl]; unfold horn.moreNodes; dsimp only
    refine seq_run (e := [P, M, .int R, .int 0]) ?_ (seq_run e2 (seq_run (e := [P, M, .int r', P]) ?_ ?_))
    · rw [exec_put]; ev [P, M, piecesV, List.replicate]
    · rw [exec_put]; ev []
    · by_cases hm : ms.length = 0
      · refine ite_no (by ev [M, listV, hm]) ?_
        simp [Stmt.exec, Pieces.grow, hm, P]
      · refine ite_yes (by ev [M, listV]; omega) ?_
        rw [exec_put]; ev [P, M, r', piecesV, len_list, Pieces.grow, hm, ints, listV]
  · rw [hr]; unfold horn.moreNodes; dsimp only; ev []

/-! `nodeAt` -/

/-- Whatever piece `pieceOf` gives: the element read from it is the right one. -/
theorem at_some {f : Fn} (hb : f.body = horn.nodeAt.body) (hr : f.ret = horn.nodeAt.ret) (hl : f.locals = 1) (e : α → Value) {p : Pieces α}
    (hf : p.fit = true) {i : Int} {v : Value} (h : f.run C [piecesV e p, .int i] = some v) :
    ∃ k : Nat, i = k ∧ ∃ a, p.all[k]? = some a ∧ v = e a := by
  obtain ⟨env, h1, h2⟩ := call_some h
  rw [hb, hl] at h1
  rw [hr] at h2
  unfold horn.nodeAt at h1 h2
  dsimp only at h1 h2
  obtain ⟨y, -, rfl⟩ := set_some h1
  obtain ⟨x, z, hx, hz, hg⟩ := op2_some h2
  obtain ⟨x1, y1, hx1, hy1, hg1⟩ := op2_some hx
  have hx1' : x1 = .list (p.pieces.map (listV e)).toArray := by
    obtain ⟨ps, starts, size, r⟩ := p
    ev_at hx1 [piecesV, List.replicate]; exact hx1.symm
  have hy1' : y1 = y := by ev_at hy1 [List.replicate]; exact hy1.symm
  subst hx1' hy1'
  obtain ⟨c, rfl, xs, hxs, rfl⟩ := map_get hg1
  have hc : c < p.pieces.length := by
    by_cases hc : c < p.pieces.length
    · exact hc
    · rw [List.getElem?_eq_none (by omega)] at hxs; cases hxs
  have hxs' : p.pieces.getD c [] = xs := by rw [getD_eq hc]; exact Option.some.inj ((List.getElem?_eq_getElem hc).symm.trans hxs)
  obtain ⟨a1, b1, ha1, hb1, hz1⟩ := op2_some hz
  obtain ⟨a2, b2, ha2, hb2, hz2⟩ := op2_some hb1
  obtain ⟨a3, b3, ha3, hb3, hz3⟩ := op2_some hb2
  have hstarts : p.starts.length = p.pieces.length := ((Pieces.fit_iff p).mp hf).1
  have ha3' : a3 = ints p.starts := by
    obtain ⟨ps, starts, size, r⟩ := p
    ev_at ha3 [piecesV, List.replicate]; exact ha3.symm
  have hb3' : b3 = .int c := by ev_at hb3 [List.replicate]; exact hb3.symm
  subst ha3' hb3'
  rw [get_ints' (by omega)] at hz3
  cases hz3
  have ha2' : a2 = .int (-1) := by ev_at ha2 []; exact ha2.symm
  subst ha2'
  ev_at hz2 []
  subst hz2
  have ha1' : a1 = .int i := by ev_at ha1 [List.replicate]; exact ha1.symm
  subst ha1'
  ev_at hz1 []
  subst hz1
  obtain ⟨j, hj, a, ha, rfl⟩ := map_get hg
  have hjl : j < xs.length := by
    by_cases hjl : j < xs.length
    · exact hjl
    · rw [List.getElem?_eq_none (by omega)] at ha; cases ha
  obtain ⟨hs, -, hall⟩ := p.get_all hf hc (by rw [hxs']; exact hjl)
  refine ⟨(p.pieces.take c).flatten.length + j, ?_, a, ?_, rfl⟩
  · have := Value.int.inj hj; rw [hs] at this; push_cast; omega
  · rw [hall, hxs', ha]

/-! For `Nodes` and `Facts` -/

theorem nodeList_run (p : Pieces Raw) : horn.nodeList.call [piecesV nodeV p] = some (nodesV p.all) := list_run rfl rfl rfl nodeV p
theorem factList_run (p : Pieces RFact) : horn.factList.call [piecesV factV p] = some (factsV p.all) := list_run rfl rfl rfl factV p
theorem nodesFit_run (p : Pieces Raw) : horn.nodesFit.call [piecesV nodeV p] = some (.bool p.fit) := fit_run rfl rfl rfl nodeV p
theorem factsFit_run (p : Pieces RFact) : horn.factsFit.call [piecesV factV p] = some (.bool p.fit) := fit_run rfl rfl rfl factV p

theorem moreNodes_run (p : Pieces Raw) (h0 : 0 ≤ p.rounds) (ms : List Raw) :
    horn.moreNodes.call [piecesV nodeV p, nodesV ms] = some (piecesV nodeV (p.grow ms)) := more_run rfl rfl rfl nodeV p h0 ms
theorem moreFacts_run (p : Pieces RFact) (h0 : 0 ≤ p.rounds) (ms : List RFact) :
    horn.moreFacts.call [piecesV factV p, factsV ms] = some (piecesV factV (p.grow ms)) := more_run rfl rfl rfl factV p h0 ms

theorem rget_of {ds : List Raw} {k : Nat} {a : Raw} (h : ds[k]? = some a) : k < ds.length ∧ rget ds k = a := by
  have hk : k < ds.length := by
    by_cases hk : k < ds.length
    · exact hk
    · rw [List.getElem?_eq_none (by omega)] at h; cases h
  exact ⟨hk, by rw [rget, getD_eq hk]; exact Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans h)⟩

theorem fget_of {fs : List RFact} {k : Nat} {a : RFact} (h : fs[k]? = some a) : k < fs.length ∧ fget fs k = a := by
  have hk : k < fs.length := by
    by_cases hk : k < fs.length
    · exact hk
    · rw [List.getElem?_eq_none (by omega)] at h; cases h
  exact ⟨hk, by rw [fget, getD_eq hk]; exact Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans h)⟩

theorem nodeAt_some {p : Pieces Raw} (hf : p.fit = true) {i : Int} {v : Value} (h : horn.nodeAt.call [piecesV nodeV p, .int i] = some v) :
    ∃ k : Nat, i = k ∧ k < p.all.length ∧ v = nodeV (rget p.all k) := by
  obtain ⟨k, rfl, a, ha, rfl⟩ := at_some rfl rfl rfl nodeV hf h
  obtain ⟨hk, e⟩ := rget_of ha
  exact ⟨k, rfl, hk, by rw [e]⟩

theorem factAt_some {p : Pieces RFact} (hf : p.fit = true) {i : Int} {v : Value} (h : horn.factAt.call [piecesV factV p, .int i] = some v) :
    ∃ k : Nat, i = k ∧ k < p.all.length ∧ v = factV (fget p.all k) := by
  obtain ⟨k, rfl, a, ha, rfl⟩ := at_some rfl rfl rfl factV hf h
  obtain ⟨hk, e⟩ := fget_of ha
  exact ⟨k, rfl, hk, by rw [e]⟩

theorem Pieces.grow_all (p : Pieces α) (ms : List α) : (p.grow ms).all = p.all ++ ms := by
  unfold Pieces.grow Pieces.all
  split
  · rename_i h; simp [List.length_eq_zero_iff.mp h]
  · simp

theorem Pieces.grow_rounds {p : Pieces α} (h : 0 ≤ p.rounds) (ms : List α) : 0 ≤ (p.grow ms).rounds := by
  unfold Pieces.grow; split
  · exact h
  · dsimp only; split <;> omega

theorem pieces_size (e : α → Value) (p : Pieces α) : Op2.eval .get (piecesV e p) (.int 2) = some (.int p.size) := rfl

theorem Pieces.size_eq {p : Pieces α} (hf : p.fit = true) : p.size = p.all.length := ((Pieces.fit_iff p).mp hf).2.2.1

theorem Pieces.rounds_nn {p : Pieces α} (hf : p.fit = true) : 0 ≤ p.rounds := ((Pieces.fit_iff p).mp hf).2.2.2

end Cert.Horn
