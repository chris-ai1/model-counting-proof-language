import Weights.Proof.Math
import Components.Proof.Admitted
/-
What the definitions in `weights.lib` compute.
-/
namespace Cert.Weights
open Cert Cert.Count Cert.Cnf Cert.Components

set_option linter.unusedSimpArgs false

load_library weights


/-! Numbers and weights as data -/

def pairValue (l : List Frac) : Value := .list (l.map Frac.value).toArray
def wsValue (wl : List (List Frac)) : Value := .list (wl.map pairValue).toArray

theorem get_ws {wl : List (List Frac)} {k : Nat} (h : k < wl.length) : Op2.eval .get (wsValue wl) (.int k) = some (pairValue wl[k]) :=
  get_map _ _ h
theorem get_pair {l : List Frac} {k : Nat} (h : k < l.length) : Op2.eval .get (pairValue l) (.int k) = some l[k].value := get_map _ _ h
theorem len_ws (wl : List (List Frac)) : Op1.eval .len (wsValue wl) = some (.int wl.length) := by simp [Op1.eval, wsValue]
theorem len_pair (l : List Frac) : Op1.eval .len (pairValue l) = some (.int l.length) := by simp [Op1.eval, pairValue]

theorem numAdd_run (a b : Frac) : weights.numAdd.call [a.value, b.value] = some (fadd a b).value := rfl
theorem numMul_run (a b : Frac) : weights.numMul.call [a.value, b.value] = some (fmul a b).value := rfl

theorem numEqual_run (a b : Frac) : weights.numEqual.call [a.value, b.value] = some (.bool (feq a b)) := by
  refine call_run rfl ?_
  ev [weights.numEqual, List.replicate, Frac.value, feq]

theorem choose_run (c : Bool) (y n : Value) : weights.choose.call [.bool c, y, n] = some (if c then y else n) := by
  cases c <;> rfl

def okPairB (l : List Frac) : Bool := decide (l.length = 2) && l.all fun q => decide (0 < q.den)

theorem okPair_run (l : List Frac) : weights.okPair.call [pairValue l] = some (.bool (okPairB l)) := by
  refine (all_loop l (fun q => decide (0 < q.den)) (b := decide (l.length = 2)) (E := fun a w => [pairValue l, a, w])
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run (e := [pairValue l, .bool (decide (l.length = 2)), .int 0]) ?_ h) rfl
  · exact places
  · ev [len_pair]
  · intro k h b
    ev [get_pair h, Frac.value]
  · rw [exec_put]; ev [weights.okPair, List.replicate, len_pair]; omega

def okB (n : Int) (wl : List (List Frac)) : Bool := decide ((wl.length : Int) = n) && wl.all okPairB

theorem okWeights_run (n : Int) (wl : List (List Frac)) : weights.okWeights.call [.int n, wsValue wl] = some (.bool (okB n wl)) := by
  refine (all_loop wl okPairB (b := decide ((wl.length : Int) = n)) (E := fun a w => [.int n, wsValue wl, a, w])
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run (e := [.int n, wsValue wl, .bool (decide ((wl.length : Int) = n)), .int 0]) ?_ h) rfl
  · exact places
  · ev [len_ws]
  · intro k h b
    ev [get_ws h, show weights.okWeights.calls[weights.okPair.pos]? = some weights.okPair.call from rfl, okPair_run]
  · rw [exec_put]; ev [weights.okWeights, List.replicate, len_ws]

/-- A pair of weights for each of the `n` variables, with denominators above 0. -/
def OkW (n : Nat) (wl : List (List Frac)) : Prop := wl.length = n ∧ ∀ l ∈ wl, l.length = 2 ∧ ∀ q ∈ l, 0 < q.den

theorem okB_iff {n : Nat} {wl : List (List Frac)} : okB n wl = true ↔ OkW n wl := by
  simp [okB, okPairB, OkW]
  intro _; omega

/-! The weight of an assignment -/

/-- The weight of variable `v` with the value `b`, as three integers. -/
def fw (wl : List (List Frac)) (v : Nat) (b : Bool) : Frac := (wl.getD (v - 1) []).getD (if b then 0 else 1) fone

/-- The weights as numbers. -/
def wfun (wl : List (List Frac)) (v : Nat) (b : Bool) : Num := (fw wl v b).num

theorem fw_den {n : Nat} {wl : List (List Frac)} (hw : OkW n wl) (v : Nat) (b : Bool) : 0 < (fw wl v b).den := by
  unfold fw
  by_cases h : v - 1 < wl.length
  · have := hw.2 _ (List.getElem_mem h)
    have e : wl.getD (v - 1) [] = wl[v - 1] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    rw [e]
    have hk : (if b then 0 else 1) < wl[v - 1].length := by rw [this.1]; cases b <;> simp
    have e : wl[v - 1].getD (if b then 0 else 1) fone = wl[v - 1][if b then 0 else 1] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rw [e]
    exact this.2 _ (List.getElem_mem hk)
  · have e : wl.getD (v - 1) [] = [] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]
    rw [e]
    cases b <;> decide

/-- The weight that `σ` gives to variable `i + 1`, if it is in `V`. -/
def rowF (wl : List (List Frac)) (V : Nat) (σ : Assignment) (i : Nat) : Frac :=
  if V.testBit (i + 1) then fw wl (i + 1) (σ (i + 1)) else fone

theorem rowWeight_run {n : Nat} {wl : List (List Frac)} {r : List Bool} (hw : OkW n wl) (hr : r.length = n + 1) (V : Nat) {i : Nat}
    (hi : i < n) : weights.rowWeight.call [wsValue wl, .int V, rowValue r, .int i] = some (rowF wl V (ofRow r) i).value := by
  have cHas : weights.rowWeight.calls[components.has.pos]? = some components.has.call := rfl
  have run := has_run V (i + 1)
  have hi' : i < wl.length := by rw [hw.1]; exact hi
  have hl := (hw.2 _ (List.getElem_mem hi')).1
  have row := get_row (r := r) (k := i + 1) (by omega)
  push_cast at run row
  have e0 : fw wl (i + 1) true = wl[i][0] := by
    simp [fw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem (show 0 < wl[i].length by omega)]
  have e1 : fw wl (i + 1) false = wl[i][1] := by
    simp [fw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem (show 1 < wl[i].length by omega)]
  have g0 : Op2.eval .get (pairValue wl[i]) (.int 0) = some wl[i][0].value := get_pair (l := wl[i]) (k := 0) (by omega)
  have g1 : Op2.eval .get (pairValue wl[i]) (.int 1) = some wl[i][1].value := get_pair (l := wl[i]) (k := 1) (by omega)
  unfold weights.rowWeight.call Fn.run weights.rowWeight rowF
  cases hV : V.testBit (i + 1)
  · rw [hV] at run
    ev [Stmt.exec, List.replicate, update, Value.put, cHas, run, fone, Frac.value]
  · rw [hV] at run
    cases hb : ofRow r (i + 1)
    · rw [hb] at row
      ev [Stmt.exec, List.replicate, update, Value.put, cHas, run, row, get_ws hi', g0, g1, e0, e1]
    · rw [hb] at row
      ev [Stmt.exec, List.replicate, update, Value.put, cHas, run, row, get_ws hi', g0, g1, e0, e1]

/-- The weight of `σ` on the variables in `V`, as three integers. -/
def weightF (wl : List (List Frac)) (V : Nat) (σ : Assignment) (k : Nat) : Frac :=
  (List.range k).foldl (fun x i => fmul x (rowF wl V σ i)) fone

theorem weightOf_run {n : Nat} {wl : List (List Frac)} {r : List Bool} (hw : OkW n wl) (hr : r.length = n + 1) (V : Nat) :
    weights.weightOf.call [wsValue wl, .int V, rowValue r] = some (weightF wl V (ofRow r) n).value := by
  refine (fold_loop (List.range n) (fun x i => fmul x (rowF wl V (ofRow r) i)) Frac.value (b := fone)
    (E := fun a w => [wsValue wl, .int V, rowValue r, a, w]) (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run rfl h) rfl
  · exact places
  · ev [len_ws, hw.1]
  · intro k h b
    have hk : k < n := by simpa using h
    have cRowWeight : weights.weightOf.calls[weights.rowWeight.pos]? = some weights.rowWeight.call := rfl
    have cNumMul : weights.weightOf.calls[weights.numMul.pos]? = some weights.numMul.call := rfl
    simp [Expr.eval, cRowWeight, cNumMul, op_push, rowWeight_run hw hr V hk, numMul_run]

theorem weightF_num {n : Nat} {wl : List (List Frac)} (hw : OkW n wl) (V : Nat) (σ : Assignment) :
    ∀ k, 0 < (weightF wl V σ k).den ∧ (weightF wl V σ k).num = wt (wfun wl) V k σ
  | 0 => ⟨by show (0 : Int) < 1; omega, fone_num⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := weightF_num hw V σ k
    have e : weightF wl V σ (k + 1) = fmul (weightF wl V σ k) (rowF wl V σ k) := by
      simp [weightF, List.range_succ, List.foldl_append]
    have hd : 0 < (rowF wl V σ k).den := by
      unfold rowF; split
      · exact fw_den hw _ _
      · decide
    rw [e]
    refine ⟨fmul_den h1 hd, ?_⟩
    rw [fmul_num (by omega) (by omega), h2]
    show _ = (if V.testBit (k + 1) then wt (wfun wl) V k σ * wfun wl (k + 1) (σ (k + 1)) else wt (wfun wl) V k σ)
    unfold rowF
    cases V.testBit (k + 1)
    · simp only [Bool.false_eq_true, ite_false, fone_num]; exact mul_one _
    · simp only [ite_true]; rfl

/-! Sums over rows -/

/-- The sum of `f` over a list, as three integers. -/
def fsum {α} (xs : List α) (f : α → Frac) : Frac := xs.foldl (fun x a => fadd x (f a)) fzero

theorem chooseZ_run (c : Bool) (a : Frac) :
    weights.choose.call [.bool c, a.value, .list #[.int 0, .int 0, .int 1]] = some (if c then a else fzero).value := by
  cases c <;> rfl

def wproblemValue (n : Int) (cs : List (List Int)) (vs : List Int) (wl : List (List Frac)) : Value :=
  .list #[cnfValue n cs, ints vs, wsValue wl]

/-- The weighted count as the library computes it. -/
def countF (n : Nat) (cs : List (List Int)) (S : Nat) (wl : List (List Frac)) : Frac :=
  fsum (table n) fun r => if extB cs n S [] r then weightF wl S (ofRow r) n else fzero

theorem weightedCount_run {n : Nat} {cs : List (List Int)} {vs : List Int} {wl : List (List Frac)} (hc : InScope n cs) (hv : Components.Vars n vs)
    (hw : OkW n wl) : weights.weightedCount.call [wproblemValue n cs vs wl] = some (countF n cs (setN vs) wl).value := by
  have ext (b) : components.extendsToModel.call [cnfValue n cs, .int (setN vs), .list #[], rowsValue (table n), rowValue b] =
      some (.bool (extB cs n (setN vs) [] b)) :=
    extendsToModel_run (outer := []) hc (fun _ h => by cases h)
  refine (fold_loop (table n) (fun x r => fadd x (if extB cs n (setN vs) [] r then weightF wl (setN vs) (ofRow r) n else fzero)) Frac.value
    (b := fzero) (E := fun a w => [wproblemValue n cs vs wl, .int (setN vs), rowsValue (table n), a, w]) (w := .int 0) ?_ ?_ ?_).elim
    fun w h => call_run (seq_run (e := [wproblemValue n cs vs wl, .int (setN vs), .int 0, .int 0, .int 0]) ?_
      (seq_run (e := [wproblemValue n cs vs wl, .int (setN vs), rowsValue (table n), .int 0, .int 0]) ?_ (seq_run rfl h))) rfl
  · exact places
  · ev []
  · intro k h b
    have hm := List.getElem_mem h
    simp [Expr.eval, op_get, get0, get1, get2, op_push, wproblemValue, get_rows h,
      show weights.weightedCount.calls[components.extendsToModel.pos]? = some components.extendsToModel.call from rfl, ext,
      show weights.weightedCount.calls[weights.weightOf.pos]? = some weights.weightOf.call from rfl, weightOf_run hw (table_length hm),
      show weights.weightedCount.calls[weights.choose.pos]? = some weights.choose.call from rfl, chooseZ_run,
      show weights.weightedCount.calls[weights.numAdd.pos]? = some weights.numAdd.call from rfl, numAdd_run]
  · rw [exec_put]
    ev [weights.weightedCount, List.replicate, wproblemValue, show weights.weightedCount.calls[components.setOf.pos]? = some components.setOf.call from rfl,
      setOf_run hv]
  · rw [exec_put]
    ev [weights.weightedCount, List.replicate, wproblemValue, show weights.weightedCount.calls[cnf.assignments.pos]? = some cnf.assignments.call from rfl,
      assignments_run]

theorem weightedCount_some {n : Nat} {cs : List (List Int)} {vs : List Int} {wl : List (List Frac)} {v} (hc : InScope n cs)
    (hw : OkW n wl) (h : weights.weightedCount.call [wproblemValue n cs vs wl] = some v) :
    Components.Vars n vs ∧ v = (countF n cs (setN vs) wl).value := by
  have hv : Components.Vars n vs := by
    obtain ⟨env, h1, -⟩ := call_some h
    obtain ⟨e1, h1, -⟩ := seq_some h1
    obtain ⟨x, hx, -⟩ := set_some h1
    exact (setOf_some ((eval_call (run := components.setOf.call) rfl (vs := [.int n, ints vs]) rfl).symm.trans hx)).1
  exact ⟨hv, Option.some.inj (h.symm.trans (weightedCount_run hc hv hw))⟩

/-- Is the set `m` of rows between the bounds? -/
def waysOkB (cs : List (List Int)) (n P V : Nat) (outer : List Int) (K m : Nat) : Bool :=
  (List.range (table n).length).all fun j =>
    (!m.testBit j || wayB cs n V P K ((table n).getD j [])) && (m.testBit j || !extB cs n P outer ((table n).getD j []))

theorem getD_table {n k : Nat} (h : k < (table n).length) : (table n).getD k [] = (table n)[k] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
theorem getD_table' {n k : Nat} (h : k < (table n).length) : (table n)[k]?.getD [] = (table n)[k] := by
  simp [List.getElem?_eq_getElem h]

theorem waysOk_run {n : Nat} {cs : List (List Int)} {outer : List Int} (hc : InScope n cs) (ho : Scope n outer) (P V K m : Nat) :
    weights.waysOk.call [cnfValue n cs, .int P, .int V, ints outer, .int K, rowsValue (table n), .int m] =
      some (.bool (waysOkB cs n P V outer K m)) := by
  refine (all_loop (List.range (table n).length)
    (fun j => (!m.testBit j || wayB cs n V P K ((table n).getD j [])) && (m.testBit j || !extB cs n P outer ((table n).getD j [])))
    (b := true) (E := fun a w => [cnfValue n cs, .int P, .int V, ints outer, .int K, rowsValue (table n), .int m, a, w])
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run rfl h) rfl
  · exact places
  · ev []
  · intro k h b
    have h : k < (table n).length := by simpa using h
    ev [get_rows h, getD_table' h, show weights.waysOk.calls[components.has.pos]? = some components.has.call from rfl, has_run,
      show weights.waysOk.calls[components.settledWay.pos]? = some components.settledWay.call from rfl, settledWay_run hc,
      show weights.waysOk.calls[components.extendsToModel.pos]? = some components.extendsToModel.call from rfl, extendsToModel_run hc ho]

/-- The sum of the weights of the rows in `m`. -/
def waysSumF (wl : List (List Frac)) (n P m : Nat) : Frac :=
  fsum (List.range (table n).length) fun j => if m.testBit j then weightF wl P (ofRow ((table n).getD j [])) n else fzero

theorem waysSum_run {n : Nat} {wl : List (List Frac)} (hw : OkW n wl) (P m : Nat) :
    weights.waysSum.call [wsValue wl, .int P, rowsValue (table n), .int m] = some (waysSumF wl n P m).value := by
  refine (fold_loop (List.range (table n).length)
    (fun x j => fadd x (if m.testBit j then weightF wl P (ofRow ((table n).getD j [])) n else fzero)) Frac.value
    (b := fzero) (E := fun a w => [wsValue wl, .int P, rowsValue (table n), .int m, a, w]) (w := .int 0) ?_ ?_ ?_).elim
    fun w h => call_run (seq_run rfl h) rfl
  · exact places
  · ev []
  · intro k h b
    have h : k < (table n).length := by simpa using h
    have hm := List.getElem_mem h
    simp [Expr.eval, op_get, op_push, get_rows h, getD_table' h,
      show weights.waysSum.calls[components.has.pos]? = some components.has.call from rfl, has_run,
      show weights.waysSum.calls[weights.weightOf.pos]? = some weights.weightOf.call from rfl, weightOf_run hw (table_length hm),
      show weights.waysSum.calls[weights.choose.pos]? = some weights.choose.call from rfl, chooseZ_run,
      show weights.waysSum.calls[weights.numAdd.pos]? = some weights.numAdd.call from rfl, numAdd_run]

/-- Is `x` the sum of a set of rows between the bounds? -/
def betweenB (cs : List (List Int)) (n S : Nat) (wl : List (List Frac)) (V : Nat) (outer : List Int) (K : Nat) (x : Frac) : Bool :=
  (List.range (2 ^ (table n).length)).any fun m => waysOkB cs n (V &&& S) V outer K m && feq (waysSumF wl n (V &&& S) m) x

theorem between_run {n : Nat} {cs : List (List Int)} {outer : List Int} {wl : List (List Frac)} (hc : InScope n cs) (ho : Scope n outer)
    (hw : OkW n wl) (S V K : Nat) (x : Frac) :
    weights.between.call [cnfValue n cs, .int S, wsValue wl, .int V, ints outer, .int K, x.value] =
      some (.bool (betweenB cs n S wl V outer K x)) := by
  refine (any_loop (List.range (2 ^ (table n).length))
    (fun m => waysOkB cs n (V &&& S) V outer K m && feq (waysSumF wl n (V &&& S) m) x)
    (E := fun a w => [cnfValue n cs, .int S, wsValue wl, .int V, ints outer, .int K, x.value, rowsValue (table n), a, w])
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run
      (seq_run (e := [cnfValue n cs, .int S, wsValue wl, .int V, ints outer, .int K, x.value, rowsValue (table n), .int 0, .int 0]) ?_
        (seq_run rfl h)) rfl
  · exact places
  · ev []
  · intro k h b
    have h : k < 2 ^ (table n).length := by simpa using h
    simp [Expr.eval, op_meet, op_push,
      show weights.between.calls[weights.waysOk.pos]? = some weights.waysOk.call from rfl, waysOk_run hc ho,
      show weights.between.calls[weights.waysSum.pos]? = some weights.waysSum.call from rfl, waysSum_run hw,
      show weights.between.calls[weights.numEqual.pos]? = some weights.numEqual.call from rfl, numEqual_run, op_and]
  · rw [exec_put]
    ev [weights.between, List.replicate, show weights.between.calls[cnf.assignments.pos]? = some cnf.assignments.call from rfl, assignments_run]

end Cert.Weights
