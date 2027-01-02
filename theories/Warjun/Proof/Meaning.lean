import Warjun.Proof.Math
import Arjun.Proof.Admitted
/-
What the definitions in `warjun.lib` compute.
-/
namespace Cert.Warjun
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Weights

set_option linter.unusedSimpArgs false

load_library warjun

/-! `among` and `plain` -/

theorem among_run (vs : List Int) (v : Int) : warjun.among.call [ints vs, .int v] = some (.bool (decide (v ∈ vs))) := by
  refine (any_loop vs (fun w => decide (w = v)) (E := fun a w => [ints vs, .int v, a, w]) (w := .int 0) places ?_ ?_).elim
    fun w h => call_run (seq_run rfl h) ?_
  · ev []
  · intro k h b
    simp [Expr.eval, op_get, op_eq, get_ints h]
  · have : vs.any (fun w => decide (w = v)) = decide (v ∈ vs) := Bool.eq_iff_iff.mpr (by simp [List.any_eq_true])
    simp [warjun.among, Expr.eval, this]

/-- Has each variable of `vs` that is in `B` but not in `A` the weights 1 and 1? -/
def plainB (wl : List (List Frac)) (A B : Nat) (vs : List Int) : Bool :=
  vs.all fun v => A.testBit v.natAbs || !B.testBit v.natAbs ||
    (feq (fw wl v.natAbs true) fone && feq (fw wl v.natAbs false) fone)

theorem plain_run {n : Nat} {wl : List (List Frac)} (hw : OkW n wl) (A B : Nat) {vs : List Int} (hs : Components.Vars n vs) :
    warjun.plain.call [wsValue wl, .int A, .int B, ints vs] = some (.bool (plainB wl A B vs)) := by
  have c9 : warjun.plain.calls[warjun.has.pos]? = some components.has.call := rfl
  have c49 : warjun.plain.calls[warjun.numEqual.pos]? = some weights.numEqual.call := rfl
  have one : Value.list #[.int 1, .int 0, .int 1] = fone.value := rfl
  refine (all_loop vs (fun v => A.testBit v.natAbs || !B.testBit v.natAbs ||
      (feq (fw wl v.natAbs true) fone && feq (fw wl v.natAbs false) fone)) (b := true)
    (E := fun a w => [wsValue wl, .int A, .int B, ints vs, a, w]) (w := .int 0) ?_ ?_ ?_).elim fun w h =>
      call_run (seq_run (e := [wsValue wl, .int A, .int B, ints vs, .bool true, .int 0]) ?_ h) ?_
  · exact places
  · ev []
  · intro k h b
    have hk := hs _ (List.getElem_mem h)
    obtain ⟨m, hm⟩ : ∃ m : Nat, vs[k] = (m : Int) + 1 := ⟨(vs[k] - 1).toNat, by omega⟩
    obtain ⟨hi, i0, i1, e0, e1⟩ := fw_get hw (m := m) (by omega)
    have g0 : Op2.eval .get (pairValue wl[m]) (.int 0) = some wl[m][0].value := get_pair (l := wl[m]) (k := 0) i0
    have g1 : Op2.eval .get (pairValue wl[m]) (.int 1) = some wl[m][1].value := get_pair (l := wl[m]) (k := 1) i1
    have a2 : (m : Int) + 1 + -1 = m := by omega
    have abs : ((m : Int) + 1).natAbs = m + 1 := by omega
    have r1 := has_run A (m + 1)
    have r2 := has_run B (m + 1)
    push_cast at r1 r2
    simp [Expr.eval, op_get, op_push, op_add, op_mul, op_or, op_and, op_not, get_ints h, hm, a2, abs, get_ws hi, g0, g1, e0, e1, c9,
      c49, r1, r2, one, numEqual_run]
  · rw [exec_put]; ev [warjun.plain, List.replicate]
  · simp [warjun.plain, Expr.eval, plainB]

/-! `unused` -/

def withoutB (c : List Int) (v : Int) : Bool := c.all fun l => !(decide (l = v) || decide (l = -v))
def unusedB (cs : List (List Int)) (v : Int) : Bool := cs.all fun c => withoutB c v

theorem without_run (c : List Int) (v : Int) : warjun.without.call [ints c, .int v] = some (.bool (withoutB c v)) := by
  refine (all_loop c (fun l => !(decide (l = v) || decide (l = -v))) (E := fun a w => [ints c, .int v, a, w]) (b := true) (w := .int 0)
    ?_ ?_ ?_).elim fun w h => call_run (seq_run rfl h) ?_
  · exact places
  · ev []
  · intro k h b
    have e : (0 : Int) + -1 * v = -v := by omega
    simp [Expr.eval, op_get, op_push, op_add, op_mul, op_eq, op_or, op_not, get_ints h, e]
  · simp [warjun.without, Expr.eval, withoutB]

theorem unused_run (cs : List (List Int)) (v : Int) : warjun.unused.call [cls cs, .int v] = some (.bool (unusedB cs v)) := by
  refine (all_loop cs (fun c => withoutB c v) (E := fun a w => [cls cs, .int v, a, w]) (b := true) (w := .int 0)
    ?_ ?_ ?_).elim fun w h => call_run (seq_run rfl h) ?_
  · exact places
  · ev []
  · intro k h b
    ev [get_cls h, show warjun.unused.calls[warjun.without.pos]? = some warjun.without.call from rfl, without_run]
  · simp [warjun.unused, Expr.eval, unusedB]

theorem unused_iff {cs : List (List Int)} {x : Nat} (h : unusedB cs x = true) : ∀ c ∈ cs, ∀ l ∈ c, l.natAbs ≠ x := by
  intro c hc l hl
  have := List.all_eq_true.mp (List.all_eq_true.mp h c hc) l hl
  simp at this
  omega

/-! `against` and `zeros` -/

theorem against_run (ls : List Int) : warjun.against.call [ints ls] = some (cls (against ls)) := by
  refine (push_loop ls (fun l => ints [-l]) (E := fun a w => [ints ls, a, w]) (w := .int 0) ?_ ?_ ?_).elim
    fun w h => call_run (seq_run rfl h) ?_
  · exact places
  · ev []
  · intro k h a
    have e : (0 : Int) + -1 * ls[k] = -ls[k] := by omega
    ev [get_ints h, e]; rfl
  · have : (against ls).map ints = ls.map fun l => ints [-l] := by simp [against]
    simp only [cls, this]; rfl

theorem cat_cls (a b : List (List Int)) : Op2.eval .cat (cls a) (cls b) = some (cls (a ++ b)) := by simp [cls, Op2.eval]

theorem wunits_run (n : Int) (cs : List (List Int)) (vs : List Int) (wl : List (List Frac)) (ls : List Int) :
    warjun.wunits.call [wproblemValue n cs vs wl, ints ls] = some (wproblemValue n (cs ++ against ls) vs wl) := by
  have c104 : warjun.wunits.calls[warjun.against.pos]? = some warjun.against.call := rfl
  unfold warjun.wunits.call Fn.run warjun.wunits
  ev [Stmt.exec, List.replicate, wproblemValue, cnfValue, c104, against_run, cat_cls]

theorem wproblem_inj {n m : Int} {cs ds : List (List Int)} {vs ws : List Int} {wl wl' : List (List Frac)}
    (h : wproblemValue n cs vs wl = wproblemValue m ds ws wl') : n = m ∧ cs = ds ∧ vs = ws ∧ wl = wl' := by
  simp only [wproblemValue, Value.list.injEq, Array.mk.injEq, List.cons.injEq, and_true] at h
  obtain ⟨h1, h2⟩ := cnf_inj h.1
  exact ⟨h1, h2, ints_inj h.2.1, ws_inj h.2.2.1⟩

/-- Has each literal a shown variable, and the weight 0? -/
def zerosB (wl : List (List Frac)) (S : Nat) (ls : List Int) : Bool :=
  ls.all fun l => S.testBit l.natAbs && feq (swF wl S l) fzero

theorem zeros_run {n : Nat} {wl : List (List Frac)} (hw : OkW n wl) (S : Nat) {ls : List Int} (hs : Scope n ls) :
    warjun.zeros.call [wsValue wl, .int S, ints ls] = some (.bool (zerosB wl S ls)) := by
  have c9 : warjun.zeros.calls[warjun.has.pos]? = some components.has.call := rfl
  have c49 : warjun.zeros.calls[warjun.numEqual.pos]? = some weights.numEqual.call := rfl
  have c65 : warjun.zeros.calls[warjun.shownWeight.pos]? = some weights.shownWeight.call := rfl
  have c77 : warjun.zeros.calls[warjun.variable.pos]? = some arjun.variable.call := rfl
  have zero : Value.list #[.int 0, .int 0, .int 1] = fzero.value := rfl
  refine (all_loop ls (fun l => S.testBit l.natAbs && feq (swF wl S l) fzero) (b := true)
    (E := fun a w => [wsValue wl, .int S, ints ls, a, w]) (w := .int 0) ?_ ?_ ?_).elim fun w h =>
      call_run (seq_run (e := [wsValue wl, .int S, ints ls, .bool true, .int 0]) ?_ h) ?_
  · exact places
  · ev []
  · intro k h b
    have hl := hs ls[k] (List.getElem_mem h)
    have run := has_run S ls[k].natAbs
    simp [Expr.eval, op_get, op_push, op_and, get_ints h, c9, c49, c65, c77, Arjun.variable_run, run, zero,
      shownWeight_run hw S hl.1 hl.2, numEqual_run]
  · rw [exec_put]; ev [warjun.zeros, List.replicate]
  · simp [warjun.zeros, Expr.eval, zerosB]

end Cert.Warjun
