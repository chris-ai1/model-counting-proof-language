import Warjun.Proof.Math
import Arjun.Proof.Admitted
/-
What the definitions in `warjun.lib` compute.
-/
namespace Cert.Warjun
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Weights

set_option linter.unusedSimpArgs false

load_library warjun

/-! `plain` -/

/-- Has each variable that is in `B` but not in `A` the weights 1 and 1? -/
def plainB (wl : List (List Frac)) (A B : Nat) : Bool :=
  (List.range wl.length).all fun k => A.testBit (k + 1) || !B.testBit (k + 1) ||
    (feq (fw wl (k + 1) true) fone && feq (fw wl (k + 1) false) fone)

theorem plain_run {n : Nat} {wl : List (List Frac)} (hw : OkW n wl) (A B : Nat) :
    warjun.plain.call [wsValue wl, .int A, .int B] = some (.bool (plainB wl A B)) := by
  have c9 : warjun.plain.calls[9]? = some components.has.call := rfl
  have c49 : warjun.plain.calls[49]? = some weights.numEqual.call := rfl
  have one : Value.list #[.int 1, .int 0, .int 1] = fone.value := rfl
  refine (all_loop (List.range wl.length) (fun k => A.testBit (k + 1) || !B.testBit (k + 1) ||
      (feq (fw wl (k + 1) true) fone && feq (fw wl (k + 1) false) fone)) (b := true)
    (E := fun a w => [wsValue wl, .int A, .int B, a, w]) (w := .int 0) ?_ ?_ ?_).elim fun w h =>
      call_run (seq_run (e := [wsValue wl, .int A, .int B, .bool true, .int 0]) ?_ h) ?_
  · exact places
  · ev [len_ws]
  · intro k h b
    have hk : k < wl.length := by simpa using h
    obtain ⟨hi, i0, i1, e0, e1⟩ := fw_get hw (m := k) (by rw [← hw.1]; exact hk)
    have g0 : Op2.eval .get (pairValue wl[k]) (.int 0) = some wl[k][0].value := get_pair (l := wl[k]) (k := 0) i0
    have g1 : Op2.eval .get (pairValue wl[k]) (.int 1) = some wl[k][1].value := get_pair (l := wl[k]) (k := 1) i1
    have r1 := has_run A (k + 1)
    have r2 := has_run B (k + 1)
    push_cast at r1 r2
    simp [Expr.eval, op_get, op_push, op_add, op_or, op_and, op_not, get_ws hk, g0, g1, e0, e1, c9, c49, r1, r2, one, numEqual_run]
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
    ev [get_cls h, show warjun.unused.calls[99]? = some warjun.without.call from rfl, without_run]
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

/-- Has each literal a shown variable, and the weight 0? -/
def zerosB (wl : List (List Frac)) (S : Nat) (ls : List Int) : Bool :=
  ls.all fun l => S.testBit l.natAbs && feq (swF wl S l) fzero

theorem zeros_run {n : Nat} {wl : List (List Frac)} (hw : OkW n wl) (S : Nat) {ls : List Int} (hs : Scope n ls) :
    warjun.zeros.call [wsValue wl, .int S, ints ls] = some (.bool (zerosB wl S ls)) := by
  have c9 : warjun.zeros.calls[9]? = some components.has.call := rfl
  have c49 : warjun.zeros.calls[49]? = some weights.numEqual.call := rfl
  have c65 : warjun.zeros.calls[65]? = some weights.shownWeight.call := rfl
  have c77 : warjun.zeros.calls[77]? = some arjun.variable.call := rfl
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
