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
  have c44 : warjun.plain.calls[44]? = some weights.numEqual.call := rfl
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
    simp [Expr.eval, op_get, op_push, op_add, op_or, op_and, op_not, get_ws hk, g0, g1, e0, e1, c9, c44, r1, r2, one, numEqual_run]
  · rw [exec_put]; ev [warjun.plain, List.replicate]
  · simp [warjun.plain, Expr.eval, plainB]

end Cert.Warjun
