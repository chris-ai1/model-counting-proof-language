import Components.Proof.Ok
import Cnf.Proof.Unit
/-
What `propagate` and `learn` find by unit propagation, and `occurrences`.
-/
namespace Cert.Components
open Cert Cert.Count Cert.Cnf

set_option linter.unusedSimpArgs false

variable {C : Calls}

def impliedValue (n : Int) (cs ds : List (List Int)) : Value := .list #[cnfValue n cs, cls ds]

/-! `propagate` -/

def Good (ds : List (List Int)) (outer start : List Int) (σ : Assignment) : Prop :=
  cnf σ ds = true ∧ clause σ outer = false ∧ ∀ l ∈ start, lit σ l = true

theorem propagate_some {n : Nat} {cs ds : List (List Int)} {outer start hints : List Int} {v} (hd : InScope n ds)
    (h : components.propagate.call [impliedValue n cs ds, ints outer, ints start, ints hints] = some v) :
    ∃ a, v = .list a ∧ Known n (.bool true) (Fails (Good ds outer start)) a := by
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨e3, h3, h⟩ := seq_some h
  obtain ⟨e4, h4, h5⟩ := seq_some h
  cases h1
  obtain ⟨x, hx, rfl⟩ := set_some h2
  have hx : x = .list (Array.replicate (2 * n + 1) (.bool false)) := by
    rw [eval_op2 (x := .int (2 * n + 1 : Nat)) (y := .bool false) (by ev [components.propagate]) rfl, op_fill] at hx
    exact (Option.some.inj hx).symm
  subst hx
  let I := Known n (.bool true) (Fails (Good ds outer start))
  obtain ⟨a, w, rfl, ha⟩ := put_loop (E := fun a w => [impliedValue n cs ds, ints outer, ints start, ints hints, .int n, a, w, .int 0, .int 0, .int 0])
    (s := 5) (i := 6) places I (n := outer.length) h3 (by ev [])
    (fun l _ h => by cases (get_fill h).1)
    (fun k a b v j hk ha _ hj hp => by
      ev_at hj [get_ints hk]
      subst hj
      exact ha.put hp fun _ σ hσ => not_clause hσ.2.1 (List.getElem_mem hk))
  obtain ⟨a, w, rfl, ha⟩ := put_loop (E := fun a w => [impliedValue n cs ds, ints outer, ints start, ints hints, .int n, a, w, .int 0, .int 0, .int 0])
    (s := 5) (i := 6) places I (n := start.length) h4 (by ev []) ha
    (fun k a b v j hk ha _ hj hp => by
      ev_at hj [get_ints hk]
      subst hj
      refine ha.put hp fun h0 σ hσ => ?_
      rw [lit_neg (by omega), hσ.2.2 _ (List.getElem_mem hk)]; rfl)
  obtain ⟨a, w1, w2, w3, w4, rfl, ha⟩ := loop_inv (n := hints.length)
    (fun _ e => ∃ a w1 w2 w3 w4, e = [impliedValue n cs ds, ints outer, ints start, ints hints, .int n, .list a, w1, w2, w3, w4] ∧ I a)
    h5 (by ev []) ⟨a, w, _, _, _, rfl, ha⟩ (by
      rintro k e e' hk ⟨a, w1, w2, w3, w4, rfl, ha⟩ h
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨e2, h2, h⟩ := seq_some h
      obtain ⟨e3, h3, h4⟩ := seq_some h
      obtain ⟨x, hx, rfl⟩ := set_some h1
      cases h2
      rw [eval_op2 (x := cls ds) (y := .int hints[k]) rfl (by ev [get_ints hk])] at hx
      obtain ⟨d, hm, rfl⟩ := get_cls_some hx
      obtain ⟨l, w, rfl, hl⟩ := unit_loop (P := Fails (Good ds outer start)) (d := d) (u := 9) (i := 6)
        (E := fun u w => [impliedValue n cs ds, ints outer, ints start, ints hints, .int n, .list a, w, .int k, ints d, u])
        places h3 (by ev []) (fun a k h => by ev [get_ints h])
        (fun u k h ht => by
          ev_at ht [get_ints h]
          exact ha _ (hd d hm _ (List.getElem_mem h)).1 ht)
        (fun l hl => (hd d hm l hl).1)
      obtain ⟨v, j, b, -, hj, hp, rfl⟩ := put_some h4 rfl
      ev_at hj []
      subst hj
      exact ⟨b, _, _, _, _, rfl, ha.put hp (unit_next (fun σ hσ => List.all_eq_true.mp hσ.1 d hm) hl).1⟩)
  cases hr
  exact ⟨a, rfl, ha⟩

/-! `branchHolds` -/

theorem branchHolds_some {a : Array Value} {n m : Int} {cs lits chosen free hints S O V outer K k}
    (h : components.branchHolds.call [.list a, .int n, branchValue lits chosen free hints, componentValue m cs S O V outer K k] = some (.bool true)) :
    (∀ l ∈ lits, Value.get a (n - l) = some (.bool true)) ∧ ∀ l ∈ outer, Value.get a (n + l) = some (.bool true) := by
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h3⟩ := seq_some h
  cases h1
  obtain ⟨v, w, rfl, hl⟩ := all_some (n := lits.length) (s := 4) (i := 5)
    (E := fun v w => [.list a, .int n, branchValue lits chosen free hints, componentValue m cs S O V outer K k, v, w]) places h2 (by ev [branchValue])
  obtain ⟨v', w', rfl, ho⟩ := all_some (n := outer.length) (s := 4) (i := 5)
    (E := fun v w => [.list a, .int n, branchValue lits chosen free hints, componentValue m cs S O V outer K k, v, w]) places h3 (by ev [componentValue])
  cases hr
  obtain ⟨rfl, ho'⟩ := ho rfl
  obtain ⟨-, hl'⟩ := hl rfl
  constructor
  · intro l hm
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
    have := hl' k hk
    ev_at this [branchValue, get_ints hk]
    exact this
  · intro l hm
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
    have := ho' k hk
    ev_at this [componentValue, get_ints hk]
    exact this

/-! `occurrences` -/

/-- At place `n + l` is a set of clauses with the literal `l`. -/
def Occ (n : Nat) (cs : List (List Int)) (a : Array Value) : Prop :=
  ∀ l v, Value.get a (n + l) = some v → l.natAbs ≤ n ∧
    ∃ s : Nat, v = .int s ∧ ∀ i c, cs[i]? = some c → s.testBit i = true → l ∈ c

theorem occurrences_some {n : Nat} {cs : List (List Int)} {v} (hc : InScope n cs)
    (h : components.occurrences.call [cnfValue n cs] = some v) : ∃ a, v = .list a ∧ Occ n cs a := by
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h2⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  have hx : x = .list (Array.replicate (2 * n + 1) (.int 0)) := by
    rw [eval_op2 (x := .int (2 * n + 1 : Nat)) (y := .int 0) (by ev [components.occurrences]) rfl, op_fill] at hx
    exact (Option.some.inj hx).symm
  subst hx
  obtain ⟨a, w1, w2, w3, rfl, ha⟩ := loop_inv (n := cs.length)
    (fun _ e => ∃ a w1 w2 w3, e = [cnfValue n cs, .list a, w1, w2, w3] ∧ Occ n cs a)
    h2 (by ev []) ⟨_, _, _, _, rfl, fun l v h => by
      obtain ⟨rfl, h1, h2⟩ := get_fill h
      exact ⟨by omega, 0, rfl, fun i c _ h => by simp at h⟩⟩ (by
      rintro i e e' hi ⟨a, w1, w2, w3, rfl, ha⟩ h
      obtain ⟨e1, h1, h2⟩ := seq_some h
      obtain ⟨x, hx, rfl⟩ := set_some h1
      ev_at hx [get_cls hi]
      subst hx
      obtain ⟨a, w, rfl, ha⟩ := put_loop (E := fun a w => [cnfValue n cs, a, .int i, ints cs[i], w]) (s := 1) (i := 4) places
        (Occ n cs) (n := cs[i].length) h2 (by ev []) ha
        (fun k a b v j hk ha hv hj hp => by
          have hsc := hc _ (List.getElem_mem hi) _ (List.getElem_mem hk)
          ev_at hj [get_ints hk]
          subst hj
          obtain ⟨x, y, hx, hy, hv⟩ := op2_some hv
          ev_at hx [get_ints hk]
          obtain ⟨-, s, rfl, hs⟩ := ha _ _ hx
          have hy : y = .int (2 ^ i : Nat) := (Option.some.inj ((eval_op1 rfl).trans (op_bit i) |>.symm.trans hy)).symm
          subst hy
          rw [op_join] at hv
          cases hv
          intro l v hl
          rw [hp.2] at hl
          by_cases e : l = cs[i][k]
          · subst e
            rw [ite_eq_left rfl] at hl
            cases hl
            refine ⟨hsc.2, _, rfl, fun i' c hi' ht => ?_⟩
            rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at ht
            rcases ht with ht | rfl
            · exact hs i' c hi' ht
            · rw [List.getElem?_eq_getElem hi] at hi'
              cases hi'
              exact List.getElem_mem hk
          · rw [ite_eq_right (by omega)] at hl
            exact ha l v hl)
      exact ⟨a, _, _, _, rfl, ha⟩)
  cases hr
  exact ⟨a, rfl, ha⟩

end Cert.Components
