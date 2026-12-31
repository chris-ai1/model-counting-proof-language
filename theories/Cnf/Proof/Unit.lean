import Cnf.Proof.Ok
/-
Unit propagation over hints. It is written out in each function that does it, as a call would copy the array; the proof is here.
-/
namespace Cert.Cnf
open Cert Cert.Count

set_option linter.unusedSimpArgs false

variable {C : Calls}

/-- All literals `l` with `x` at place `n + l` have the property. -/
def Known (n : Int) (x : Value) (P : Int → Prop) (a : Array Value) : Prop := ∀ l, l ≠ 0 → Value.get a (n + l) = some x → P l

theorem Known.put {n m x P a v b} (h : Known n x P a) (hb : Put a (n + m) v b) (hm : m ≠ 0 → P m) : Known n x P b := by
  intro l h0 hl
  rw [hb.2] at hl
  by_cases e : l = m
  · subst e; exact hm h0
  · rw [ite_eq_right (by omega)] at hl; exact h l h0 hl

theorem get_fill {n : Nat} {x v : Value} {j} (h : Value.get (Array.replicate n x) j = some v) : v = x ∧ 0 ≤ j ∧ j < n := by
  unfold Value.get at h
  split at h
  · cases h
  · rw [Array.getElem?_replicate] at h
    split at h
    · cases h; exact ⟨rfl, by omega, by omega⟩
    · cases h

/-- The loop that looks for the one literal of `d` that is not known to be false, which may be there more than once. `t` tests one. -/
theorem unit_loop {u i : Nat} {bound t item env'} {E : Value → Value → Env} (p : Places E u i) {d : List Int} {P : Int → Prop} {w}
    (h : (Stmt.loop i bound (.ite (.op1 .not t) (.seq (.require (.op2 .or (.op2 .eq (.var u) (.const (.int 0))) (.op2 .eq (.var u) item))) (.set u noPath item))
      .skip)).exec C (E (.int 0) w) = some env')
    (hb : bound.eval C (E (.int 0) w) = some (.int d.length))
    (hi : ∀ a k (h : k < d.length), item.eval C (E a (.int k)) = some (.int d[k]))
    (ht : ∀ a k (h : k < d.length), t.eval C (E a (.int k)) = some (.bool true) → P d[k])
    (h0 : ∀ l ∈ d, l ≠ 0) :
    ∃ (l : Int) (w' : Value), env' = E (.int l) w' ∧ ∀ m ∈ d, (m = l ∧ l ≠ 0) ∨ P m := by
  have := loop_inv (n := d.length) (fun k env => ∃ (l : Int) (w' : Value), env = E (.int l) w' ∧
      ∀ j (h : j < d.length), j < k → (d[j] = l ∧ l ≠ 0) ∨ P d[j]) h hb ⟨0, w, rfl, fun j _ hj => absurd hj (Nat.not_lt_zero j)⟩
    (by
      rintro k env env' hk ⟨l, w', rfl, ih⟩ h
      rw [p.setLoop] at h
      rcases ite_some h with ⟨h1, h⟩ | ⟨h1, h⟩
      · obtain ⟨e, h2, h⟩ := seq_some h
        obtain ⟨h3, rfl⟩ := require_some h2
        obtain ⟨v, hv, rfl⟩ := set_some h
        rw [hi _ k hk] at hv
        cases hv
        rw [p.setResult]
        have h3 : l = 0 ∨ l = d[k] := by
          refine (or_true h3).imp (fun h => ?_) fun h => ?_
          · obtain ⟨x, hx, hy⟩ := eq_true h
            cases hy
            rw [eval_var, p.result] at hx
            exact Value.int.inj (Option.some.inj hx)
          · obtain ⟨x, hx, hy⟩ := eq_true h
            rw [hi _ k hk] at hy
            cases hy
            rw [eval_var, p.result] at hx
            exact Value.int.inj (Option.some.inj hx)
        refine ⟨_, _, rfl, fun j hj hjk => ?_⟩
        by_cases e : j = k
        · subst e; exact .inl ⟨rfl, h0 _ (List.getElem_mem hj)⟩
        · rcases ih j hj (by omega) with h | h
          · exact .inl ⟨h.1.trans (h3.resolve_left h.2), h0 _ (List.getElem_mem hk)⟩
          · exact .inr h
      · cases h
        refine ⟨_, _, rfl, fun j hj hjk => ?_⟩
        by_cases e : j = k
        · subst e
          refine .inr (ht (.int l) j hj ?_)
          obtain ⟨x, hx, h⟩ := op1_some h1
          match x with
          | .bool true => exact hx
          | .bool false => cases h
          | .int _ => cases h
          | .list _ => cases h
        · exact ih j hj (by omega))
  obtain ⟨l, w', e, h⟩ := this
  refine ⟨l, w', e, fun m hm => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
  exact h j hj hj

/-- `G`: the assignments in question. -/
def Fails (G : Assignment → Prop) (l : Int) : Prop := ∀ σ, G σ → lit σ l = false

theorem unit_next {G : Assignment → Prop} {d : List Int} {l : Int} (hd : ∀ σ, G σ → clause σ d = true)
    (h : ∀ m ∈ d, (m = l ∧ l ≠ 0) ∨ Fails G m) : (-l ≠ 0 → Fails G (-l)) ∧ (l = 0 → ∀ σ, ¬ G σ) := by
  have key (σ) (hσ : G σ) : l ≠ 0 ∧ lit σ l = true := by
    obtain ⟨m, hm, e⟩ := List.any_eq_true.mp (hd σ hσ)
    rcases h m hm with ⟨rfl, h0⟩ | h
    · exact ⟨h0, e⟩
    · rw [h σ hσ] at e; cases e
  refine ⟨fun h0 σ hσ => ?_, fun h0 σ hσ => (key σ hσ).1 h0⟩
  rw [lit_neg (by omega), (key σ hσ).2]; rfl

/-- All places are for steps before `i`. -/
def Before (i : Int) (a : Array Value) : Prop := ∀ j v, Value.get a j = some v → ∃ z, v = .int z ∧ z < i

theorem Before.put {i j a b z} (h : Before i a) (hz : z < i) (hp : Put a j (.int z) b) : Before i b := by
  intro m v hv
  rw [hp.2] at hv
  split at hv
  · cases hv; exact ⟨z, rfl, hz⟩
  · exact h m v hv

/-- The arguments are about the same CNF. -/
theorem same_cnf {C : Calls} {a b : Expr} {env} {n m cs ds} (h : (Expr.op2 .eq a b).eval C env = some (.bool true))
    (ha : a.eval C env = some (cnfValue n cs)) (hb : b.eval C env = some (cnfValue m ds)) : m = n ∧ ds = cs := by
  obtain ⟨x, h1, h2⟩ := eq_true h
  rw [ha] at h1
  rw [hb, ← h1] at h2
  exact cnf_inj (Option.some.inj h2)

end Cert.Cnf
