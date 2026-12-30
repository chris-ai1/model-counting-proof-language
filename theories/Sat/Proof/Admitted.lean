import Sat.Proof.Refine
/-
The proof of `sat.lib`: every function keeps the invariants. Those of `parts.lib` are the same functions, with the same proofs.
-/
namespace Cert.Sat
open Cert Cert.Count Cert.Parts

set_option linter.unusedSimpArgs false

variable {C : Calls}

/-! `sat` -/

/-- Place `n + l` is true only for literals of `m`, and for the first `k` of them it is. -/
def Marks (n : Nat) (m : List Int) (k : Nat) (a : Array Value) : Prop :=
  (∀ l : Int, Value.get a (n + l) = some (.bool true) → l ∈ m) ∧
    ∀ j (h : j < m.length), j < k → Value.get a (n + m[j]) = some (.bool true)

theorem Marks.put {n m k a b} (h : Marks n m k a) (hk : k < m.length) (hp : Put a (n + m[k]) (.bool true) b) : Marks n m (k + 1) b := by
  refine ⟨fun l hl => ?_, fun j hj hjk => ?_⟩
  · rw [hp.2] at hl
    by_cases e : l = m[k]
    · rw [e]; exact List.getElem_mem hk
    · rw [ite_eq_right (by omega)] at hl; exact h.1 l hl
  · rw [hp.2]
    by_cases e : m[j] = m[k]
    · rw [ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega)]
      exact h.2 j hj (by have : j ≠ k := (fun e' => e (by subst e'; rfl)); omega)

/-- Literals without a contradiction can all be true. -/
theorem consistent {m : List Int} (h0 : ∀ l ∈ m, l ≠ 0) (h : ∀ l ∈ m, -l ∉ m) : ∃ σ, ∀ l ∈ m, lit σ l = true := by
  refine ⟨fun v => decide ((v : Int) ∈ m), fun l hl => ?_⟩
  have := h0 l hl
  unfold lit
  show (if l < 0 then !decide ((l.natAbs : Int) ∈ m) else decide ((l.natAbs : Int) ∈ m)) = true
  by_cases e : l < 0
  · rw [ite_eq_left e, show (l.natAbs : Int) = -l by omega, decide_eq_false (h l hl)]; rfl
  · rw [ite_eq_right e, show (l.natAbs : Int) = l by omega, decide_eq_true hl]

theorem sat_some {n : Int} {cs : List (List Int)} {m : List Int} {v} (h : sat.sat.call [cnfValue n cs, ints m] = some v) : IsSolved v := by
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨e3, h3, h⟩ := seq_some h
  obtain ⟨e4, h4, h⟩ := seq_some h
  obtain ⟨e5, h5, h6⟩ := seq_some h
  cases h1
  obtain ⟨hq, rfl⟩ := require_some h2
  obtain ⟨h1, h2⟩ := and_true hq
  rw [eval_call (run := parts.proper.call) rfl (vs := [cnfValue n cs]) rfl, proper_run] at h1
  obtain ⟨n, rfl, hc⟩ := properB_iff.mp (Value.bool.inj (Option.some.inj h1))
  rw [eval_call (run := parts.inScope.call) rfl (vs := [.int n, ints m]) rfl, inScope_run] at h2
  have hm := scopeB_iff.mp (Value.bool.inj (Option.some.inj h2))
  obtain ⟨y, hy, rfl⟩ := set_some h3
  have hy : y = .list (Array.replicate (2 * n + 1) (.bool false)) := by
    rw [eval_op2 (x := .int (2 * n + 1 : Nat)) (y := .bool false) (by ev [sat.sat]) rfl, op_fill] at hy
    exact (Option.some.inj hy).symm
  subst hy
  let T : Value → Value → Value → Value → Value → Env := fun a i c s k => [cnfValue n cs, ints m, .int n, a, i, c, s, k]
  obtain ⟨a, w, rfl, ha⟩ := loop_inv (n := m.length) (fun k e => ∃ a w, e = T (.list a) w (.int 0) (.int 0) (.int 0) ∧ Marks n m k a)
    h4 (by ev []) ⟨_, _, rfl, fun l h => by (have := (get_fill h).1; cases this), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩ (by
      rintro k e e' hk ⟨a, w, rfl, ha⟩ h
      obtain ⟨v, j, b, hv, hj, hp, rfl⟩ := put_some h rfl
      cases hv
      ev_at hj [T, get_ints hk]
      subst hj
      exact ⟨b, _, rfl, ha.put hk hp⟩)
  obtain ⟨w, rfl, hno⟩ := loop_inv (n := m.length)
    (fun k e => ∃ w, e = T (.list a) w (.int 0) (.int 0) (.int 0) ∧ ∀ j (h : j < m.length), j < k → -m[j] ∉ m)
    h5 (by ev [T]) ⟨_, rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩ (by
      rintro k e e' hk ⟨w, rfl, hno⟩ h
      obtain ⟨hq, rfl⟩ := require_some h
      refine ⟨_, rfl, fun j hj hjk hmem => ?_⟩
      by_cases e : j = k
      · subst e
        have hq := not_true hq
        obtain ⟨i, hi, e⟩ := List.getElem_of_mem hmem
        have hg := ha.2 i hi hi
        rw [e] at hg
        ev_at hq [T, get_ints hj, hg]
      · exact hno j hj (by omega) hmem)
  obtain ⟨w, w1, w2, w3, rfl, hall⟩ := loop_inv (n := cs.length)
    (fun k e => ∃ w w1 w2 w3, e = T (.list a) w w1 w2 w3 ∧ ∀ j (h : j < cs.length), j < k → ∃ l ∈ cs[j], l ∈ m)
    h6 (by ev [T]) ⟨_, _, _, _, rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩ (by
      rintro k e e' hk ⟨w, w1, w2, w3, rfl, hall⟩ h
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨e2, h2, h⟩ := seq_some h
      obtain ⟨e3, h3, h4⟩ := seq_some h
      obtain ⟨x, hx, rfl⟩ := set_some h1
      ev_at hx [T, get_cls hk]
      subst hx
      cases h2
      obtain ⟨v, w, rfl, hv⟩ := any_some (n := cs[k].length) (s := 6) (i := 7)
        (E := fun s i => T (.list a) (.int k) (ints cs[k]) s i) places h3 ((eval_op1 rfl).trans (len_ints _))
      obtain ⟨hq, rfl⟩ := require_some h4
      refine ⟨_, _, _, _, rfl, fun j hj hjk => ?_⟩
      by_cases e : j = k
      · subst e
        rcases hv (Option.some.inj hq) with h | ⟨i, u, hi, h⟩
        · cases h
        · ev_at h [T, get_ints hi]
          exact ⟨_, List.getElem_mem hi, ha.1 _ h⟩
      · exact hall j hj (by omega))
  refine ⟨n, cs, true, m, hc, ⟨⟨hm, consistent (fun l hl => (hm l hl).1) fun l hl => ?_⟩, fun σ hσ => ?_⟩, (Option.some.inj hr).symm⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl; exact hno j hj hj
  · refine cnf_iff.mpr fun c hc => ?_
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨l, h1, h2⟩ := hall j hj hj
    exact clause_iff.mpr ⟨l, h1, hσ l h2⟩

/-! The functions. `hS`, `hK`: the numbers of the invariants in `C`. -/

variable (hS : C[36]? = some sat.Solved.invariant.call) (hK : C[38]? = some sat.Kept.invariant.call)

include hS in
theorem sat_ok : Keeps C sat.sat sat.sat.call := by
  intro args v ha h
  refine (solved_iff hS).mpr ?_
  match args, ha with
  | [x, y], ha =>
    obtain ⟨n, cs, rfl⟩ := cnf_ok.mp ha.1
    obtain ⟨m, rfl⟩ := (ints_ok _).mp ha.2.1
    exact sat_some h

include hK in
theorem start_ok : Keeps C sat.start sat.start.call := by
  intro args v ha h
  refine (kept_iff hK).mpr ?_
  match args, ha with
  | [x], ha =>
    obtain ⟨n, cs, rfl⟩ := cnf_ok.mp ha.1
    obtain ⟨env, h, hr⟩ := call_some h
    obtain ⟨hq, rfl⟩ := require_some h
    rw [eval_call (run := parts.proper.call) rfl (vs := [cnfValue n cs]) rfl, proper_run] at hq
    obtain ⟨n, rfl, hc⟩ := properB_iff.mp (Value.bool.inj (Option.some.inj hq))
    exact ⟨n, cs, n, cs, hc, hc, id, (Option.some.inj hr).symm⟩

include hK in
theorem refine_ok : Keeps C sat.refine sat.refine.call := by
  intro args v ha h
  refine (kept_iff hK).mpr ?_
  match args, ha with
  | [x, y, z], ha =>
    obtain ⟨n, cs, m, ds, hc, hd, hk, rfl⟩ := (kept_iff hK).mp ha.1
    obtain ⟨size, rfl⟩ := ha.2.1
    obtain ⟨steps, rfl⟩ := (list_ok lemma_ok _).mp ha.2.2.1
    obtain ⟨p, es, rfl, he, hk'⟩ := refine_some hd h
    exact ⟨n, cs, p, es, hc, he, fun h => hk' (hk h), rfl⟩

include hS hK in
theorem unsat_ok : Keeps C sat.unsat sat.unsat.call := by
  intro args v ha h
  refine (solved_iff hS).mpr ?_
  match args, ha with
  | [x, i], ha =>
    obtain ⟨n, cs, m, ds, hc, hd, hk, rfl⟩ := (kept_iff hK).mp ha.1
    obtain ⟨env, h, hr⟩ := call_some h
    obtain ⟨hq, rfl⟩ := require_some h
    obtain ⟨z, h1, h2⟩ := eq_true hq
    cases h2
    obtain ⟨y, hy, hl⟩ := op1_some h1
    obtain ⟨d, hm, rfl⟩ := get_cls_some (i := i) hy
    rw [len_ints] at hl
    have hl : d.length = 0 := Int.ofNat.inj (Value.int.inj (Option.some.inj hl))
    cases List.eq_nil_of_length_eq_zero hl
    refine ⟨n, cs, false, [], hc, ⟨rfl, fun h => ?_⟩, (Option.some.inj hr).symm⟩
    obtain ⟨σ, hσ⟩ := hk h
    cases cnf_iff.mp hσ [] hm

theorem admitted : sat.lib.Admitted := by
  intro i f run hf hr hc
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 21 | 22 | 26 | 27 | 28 | 32 | 34 | 35 | 36 | 38 | 40 | 41 =>
    cases hf; cases hc
  | 19 => cases hf; cases hr; exact facts_ok rfl
  | 20 => cases hf; cases hr; exact learn_ok rfl
  | 23 => cases hf; cases hr; exact index_ok rfl rfl
  | 24 => cases hf; cases hr; exact nothing_ok rfl rfl
  | 25 => cases hf; cases hr; exact both_ok rfl
  | 29 => cases hf; cases hr; exact imply_ok rfl rfl rfl
  | 30 => cases hf; cases hr; exact split_ok rfl rfl rfl
  | 31 => cases hf; cases hr; exact refuted_ok rfl rfl
  | 33 => cases hf; cases hr; exact whole_ok rfl rfl
  | 37 => cases hf; cases hr; exact sat_ok rfl
  | 39 => cases hf; cases hr; exact start_ok rfl
  | 42 => cases hf; cases hr; exact refine_ok rfl
  | 43 => cases hf; cases hr; exact unsat_ok rfl rfl
  | _ + 44 => cases hf

end Cert.Sat
