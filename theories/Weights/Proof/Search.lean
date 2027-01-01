import Weights.Proof.Ok
import Components.Proof.Admitted
/-
What a branch of the search does to a component and its weighted count: `factor`, and `extendBy` of `components.lib`.
-/
namespace Cert.Weights
open Cert Cert.Count Cert.Cnf Cert.Components

set_option linter.unusedSimpArgs false

variable {C : Calls}

/-! `factor` -/

def swF (wl : List (List Frac)) (S : Nat) (l : Int) : Frac := if S.testBit l.natAbs then fw wl l.natAbs (decide (0 < l)) else fone
def ssF (wl : List (List Frac)) (S : Nat) (v : Int) : Frac :=
  if S.testBit v.natAbs then fadd (fw wl v.natAbs true) (fw wl v.natAbs false) else fone
def factorF (wl : List (List Frac)) (S : Nat) (lits free : List Int) : Frac :=
  free.foldl (fun x v => fmul x (ssF wl S v)) (lits.foldl (fun x l => fmul x (swF wl S l)) fone)

theorem fw_get {n : Nat} {wl : List (List Frac)} (hw : OkW n wl) {m : Nat} (hm : m < n) :
    ∃ (h : m < wl.length) (h0 : 0 < wl[m].length) (h1 : 1 < wl[m].length), fw wl (m + 1) true = wl[m][0] ∧ fw wl (m + 1) false = wl[m][1] := by
  have hi : m < wl.length := by rw [hw.1]; exact hm
  have hl := (hw.2 _ (List.getElem_mem hi)).1
  refine ⟨hi, by omega, by omega, ?_, ?_⟩
  · simp [fw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (show 0 < wl[m].length by omega)]
  · simp [fw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (show 1 < wl[m].length by omega)]

theorem shownWeight_run {n : Nat} {wl : List (List Frac)} (hw : OkW n wl) (S : Nat) {l : Int} (h0 : l ≠ 0) (hn : l.natAbs ≤ n) :
    weights.shownWeight.call [wsValue wl, .int S, .int l] = some (swF wl S l).value := by
  have c9 : weights.shownWeight.calls[9]? = some components.has.call := rfl
  obtain ⟨m, hm⟩ : ∃ m : Nat, l.natAbs = m + 1 := ⟨l.natAbs - 1, by omega⟩
  obtain ⟨hi, i0, i1, e0, e1⟩ := fw_get hw (m := m) (by omega)
  have g0 : Op2.eval .get (pairValue wl[m]) (.int 0) = some wl[m][0].value := get_pair (l := wl[m]) (k := 0) i0
  have g1 : Op2.eval .get (pairValue wl[m]) (.int 1) = some wl[m][1].value := get_pair (l := wl[m]) (k := 1) i1
  have run := has_run S (m + 1)
  push_cast at run
  unfold weights.shownWeight.call Fn.run weights.shownWeight swF
  rw [hm]
  by_cases h : l < 0
  · obtain rfl : l = -((m : Int) + 1) := by omega
    have hp : ¬ ((m : Int) + 1 < 0) := by omega
    have a1 : (0 : Int) + -1 * -((m : Int) + 1) = m + 1 := by omega
    have a2 : (m : Int) + 1 + -1 = m := by omega
    cases hS : S.testBit (m + 1)
    · rw [hS] at run
      simp [Stmt.exec, Expr.eval, op_lt, op_add, op_mul, op_push, List.replicate, update, Value.put, c9, h, a1, run, fone, Frac.value]
    · rw [hS] at run
      simp [Stmt.exec, Expr.eval, op_lt, op_add, op_mul, op_push, List.replicate, update, Value.put, c9, h, hp, a1, a2, run, get_ws hi, g1, e1]
  · obtain rfl : l = (m : Int) + 1 := by omega
    have hp : 0 < (m : Int) + 1 := by omega
    have a2 : (m : Int) + 1 + -1 = m := by omega
    cases hS : S.testBit (m + 1)
    · rw [hS] at run
      simp [Stmt.exec, Expr.eval, op_lt, op_add, op_mul, op_push, List.replicate, update, Value.put, c9, h, run, fone, Frac.value]
    · rw [hS] at run
      simp [Stmt.exec, Expr.eval, op_lt, op_add, op_mul, op_push, List.replicate, update, Value.put, c9, h, hp, a2, run, get_ws hi, g0, e0]

theorem shownSum_run {n : Nat} {wl : List (List Frac)} (hw : OkW n wl) (S : Nat) {v : Int} (h0 : 0 < v) (hn : v ≤ n) :
    weights.shownSum.call [wsValue wl, .int S, .int v] = some (ssF wl S v).value := by
  have c9 : weights.shownSum.calls[9]? = some components.has.call := rfl
  have c42 : weights.shownSum.calls[42]? = some weights.numAdd.call := rfl
  obtain ⟨m, hm⟩ : ∃ m : Nat, v.natAbs = m + 1 := ⟨v.natAbs - 1, by omega⟩
  obtain ⟨hi, i0, i1, e0, e1⟩ := fw_get hw (m := m) (by omega)
  have g0 : Op2.eval .get (pairValue wl[m]) (.int 0) = some wl[m][0].value := get_pair (l := wl[m]) (k := 0) i0
  have g1 : Op2.eval .get (pairValue wl[m]) (.int 1) = some wl[m][1].value := get_pair (l := wl[m]) (k := 1) i1
  have run := has_run S (m + 1)
  push_cast at run
  unfold weights.shownSum.call Fn.run weights.shownSum ssF
  rw [hm]
  obtain rfl : v = (m : Int) + 1 := by omega
  have a2 : (m : Int) + 1 + -1 = m := by omega
  cases hS : S.testBit (m + 1)
  · rw [hS] at run
    simp [Stmt.exec, Expr.eval, op_add, op_mul, op_push, List.replicate, update, Value.put, c9, run, fone, Frac.value]
  · rw [hS] at run
    simp [Stmt.exec, Expr.eval, op_add, op_mul, op_push, List.replicate, update, Value.put, c9, c42, a2, run, get_ws hi, g0, g1, e0, e1,
      numAdd_run]

theorem factor_run {n : Nat} {wl : List (List Frac)} (hw : OkW n wl) (S : Nat) {lits free : List Int} (chosen hints : List Int)
    (hl : ∀ l ∈ lits, l ≠ 0 ∧ l.natAbs ≤ n) (hf : ∀ v ∈ free, 0 < v ∧ v ≤ n) :
    weights.factor.call [wsValue wl, .int S, branchValue lits chosen free hints] = some (factorF wl S lits free).value := by
  have c43 : weights.factor.calls[43]? = some weights.numMul.call := rfl
  have c60 : weights.factor.calls[60]? = some weights.shownWeight.call := rfl
  have c61 : weights.factor.calls[61]? = some weights.shownSum.call := rfl
  refine (fold_loop lits (fun x l => fmul x (swF wl S l)) Frac.value (b := fone)
    (E := fun a w => [wsValue wl, .int S, branchValue lits chosen free hints, a, w]) (w := .int 0) ?_ ?_ ?_).elim fun w1 h1 =>
    (fold_loop free (fun x v => fmul x (ssF wl S v)) Frac.value (b := lits.foldl (fun x l => fmul x (swF wl S l)) fone)
      (E := fun a w => [wsValue wl, .int S, branchValue lits chosen free hints, a, w]) (w := w1) ?_ ?_ ?_).elim fun w2 h2 =>
      call_run (seq_run rfl (seq_run h1 h2)) rfl
  · exact places
  · ev [branchValue]
  · intro k h b
    have := hl _ (List.getElem_mem h)
    simp [Expr.eval, c43, c60, op_push, op_get, get0, branchValue, get_ints h, shownWeight_run hw S this.1 this.2, numMul_run]
  · exact places
  · ev [branchValue]
  · intro k h b
    have := hf _ (List.getElem_mem h)
    simp [Expr.eval, c43, c61, op_push, op_get, get2, branchValue, get_ints h, shownSum_run hw S this.1 this.2, numMul_run]

theorem prod_num {α} (g : α → Frac) (hg : ∀ a, 0 < (g a).den) : ∀ (xs : List α) (c : Frac), 0 < c.den →
    0 < (xs.foldl (fun x a => fmul x (g a)) c).den ∧ (xs.foldl (fun x a => fmul x (g a)) c).num = xs.foldl (fun x a => x * (g a).num) c.num
  | [], c, hc => ⟨hc, rfl⟩
  | a :: xs, c, hc => by
    obtain ⟨h1, h2⟩ := prod_num g hg xs (fmul c (g a)) (fmul_den hc (hg a))
    refine ⟨h1, ?_⟩
    rw [List.foldl_cons, h2, fmul_num (by omega) (by have := hg a; omega)]
    rfl

theorem factorF_num {n : Nat} {wl : List (List Frac)} (hw : OkW n wl) (S : Nat) (lits free : List Int) :
    0 < (factorF wl S lits free).den ∧ (factorF wl S lits free).num = fac (wfun wl) S lits free := by
  have d1 (l) : 0 < (swF wl S l).den := by
    unfold swF; split
    · exact fw_den hw _ _
    · decide
  have d2 (v) : 0 < (ssF wl S v).den := by
    unfold ssF; split
    · exact fadd_den (fw_den hw _ _) (fw_den hw _ _)
    · decide
  have e1 : (fun l => (swF wl S l).num) = sw (wfun wl) S := funext fun l => by
    unfold swF sw; split
    · rfl
    · exact fone_num
  have e2 : (fun v => (ssF wl S v).num) = ss (wfun wl) S := funext fun v => by
    unfold ssF ss; split
    · exact fadd_num (by have := fw_den hw v.natAbs true; omega) (by have := fw_den hw v.natAbs false; omega)
    · exact fone_num
  obtain ⟨a1, a2⟩ := prod_num (swF wl S) d1 lits fone (by decide)
  obtain ⟨b1, b2⟩ := prod_num (ssF wl S) d2 free _ a1
  refine ⟨b1, ?_⟩
  unfold factorF fac
  rw [b2, a2, fone_num]
  show List.foldl (fun x a => x * (fun v => (ssF wl S v).num) a) (List.foldl (fun x a => x * (fun l => (swF wl S l).num) a) 1 lits) free = _
  rw [e1, e2]

/-! `extendBy` -/

theorem foldl_mul {α} (g : α → Num) : ∀ (xs : List α) (c : Num), xs.foldl (fun x a => x * g a) c = c * xs.foldl (fun x a => x * g a) 1
  | [], c => (mul_one c).symm
  | a :: xs, c => by
    rw [List.foldl_cons, List.foldl_cons, foldl_mul g xs (c * g a), foldl_mul g xs (1 * g a), one_mul, mul_assoc]

/-- As `extendBy_some` in the proof of `components.lib`, for a set of ways and the sum of its weights. `k` does not matter. -/
theorem extendBy_ways {n : Nat} {cs : List (List Int)} {S V K : Nat} {k : Int} {outer lits chosen free hints : List Int} {occ : Array Value}
    {v} (ho : Occ n cs occ)
    (h : components.extendBy.call [.list #[cnfValue n cs, .list occ], componentValue n cs S S V outer K k, branchValue lits chosen free hints] =
      some v) (w : Nat → Bool → Num) :
    ∃ (V' K' : Nat) (j : Int), v = extendedValue V' K' j ∧ (∀ l ∈ lits, l ≠ 0 ∧ l.natAbs ≤ n) ∧ (∀ x ∈ free, 0 < x ∧ x ≤ n) ∧
      ∀ Q W, (∀ σ, Q σ → ∀ l ∈ lits, l ≠ 0 → lit σ l = true) → Ways cs n S V Q K [] W →
        ∃ W', Ways cs n S V' Q K' lits W' ∧ total n (V' &&& S) w W' = total n (V &&& S) w W * fac w S lits free := by
  let X : Value := .list #[cnfValue n cs, .list occ]
  let P : Value := componentValue n cs S S V outer K k
  let B : Value := branchValue lits chosen free hints
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨e3, h3, h⟩ := seq_some h
  obtain ⟨e4, h4, h⟩ := seq_some h
  obtain ⟨e5, h5, h⟩ := seq_some h
  obtain ⟨e6, h6, h7⟩ := seq_some h
  cases h1
  cases h2
  cases h3
  obtain ⟨V1, K1, w1, w2, rfl, hz, hl1⟩ := loop_inv (n := lits.length)
    (fun i e => ∃ (V' K' : Nat) (w1 w2 : Value), e = [X, P, B, .int n, .int V', .int K', w1, w2, .int 0] ∧
      (∀ j (h : j < lits.length), j < i → lits[j] ≠ 0 ∧ lits[j].natAbs ≤ n) ∧
      ∀ Q W, (∀ σ, Q σ → ∀ l ∈ lits, l ≠ 0 → lit σ l = true) → Ways cs n S V Q K [] W →
        ∃ A W', (∀ j (h : j < lits.length), j < i → lits[j] ∈ A) ∧ Ways cs n S V' Q K' A W' ∧
          total n (V' &&& S) w W' = total n (V &&& S) w W * (lits.take i).foldl (fun x l => x * sw w S l) 1)
    h4 (by ev [branchValue]) ⟨V, K, _, _, rfl, fun j _ h => absurd h (Nat.not_lt_zero j),
      fun Q W _ hW => ⟨[], W, fun j _ h => absurd h (Nat.not_lt_zero j), hW, by rw [List.take_zero]; exact (mul_one _).symm⟩⟩ (by
      rintro i e e' hi ⟨V', K', w1, w2, rfl, hz, hl⟩ h
      obtain ⟨s, rfl, hq, hn, hs⟩ := new_lit ho (l := lits[i]) (by ev [B, branchValue, get_ints hi]) h
      obtain ⟨h0, hd⟩ := and_true hq
      ev_at h0 []
      have hd := disjoint_some (V := V') (v := lits[i].natAbs) hd rfl rfl
      have hm := List.getElem_mem hi
      refine ⟨_, _, _, _, rfl, fun j hj hji => ?_, fun Q W hQ hW => ?_⟩
      · by_cases e : j = i
        · subst e; exact ⟨h0, hn⟩
        · exact hz j hj (by omega)
      · obtain ⟨A, W', hA, hW', ht⟩ := hl Q W hQ hW
        obtain ⟨W'', hW'', ht'⟩ := hW'.lit_step h0 hn hd hs (fun _ σ hσ => hQ σ hσ _ hm h0) w
        refine ⟨lits[i] :: A, W'', fun j hj hji => ?_, hW'', ?_⟩
        · by_cases e : j = i
          · subst e; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hA j hj (by omega))
        · rw [ht', ht, List.take_succ_eq_append_getElem hi, List.foldl_append, mul_assoc]; rfl)
  obtain ⟨V2, K2, w1, w2, rfl, hl2⟩ := loop_inv (n := chosen.length)
    (fun i e => ∃ (V' K' : Nat) (w1 w2 : Value), e = [X, P, B, .int n, .int V', .int K', w1, w2, .int 0] ∧
      ∀ Q A W, Ways cs n S V1 Q K1 A W → ∃ W', Ways cs n S V' Q K' A W' ∧ total n (V' &&& S) w W' = total n (V1 &&& S) w W)
    h5 (by ev [B, branchValue]) ⟨V1, K1, _, _, rfl, fun Q A W hW => ⟨W, hW, rfl⟩⟩ (by
      rintro i e e' hi ⟨V', K', w1, w2, rfl, hl⟩ h
      obtain ⟨s, rfl, hq, hn, hs⟩ := new_lit ho (l := chosen[i]) (by ev [B, branchValue, get_ints hi]) h
      obtain ⟨hq, hS⟩ := and_true hq
      obtain ⟨h0, hd⟩ := and_true hq
      ev_at h0 []
      have hd := disjoint_some (V := V') (v := chosen[i].natAbs) hd rfl rfl
      have hS := (and_bit _ _).mp (disjoint_some (V := S) (v := chosen[i].natAbs) hS rfl rfl)
      refine ⟨_, _, _, _, rfl, fun Q A W hW => ?_⟩
      obtain ⟨W', hW', ht⟩ := hl Q A W hW
      obtain ⟨W'', hW'', ht'⟩ := hW'.lit_step h0 hn hd hs (fun h => by rw [hS] at h; cases h) w
      refine ⟨W'', hW''.sub fun _ => List.mem_cons_of_mem _, ?_⟩
      rw [ht', ht]
      simp only [sw, hS, Bool.false_eq_true, ite_false]
      exact mul_one _)
  cases h6
  obtain ⟨V3, t, w1, w2, rfl, hfr, hl3⟩ := loop_inv (n := free.length)
    (fun i e => ∃ (V' t : Nat) (w1 w2 : Value), e = [X, P, B, .int n, .int V', .int K2, w1, w2, .int t] ∧
      (∀ j (h : j < free.length), j < i → 0 < free[j] ∧ free[j] ≤ n) ∧
      ∀ Q A W, Ways cs n S V2 Q K2 A W → Ways cs n S V' Q K2 A W ∧
        total n (V' &&& S) w W = total n (V2 &&& S) w W * (free.take i).foldl (fun x v => x * ss w S v) 1)
    h7 (by ev [B, branchValue]) ⟨V2, 0, _, _, rfl, fun j _ h => absurd h (Nat.not_lt_zero j),
      fun Q A W hW => ⟨hW, by rw [List.take_zero]; exact (mul_one _).symm⟩⟩ (by
      rintro i e e' hi ⟨V', t, w1, w2, rfl, hfr, hl⟩ h
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨e2, h2, h3⟩ := seq_some h
      obtain ⟨hq, rfl⟩ := require_some h1
      obtain ⟨hq, hd⟩ := and_true hq
      obtain ⟨h0, hn⟩ := and_true hq
      ev_at h0 [B, branchValue, get_ints hi]
      ev_at hn [B, branchValue, get_ints hi]
      obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ free[i] by omega)
      have item : ∀ a b c d : Value, Expr.eval components.extendBy.calls [X, P, B, a, b, c, .int i, d, .int t]
          (.op2 .get (.op2 .get (.var 2) (.const (.int 2))) (.var 6)) = some (.int v) := by
        intro a b c d; ev [B, branchValue, get_ints hi, hv]
      have hd := disjoint_some (V := V') (v := v) hd rfl (item _ _ _ _)
      have h2 := h2.symm.trans (join_run (V := V') (v := v) rfl rfl (item _ _ _ _))
      cases h2
      have step : ∀ Q A W, Ways cs n S V2 Q K2 A W → Ways cs n S (V' ||| 2 ^ v) Q K2 A W ∧
          total n ((V' ||| 2 ^ v) &&& S) w W = total n (V2 &&& S) w W * (free.take (i + 1)).foldl (fun x v => x * ss w S v) 1 := by
        intro Q A W hW
        obtain ⟨hW', ht⟩ := hl Q A W hW
        obtain ⟨hW'', ht'⟩ := hW'.free_step (v := v) (by omega) (by omega) hd w
        refine ⟨hW'', ?_⟩
        rw [ht', ht, List.take_succ_eq_append_getElem hi, List.foldl_append, mul_assoc, hv]; rfl
      have scope : ∀ j (h : j < free.length), j < i + 1 → 0 < free[j] ∧ free[j] ≤ n := fun j hj hji => by
        by_cases e : j = i
        · subst e; omega
        · exact hfr j hj (by omega)
      rcases ite_some h3 with ⟨-, h3⟩ | ⟨-, h3⟩
      · cases h3; exact ⟨_, t + 1, _, _, rfl, scope, step⟩
      · cases h3; exact ⟨_, t, _, _, rfl, scope, step⟩)
  refine ⟨V3, K2, k * (2 ^ t : Nat), ?_, fun l hl => ?_, fun x hx => ?_, fun Q W hQ hW => ?_⟩
  · refine Option.some.inj (hr.symm.trans ?_)
    have hb : Op1.eval .bit (.int t) = some (.int (2 ^ t : Nat)) := op_bit _
    simp [components.extendBy, Expr.eval, X, P, B, branchValue, extendedValue, fields n cs S S V outer K k, op_get, get0, get1, get2, get3, get4, op_push, hb, op_mul]
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    exact hz j hj hj
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact hfr j hj hj
  · obtain ⟨A, W1, hA, hW1, t1⟩ := hl1 Q W hQ hW
    obtain ⟨W2, hW2, t2⟩ := hl2 Q A W1 hW1
    obtain ⟨hW3, t3⟩ := hl3 Q A W2 hW2
    refine ⟨W2, hW3.sub fun l hl => ?_, ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
      exact hA j hj hj
    · rw [t3, t2, t1, List.take_length, List.take_length, mul_assoc, fac, foldl_mul (ss w S) free (lits.foldl _ _)]

/-- One branch, as `arm` in the proof of `components.lib`. -/
theorem warm {n : Nat} {cs ds : List (List Int)} {outer start o lits chosen free hints : List Int} {a wv : Value} {S V K : Nat} {k : Int}
    {occ : Array Value} (hd : InScope n ds) (hf : ∀ σ, cnf σ cs = true → cnf σ ds = true) (hocc : Occ n cs occ) (ho : Scope n o)
    (h1 : components.propagate.call [impliedValue n cs ds, ints outer, ints start, ints hints] = some a)
    (h2 : components.branchHolds.call [a, .int n, branchValue lits chosen free hints, componentValue n cs S S V o K k] = some (.bool true))
    (h3 : components.extendBy.call [.list #[cnfValue n cs, .list occ], componentValue n cs S S V o K k, branchValue lits chosen free hints] =
      some wv) (w : Nat → Bool → Num) {W : Assignment → Bool}
    (hW : Ways cs n S V (fun σ => cnf σ cs = true ∧ clause σ o = false) K [] W) :
    ∃ (V' K' : Nat) (j : Int), wv = extendedValue V' K' j ∧ (∀ l ∈ lits, l ≠ 0 ∧ l.natAbs ≤ n) ∧ (∀ x ∈ free, 0 < x ∧ x ≤ n) ∧
      ∃ W', Ways cs n S V' (fun σ => (cnf σ cs = true ∧ clause σ outer = false) ∧ ∀ l ∈ start, lit σ l = true) K' lits W' ∧
        total n (V' &&& S) w W' = total n (V &&& S) w W * fac w S lits free := by
  obtain ⟨a, rfl, hk⟩ := propagate_some hd h1
  obtain ⟨ha, hb⟩ := branchHolds_some h2
  obtain ⟨V', K', j, rfl, hz, hfr, hstep⟩ := extendBy_ways hocc h3 w
  have hQ : ∀ σ, ((cnf σ cs = true ∧ clause σ outer = false) ∧ ∀ l ∈ start, lit σ l = true) → ∀ l ∈ lits, l ≠ 0 → lit σ l = true := by
    intro σ hσ l hm h0
    have := hk (-l) (by omega) (ha l hm) σ ⟨hf σ hσ.1.1, hσ.1.2, hσ.2⟩
    rw [lit_neg h0] at this
    simpa using this
  have hwk : ∀ σ, ((cnf σ cs = true ∧ clause σ outer = false) ∧ ∀ l ∈ start, lit σ l = true) → cnf σ cs = true ∧ clause σ o = false := by
    intro σ hσ
    refine ⟨hσ.1.1, Bool.eq_false_iff.mpr fun e => ?_⟩
    obtain ⟨l, hm, e⟩ := List.any_eq_true.mp e
    rw [hk l (ho l hm).1 (hb l hm) σ ⟨hf σ hσ.1.1, hσ.1.2, hσ.2⟩] at e
    cases e
  obtain ⟨W', hW', ht⟩ := hstep _ W hQ (hW.weaken hwk)
  exact ⟨V', K', j, rfl, hz, hfr, W', hW', ht⟩

end Cert.Weights
