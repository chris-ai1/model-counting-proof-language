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
  have cHas : weights.shownWeight.calls[components.has.pos]? = some components.has.call := rfl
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
      simp [Stmt.exec, Expr.eval, op_lt, op_add, op_mul, op_push, List.replicate, update, Value.put, cHas, h, a1, run, fone, Frac.value]
    · rw [hS] at run
      simp [Stmt.exec, Expr.eval, op_lt, op_add, op_mul, op_push, List.replicate, update, Value.put, cHas, h, hp, a1, a2, run, get_ws hi, g1, e1]
  · obtain rfl : l = (m : Int) + 1 := by omega
    have hp : 0 < (m : Int) + 1 := by omega
    have a2 : (m : Int) + 1 + -1 = m := by omega
    cases hS : S.testBit (m + 1)
    · rw [hS] at run
      simp [Stmt.exec, Expr.eval, op_lt, op_add, op_mul, op_push, List.replicate, update, Value.put, cHas, h, run, fone, Frac.value]
    · rw [hS] at run
      simp [Stmt.exec, Expr.eval, op_lt, op_add, op_mul, op_push, List.replicate, update, Value.put, cHas, h, hp, a2, run, get_ws hi, g0, e0]

theorem shownSum_run {n : Nat} {wl : List (List Frac)} (hw : OkW n wl) (S : Nat) {v : Int} (h0 : 0 < v) (hn : v ≤ n) :
    weights.shownSum.call [wsValue wl, .int S, .int v] = some (ssF wl S v).value := by
  have cHas : weights.shownSum.calls[components.has.pos]? = some components.has.call := rfl
  have cNumAdd : weights.shownSum.calls[weights.numAdd.pos]? = some weights.numAdd.call := rfl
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
    simp [Stmt.exec, Expr.eval, op_add, op_mul, op_push, List.replicate, update, Value.put, cHas, run, fone, Frac.value]
  · rw [hS] at run
    simp [Stmt.exec, Expr.eval, op_add, op_mul, op_push, List.replicate, update, Value.put, cHas, cNumAdd, a2, run, get_ws hi, g0, g1, e0, e1,
      numAdd_run]

theorem factor_run {n : Nat} {wl : List (List Frac)} (hw : OkW n wl) (S : Nat) {lits free : List Int} (chosen hints : List Int)
    (hl : ∀ l ∈ lits, l ≠ 0 ∧ l.natAbs ≤ n) (hf : ∀ v ∈ free, 0 < v ∧ v ≤ n) :
    weights.factor.call [wsValue wl, .int S, branchValue lits chosen free hints] = some (factorF wl S lits free).value := by
  have cNumMul : weights.factor.calls[weights.numMul.pos]? = some weights.numMul.call := rfl
  have cShownWeight : weights.factor.calls[weights.shownWeight.pos]? = some weights.shownWeight.call := rfl
  have cShownSum : weights.factor.calls[weights.shownSum.pos]? = some weights.shownSum.call := rfl
  refine (fold_loop lits (fun x l => fmul x (swF wl S l)) Frac.value (b := fone)
    (E := fun a w => [wsValue wl, .int S, branchValue lits chosen free hints, a, w]) (w := .int 0) ?_ ?_ ?_).elim fun w1 h1 =>
    (fold_loop free (fun x v => fmul x (ssF wl S v)) Frac.value (b := lits.foldl (fun x l => fmul x (swF wl S l)) fone)
      (E := fun a w => [wsValue wl, .int S, branchValue lits chosen free hints, a, w]) (w := w1) ?_ ?_ ?_).elim fun w2 h2 =>
      call_run (seq_run rfl (seq_run h1 h2)) rfl
  · exact places
  · ev [branchValue]
  · intro k h b
    have := hl _ (List.getElem_mem h)
    simp [Expr.eval, cNumMul, cShownWeight, op_push, op_get, get0, branchValue, get_ints h, shownWeight_run hw S this.1 this.2, numMul_run]
  · exact places
  · ev [branchValue]
  · intro k h b
    have := hf _ (List.getElem_mem h)
    simp [Expr.eval, cNumMul, cShownSum, op_push, op_get, get2, branchValue, get_ints h, shownSum_run hw S this.1 this.2, numMul_run]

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

/-- Clauses `G` that each have a literal of `A` are true, with the variables of `V`. -/
theorem Ways.clauses {cs n S V Q K A W} {G : Nat} (h : Ways cs n S V Q K A W)
    (hG : ∀ i c, cs[i]? = some c → G.testBit i = true → ∃ l ∈ A, l ∈ c) : Ways cs n S V Q (K ||| G) A W :=
  ⟨h.dep, h.cover, fun σ hσ => by
    obtain ⟨τ, h1, h2, h3⟩ := h.settled σ hσ
    refine ⟨τ, h1, h2.or fun i c hc hi => ?_, h3⟩
    obtain ⟨l, hl, hlc⟩ := hG i c hc hi
    exact ⟨l, hlc, h3 l hl⟩⟩

theorem ways_lits {cs : List (List Int)} {n S : Nat} {Q : Assignment → Prop} {K : Nat} (w : Nat → Bool → Num) :
    ∀ (ls : List Int) (V : Nat) (A : List Int) (W : Assignment → Bool), (∀ l ∈ ls, l ≠ 0 ∧ l.natAbs ≤ n) →
      (ls.map Int.natAbs).Nodup → (∀ v ∈ ls.map Int.natAbs, V.testBit v = false) →
      (∀ l ∈ ls, S.testBit l.natAbs = true → ∀ σ, Q σ → lit σ l = true) → Ways cs n S V Q K A W →
      ∃ W', Ways cs n S (addVars V (ls.map Int.natAbs)) Q K (ls ++ A) W' ∧
        total n (addVars V (ls.map Int.natAbs) &&& S) w W' = total n (V &&& S) w W * ls.foldl (fun x l => x * sw w S l) 1
  | [], _, _, W, _, _, _, _, hW => ⟨W, hW, (mul_one _).symm⟩
  | l :: ls, V, A, W, hl, hd, hv, hq, hW => by
    have h := hl l List.mem_cons_self
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hd hv
    obtain ⟨W1, hW1, t1⟩ := hW.lit_step (K' := 0) h.1 h.2 ((and_bit _ _).mpr hv.1) (fun _ _ _ h => by simp at h)
      (hq l List.mem_cons_self) w
    rw [Nat.or_zero] at hW1
    obtain ⟨W2, hW2, t2⟩ := ways_lits w ls _ _ W1 (fun m hm => hl m (List.mem_cons_of_mem _ hm)) hd.2 (fun v hm => by
        have hne : v ≠ l.natAbs := fun e => hd.1 (e ▸ hm)
        simp [Nat.testBit_or, Nat.testBit_two_pow, hv.2 v hm, Ne.symm hne])
      (fun m hm => hq m (List.mem_cons_of_mem _ hm)) hW1
    refine ⟨W2, hW2.sub fun m hm => ?_, ?_⟩
    · simp only [List.mem_append, List.mem_cons] at hm ⊢
      rcases hm with (rfl | hm) | hm
      · exact .inr (.inl rfl)
      · exact .inl hm
      · exact .inr (.inr hm)
    · show total n (addVars (V ||| 2 ^ l.natAbs) (ls.map Int.natAbs) &&& S) w W2 = _ * ls.foldl _ (1 * sw w S l)
      rw [t2, t1, foldl_mul (sw w S) ls (1 * sw w S l), one_mul, mul_assoc]

theorem ways_free {cs : List (List Int)} {n S : Nat} {Q : Assignment → Prop} {K : Nat} {A : List Int} (w : Nat → Bool → Num) :
    ∀ (fs : List Int) (V : Nat) (W : Assignment → Bool), (∀ v ∈ fs, 0 < v ∧ v ≤ n) → (fs.map Int.toNat).Nodup →
      (∀ v ∈ fs.map Int.toNat, V.testBit v = false) → Ways cs n S V Q K A W →
      Ways cs n S (addVars V (fs.map Int.toNat)) Q K A W ∧
        total n (addVars V (fs.map Int.toNat) &&& S) w W = total n (V &&& S) w W * fs.foldl (fun x v => x * ss w S v) 1
  | [], _, _, _, _, _, hW => ⟨hW, (mul_one _).symm⟩
  | f :: fs, V, W, hf, hd, hv, hW => by
    have h := hf f List.mem_cons_self
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hd hv
    obtain ⟨hW1, t1⟩ := hW.free_step (v := f.toNat) (by omega) (by omega) ((and_bit _ _).mpr hv.1) w
    obtain ⟨hW2, t2⟩ := ways_free w fs _ W (fun m hm => hf m (List.mem_cons_of_mem _ hm)) hd.2 (fun v hm => by
        have hne : v ≠ f.toNat := fun e => hd.1 (e ▸ hm)
        simp [Nat.testBit_or, Nat.testBit_two_pow, hv.2 v hm, Ne.symm hne]) hW1
    refine ⟨hW2, ?_⟩
    show total n (addVars (V ||| 2 ^ f.toNat) (fs.map Int.toNat) &&& S) w W = _ * fs.foldl _ (1 * ss w S f)
    rw [t2, t1, foldl_mul (ss w S) fs (1 * ss w S f), one_mul, mul_assoc, Int.toNat_of_nonneg (by omega)]

theorem foldl_sw_one (w : Nat → Bool → Num) (S : Nat) :
    ∀ (ls : List Int) (x : Num), (∀ l ∈ ls, S.testBit l.natAbs = false) → ls.foldl (fun x l => x * sw w S l) x = x
  | [], _, _ => rfl
  | l :: ls, x, h => by
    rw [List.foldl_cons, show sw w S l = 1 by simp [sw, h l List.mem_cons_self], mul_one]
    exact foldl_sw_one w S ls x fun m hm => h m (List.mem_cons_of_mem _ hm)

/-- As `extendBy_some` in the proof of `components.lib`, for a set of ways and the sum of its weights. `k` does not matter. -/
theorem extendBy_ways {n : Nat} {cs : List (List Int)} {S V K : Nat} {k : Int} {outer lits chosen free hints : List Int} {X : Value}
    {v} (hX : IndexOk n cs X)
    (h : components.extendBy.call [X, componentValue n cs S S V outer K k, branchValue lits chosen free hints] = some v)
    (w : Nat → Bool → Num) :
    ∃ (V' K' : Nat) (j : Int), v = extendedValue V' K' j ∧ (∀ l ∈ lits, l ≠ 0 ∧ l.natAbs ≤ n) ∧ (∀ x ∈ free, 0 < x ∧ x ≤ n) ∧
      ∀ Q W, (∀ σ, Q σ → ∀ l ∈ lits, l ≠ 0 → lit σ l = true) → Ways cs n S V Q K [] W →
        ∃ W', Ways cs n S V' Q K' lits W' ∧ total n (V' &&& S) w W' = total n (V &&& S) w W * fac w S lits free := by
  obtain ⟨V', K', k', rfl, E⟩ := extendBy_spec hX h
  obtain ⟨G, rfl, hG⟩ := E.clausesOk
  have nd := E.nodup
  have fr := E.fresh
  unfold newVars at nd fr
  obtain ⟨nd12, nd3, d3⟩ := List.nodup_append.mp nd
  obtain ⟨nd1, nd2, d2⟩ := List.nodup_append.mp nd12
  refine ⟨V', K ||| G, k', rfl, E.litsOk, E.freeOk, fun Q W hQ hW => ?_⟩
  rw [E.varsEq, newVars, addVars_append, addVars_append]
  obtain ⟨W1, hW1, t1⟩ := ways_lits w lits V [] W E.litsOk nd1 (fun v hv => fr v (by simp [hv]))
    (fun l hl _ σ hσ => hQ σ hσ l hl (E.litsOk l hl).1) hW
  obtain ⟨W2, hW2, t2⟩ := ways_lits w chosen _ _ W1 (fun l hl => ⟨(E.chosenOk l hl).1, (E.chosenOk l hl).2.1⟩) nd2
    (fun v hv => fresh_after (fr v (by simp [hv])) fun hm => d2 v hm v hv rfl)
    (fun l hl hS => by rw [(E.chosenOk l hl).2.2] at hS; cases hS) hW1
  obtain ⟨hW3, t3⟩ := ways_free w free _ W2 E.freeOk nd3
    (fun v hv => fresh_after (fresh_after (fr v (by simp [hv])) fun hm => d3 v (by simp [hm]) v hv rfl)
      fun hm => d3 v (by simp [hm]) v hv rfl) hW2
  have hG' : ∀ i c, cs[i]? = some c → G.testBit i = true → ∃ l ∈ chosen ++ (lits ++ []), l ∈ c := fun i c hc hi => by
    obtain ⟨l, hl, hlc⟩ := hG i c hc hi
    exact ⟨l, by simp at hl ⊢; exact hl.symm, hlc⟩
  refine ⟨W2, (hW3.clauses hG').sub fun l hl => by simp [hl], ?_⟩
  rw [t3, t2, t1, foldl_sw_one w S chosen 1 fun l hl => (E.chosenOk l hl).2.2,
    mul_one, mul_assoc, fac, foldl_mul (ss w S) free (lits.foldl _ _)]

/-- One branch, as `arm` in the proof of `components.lib`. -/
theorem warm {n : Nat} {cs ds : List (List Int)} {outer start o lits chosen free hints : List Int} {a wv : Value} {S V K : Nat} {k : Int}
    {X : Value} (hd : InScope n ds) (hf : ∀ σ, cnf σ cs = true → cnf σ ds = true) (hX : IndexOk n cs X) (ho : Scope n o)
    (h1 : components.propagate.call [impliedValue n cs ds, ints outer, ints start, ints hints] = some a)
    (h2 : components.branchHolds.call [a, .int n, branchValue lits chosen free hints, componentValue n cs S S V o K k] = some (.bool true))
    (h3 : components.extendBy.call [X, componentValue n cs S S V o K k, branchValue lits chosen free hints] =
      some wv) (w : Nat → Bool → Num) {W : Assignment → Bool}
    (hW : Ways cs n S V (fun σ => cnf σ cs = true ∧ clause σ o = false) K [] W) :
    ∃ (V' K' : Nat) (j : Int), wv = extendedValue V' K' j ∧ (∀ l ∈ lits, l ≠ 0 ∧ l.natAbs ≤ n) ∧ (∀ x ∈ free, 0 < x ∧ x ≤ n) ∧
      ∃ W', Ways cs n S V' (fun σ => (cnf σ cs = true ∧ clause σ outer = false) ∧ ∀ l ∈ start, lit σ l = true) K' lits W' ∧
        total n (V' &&& S) w W' = total n (V &&& S) w W * fac w S lits free := by
  obtain ⟨a, rfl, hk⟩ := propagate_some hd h1
  obtain ⟨ha, hb⟩ := branchHolds_some h2
  obtain ⟨V', K', j, rfl, hz, hfr, hstep⟩ := extendBy_ways hX h3 w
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
