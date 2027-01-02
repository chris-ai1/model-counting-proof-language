import Components.Proof.Spec
/-
`extendDense` of `components.lib` does what `Extends` says.
-/
namespace Cert.Components
open Cert Cert.Count Cert.Cnf

set_option linter.unusedSimpArgs false

variable {C : Calls}

/-- `V'` is `V` with the new variables `vs`, each once and none of them in `V`. -/
def VarsOk (V : Nat) (vs : List Nat) (V' : Nat) : Prop :=
  V' = addVars V vs ∧ vs.Nodup ∧ ∀ v ∈ vs, V.testBit v = false

theorem VarsOk.nil (V : Nat) : VarsOk V [] V := ⟨rfl, List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩

theorem VarsOk.snoc {V V' : Nat} {vs : List Nat} {v : Nat} (h : VarsOk V vs V') (hv : V' &&& 2 ^ v = 0) :
    VarsOk V (vs ++ [v]) (V' ||| 2 ^ v) := by
  obtain ⟨rfl, hd, hf⟩ := h
  have hb : (addVars V vs).testBit v = false := by
    have := congrArg (·.testBit v) hv
    simpa [Nat.testBit_and, Nat.testBit_two_pow] using this
  rw [testBit_addVars] at hb
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hb
  refine ⟨(addVars_snoc V vs v).symm, ?_, fun x hx => ?_⟩
  · exact List.nodup_append.mpr ⟨hd, by simp, fun a ha b hb' => by
      rw [List.mem_singleton] at hb'; subst hb'; rintro rfl; exact hb.2 ha⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hf x hx
    · rw [List.mem_singleton] at hx; subst hx; exact hb.1

/-- `K'` is `K` with clauses that each have a literal of `ls`. -/
def ClausesOk (cs : List (List Int)) (K : Nat) (ls : List Int) (K' : Nat) : Prop :=
  ∃ G : Nat, K' = K ||| G ∧ ∀ i c, cs[i]? = some c → G.testBit i = true → ∃ l ∈ ls, l ∈ c

theorem ClausesOk.nil (cs : List (List Int)) (K : Nat) : ClausesOk cs K [] K := ⟨0, by simp, fun _ _ _ h => by simp at h⟩

theorem ClausesOk.snoc {cs : List (List Int)} {K K' s : Nat} {ls : List Int} {l : Int} (h : ClausesOk cs K ls K')
    (hs : ∀ i c, cs[i]? = some c → s.testBit i = true → l ∈ c) : ClausesOk cs K (ls ++ [l]) (K' ||| s) := by
  obtain ⟨G, rfl, hG⟩ := h
  refine ⟨G ||| s, by rw [Nat.or_assoc], fun i c hc hi => ?_⟩
  rw [Nat.testBit_or] at hi
  cases h1 : G.testBit i
  · rw [h1, Bool.false_or] at hi
    exact ⟨l, List.mem_append_right _ (List.mem_singleton_self l), hs i c hc hi⟩
  · obtain ⟨x, hx, hxc⟩ := hG i c hc h1
    exact ⟨x, List.mem_append_left _ hx, hxc⟩

/-! The steps of `extendDense` -/

theorem disjoint_some {a b : Expr} {env : Env} {V v : Nat}
    (h : (Expr.op2 .eq (.op2 .and a (.op1 .bit b)) (.const (.int 0))).eval C env = some (.bool true))
    (ha : a.eval C env = some (.int V)) (hb : b.eval C env = some (.int v)) : V &&& 2 ^ v = 0 := by
  obtain ⟨x, h1, h2⟩ := eq_true h
  cases h2
  rw [eval_op2 ha ((eval_op1 hb).trans (op_bit v)), op_meet] at h1
  exact Int.ofNat.inj (Value.int.inj (Option.some.inj h1))

theorem join_run {s : Nat} {b : Expr} {env : Env} {V v : Nat} {old : Value} (hs : env[s]? = some old)
    (ha : env[s]? = some (.int V)) (hb : b.eval C env = some (.int v)) :
    (Stmt.set s noPath (.op2 .or (.var s) (.op1 .bit b))).exec C env = some (env.set s (.int (V ||| 2 ^ v : Nat))) := by
  rw [exec_set, eval_op2 ((eval_var env s).trans ha) ((eval_op1 hb).trans (op_bit v)), op_join, hs]

/-- One literal in `extendDense`: its clauses and its variable. `field`: the list it is from, `R`: what is checked. -/
theorem new_lit {n : Nat} {cs : List (List Int)} {occ ps pl : Array Value} {P B : Value} {V K i : Nat} {w1 w2 : Value} {field : Expr}
    {l : Int} {R : Expr} {e' : Env} (ho : Occ n cs occ)
    (item : field.eval C [indexValue n cs occ ps pl, P, B, .int n, .int V, .int K, .int i, w1, w2] = some (.int l))
    (h : Stmt.exec C [indexValue n cs occ ps pl, P, B, .int n, .int V, .int K, .int i, w1, w2]
      (.seq (.set 7 noPath field) (.seq (.set 5 noPath (.op2 .or (.var 5) (.op2 .get (.op2 .get (.var 0) (.const (.int 1))) (.op2 .add (.var 3) (.var 7)))))
        (.seq (.ite (.op2 .lt (.var 7) (.const (.int 0))) (.set 7 noPath (.op2 .add (.const (.int 0)) (.op2 .mul (.const (.int (-1))) (.var 7)))) .skip)
          (.seq (.require R) (.set 4 noPath (.op2 .or (.var 4) (.op1 .bit (.var 7)))))))) = some e') :
    ∃ s : Nat, e' = [indexValue n cs occ ps pl, P, B, .int n, .int (V ||| 2 ^ l.natAbs : Nat), .int (K ||| s : Nat), .int i, .int l.natAbs, w2] ∧
      R.eval C [indexValue n cs occ ps pl, P, B, .int n, .int V, .int (K ||| s : Nat), .int i, .int l.natAbs, w2] = some (.bool true) ∧
      l.natAbs ≤ n ∧ ∀ i c, cs[i]? = some c → s.testBit i = true → l ∈ c := by
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨e3, h3, h⟩ := seq_some h
  obtain ⟨e4, h4, h5⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  cases item.symm.trans hx
  obtain ⟨x, hx, rfl⟩ := set_some h2
  obtain ⟨a, b, ha, hb, hx⟩ := op2_some hx
  cases ha
  ev_at hb [indexValue]
  obtain ⟨hn, s, rfl, hs⟩ := ho _ _ hb
  rw [op_join] at hx
  cases hx
  have h3 : some e3 = some [indexValue n cs occ ps pl, P, B, .int n, .int V, .int (K ||| s : Nat), .int i, .int l.natAbs, w2] := by
    rw [← h3]
    by_cases hneg : l < 0
    · have e : (l.natAbs : Int) = -l := by omega
      rw [e]
      simp [Stmt.exec, Expr.eval, op_lt, hneg, op_mul, op_add, update, Value.put, noPath]
    · have e : (l.natAbs : Int) = l := by omega
      rw [e]
      simp [Stmt.exec, Expr.eval, op_lt, hneg]
  cases h3
  obtain ⟨hq, rfl⟩ := require_some h4
  exact ⟨s, Option.some.inj (h5.symm.trans (join_run (V := V) (v := l.natAbs) rfl rfl rfl)), hq, hn, hs⟩

theorem extendDense_spec {n : Nat} {cs : List (List Int)} {S O V K : Nat} {k : Int} {outer lits chosen free hints : List Int} {X v}
    (hX : IndexOk n cs X)
    (h : components.extendDense.call [X, componentValue n cs S O V outer K k, branchValue lits chosen free hints] = some v) :
    ∃ (V' K' : Nat) (k' : Int), v = extendedValue V' K' k' ∧ Extends n cs S O V K k lits chosen free V' K' k' := by
  obtain ⟨occ, ps, pl, rfl, ho, -, -⟩ := hX
  let X : Value := indexValue n cs occ ps pl
  let P : Value := componentValue n cs S O V outer K k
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
  -- lits: their variables are new, and their clauses are added
  obtain ⟨V1, K1, w1, w2, rfl, hv1, hc1, hl1⟩ := loop_inv (n := lits.length)
    (fun i e => ∃ (V' K' : Nat) (w1 w2 : Value), e = [X, P, B, .int n, .int V', .int K', w1, w2, .int 0] ∧
      VarsOk V ((lits.take i).map Int.natAbs) V' ∧ ClausesOk cs K (lits.take i) K' ∧ ∀ l ∈ lits.take i, l ≠ 0 ∧ l.natAbs ≤ n)
    h4 (by ev [branchValue]) ⟨V, K, _, _, rfl, VarsOk.nil V, ClausesOk.nil cs K, by simp⟩ (by
      rintro i e e' hi ⟨V', K', w1, w2, rfl, hv, hc, hl⟩ h
      obtain ⟨s, rfl, hq, hn, hs⟩ := new_lit ho (l := lits[i]) (by ev [B, branchValue, get_ints hi]) h
      obtain ⟨h0, hd⟩ := and_true hq
      ev_at h0 []
      have hd := disjoint_some (V := V') (v := lits[i].natAbs) hd rfl rfl
      rw [List.take_succ_eq_append_getElem hi]
      refine ⟨_, _, _, _, rfl, by rw [List.map_append]; exact hv.snoc hd, hc.snoc hs, fun l hl' => ?_⟩
      rcases List.mem_append.mp hl' with hl' | hl'
      · exact hl l hl'
      · rw [List.mem_singleton] at hl'; subst hl'; exact ⟨by omega, hn⟩)
  rw [List.take_length] at hv1 hc1 hl1
  -- chosen: the same, and they are hidden
  obtain ⟨V2, K2, w1, w2, rfl, hv2, hc2, hl2⟩ := loop_inv (n := chosen.length)
    (fun i e => ∃ (V' K' : Nat) (w1 w2 : Value), e = [X, P, B, .int n, .int V', .int K', w1, w2, .int 0] ∧
      VarsOk V (lits.map Int.natAbs ++ (chosen.take i).map Int.natAbs) V' ∧ ClausesOk cs K (lits ++ chosen.take i) K' ∧
      ∀ l ∈ chosen.take i, l ≠ 0 ∧ l.natAbs ≤ n ∧ S.testBit l.natAbs = false)
    h5 (by ev [B, branchValue]) ⟨V1, K1, _, _, rfl, by simpa using hv1, by simpa using hc1, by simp⟩ (by
      rintro i e e' hi ⟨V', K', w1, w2, rfl, hv, hc, hl⟩ h
      obtain ⟨s, rfl, hq, hn, hs⟩ := new_lit ho (l := chosen[i]) (by ev [B, branchValue, get_ints hi]) h
      obtain ⟨hq, hS⟩ := and_true hq
      obtain ⟨h0, hd⟩ := and_true hq
      ev_at h0 []
      have hd := disjoint_some (V := V') (v := chosen[i].natAbs) hd rfl rfl
      have hS := disjoint_some (V := S) (v := chosen[i].natAbs) hS rfl rfl
      rw [List.take_succ_eq_append_getElem hi]
      refine ⟨_, _, _, _, rfl, by rw [List.map_append, ← List.append_assoc]; exact hv.snoc hd,
        by rw [← List.append_assoc]; exact hc.snoc hs, fun l hl' => ?_⟩
      rcases List.mem_append.mp hl' with hl' | hl'
      · exact hl l hl'
      · rw [List.mem_singleton] at hl'; subst hl'; exact ⟨by omega, hn, (and_bit _ _).mp hS⟩)
  rw [List.take_length] at hv2 hc2 hl2
  cases h6
  -- free: new variables, and a factor 2 for each in opt
  obtain ⟨V3, t, w1, w2, rfl, hv3, hf3, ht⟩ := loop_inv (n := free.length)
    (fun i e => ∃ (V' t : Nat) (w1 w2 : Value), e = [X, P, B, .int n, .int V', .int K2, w1, w2, .int t] ∧
      VarsOk V (lits.map Int.natAbs ++ chosen.map Int.natAbs ++ (free.take i).map Int.toNat) V' ∧
      (∀ v ∈ free.take i, 0 < v ∧ v ≤ n) ∧ t = (free.take i).countP fun v => O.testBit v.toNat)
    h7 (by ev [B, branchValue]) ⟨V2, 0, _, _, rfl, by simpa using hv2, by simp, by simp⟩ (by
      rintro i e e' hi ⟨V', t, w1, w2, rfl, hv, hf, ht⟩ h
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨e2, h2, h3⟩ := seq_some h
      obtain ⟨hq, rfl⟩ := require_some h1
      obtain ⟨hq, hd⟩ := and_true hq
      obtain ⟨h0, hn⟩ := and_true hq
      ev_at h0 [B, branchValue, get_ints hi]
      ev_at hn [B, branchValue, get_ints hi]
      obtain ⟨v, hv'⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ free[i] by omega)
      have item : ∀ a b c d : Value, Expr.eval components.extendDense.calls [X, P, B, a, b, c, .int i, d, .int t]
          (.op2 .get (.op2 .get (.var 2) (.const (.int 2))) (.var 6)) = some (.int v) := by
        intro a b c d; ev [B, branchValue, get_ints hi, hv']
      have hd := disjoint_some (V := V') (v := v) hd rfl (item _ _ _ _)
      have h2 := h2.symm.trans (join_run (V := V') (v := v) rfl rfl (item _ _ _ _))
      cases h2
      have hand {b : Value} : Expr.eval components.extendDense.calls [X, P, B, .int n, b, .int K2, .int i, w2, .int t]
          (.op2 .and (.op2 .get (.var 1) (.const (.int 2))) (.op1 .bit (.op2 .get (.op2 .get (.var 2) (.const (.int 2))) (.var 6)))) =
            some (.int (O &&& 2 ^ v : Nat)) :=
        (eval_op2 rfl ((eval_op1 (item _ _ _ _)).trans (op_bit v))).trans (op_meet O _)
      have hvs : VarsOk V (lits.map Int.natAbs ++ chosen.map Int.natAbs ++ (free.take (i + 1)).map Int.toNat) (V' ||| 2 ^ v) := by
        rw [List.take_succ_eq_append_getElem hi, hv', List.map_append, ← List.append_assoc]; exact hv.snoc hd
      have hfs : ∀ x ∈ free.take (i + 1), 0 < x ∧ x ≤ n := by
        rw [List.take_succ_eq_append_getElem hi]
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hf x hx
        · rw [List.mem_singleton] at hx; subst hx; exact ⟨h0, by omega⟩
      have hcount : ((free.take (i + 1)).countP fun v => O.testBit v.toNat) =
          ((free.take i).countP fun v => O.testBit v.toNat) + if O.testBit v then 1 else 0 := by
        rw [List.take_succ_eq_append_getElem hi, List.countP_append, hv']
        cases hb : O.testBit v <;> simp [hb]
      rcases ite_some h3 with ⟨h4, h3⟩ | ⟨h4, h3⟩
      · have hO : O.testBit v = true := by
          obtain ⟨y, h5, h6⟩ := op1_some h4
          have h5 := (eval_op2 hand rfl).symm.trans h5
          rw [op_eq] at h5
          cases h5
          cases hO : O.testBit v
          · rw [(and_bit O v).mpr hO] at h6; cases h6
          · rfl
        cases h3
        exact ⟨_, _, _, _, rfl, hvs, hfs, by rw [hcount, ← ht, hO]; rfl⟩
      · have hO : O.testBit v = false := by
          obtain ⟨y, h5, h6⟩ := op1_some h4
          have h5 := (eval_op2 hand rfl).symm.trans h5
          rw [op_eq] at h5
          cases h5
          refine (and_bit O v).mp ?_
          have h6 : (!decide (Value.int (O &&& 2 ^ v : Nat) = .int 0)) = false := Value.bool.inj (Option.some.inj h6)
          have h6 : ((O &&& 2 ^ v : Nat) : Int) = 0 := by simpa using h6
          exact Int.ofNat.inj h6
        cases h3
        exact ⟨_, _, _, _, rfl, hvs, hfs, by rw [hcount, ← ht, hO]; rfl⟩)
  rw [List.take_length] at hv3 hf3 ht
  obtain ⟨rfl, hnd, hfr⟩ := hv3
  refine ⟨_, K2, k * 2 ^ t, ?_, ⟨hl1, hl2, hf3, hnd, hfr, rfl, hc2, by rw [ht]⟩⟩
  refine Option.some.inj (hr.symm.trans ?_)
  have hb : Op1.eval .bit (.int t) = some (.int (2 ^ t : Nat)) := op_bit _
  simp [components.extendDense, Expr.eval, X, P, B, branchValue, extendedValue, fields n cs S O V outer K k, op_get, get0, get1, get2, get3,
    get4, op_push, hb, op_mul, newVars]

end Cert.Components
