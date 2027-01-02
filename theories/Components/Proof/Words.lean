import Components.Proof.Spec
/-
`extendWords` of `components.lib` does what `Extends` says.
-/
namespace Cert.Components
open Cert Cert.Count Cert.Cnf

set_option linter.unusedSimpArgs false

variable {C : Calls}

/-! Steps of `extendWords`: the variables and clauses of a branch in pieces of 30 elements. -/

namespace ExtendWords

/-- Pieces that stand for the variables `D`, each once. -/
def Marks (a : Array Value) (D : List Nat) : Prop := Words a ∧ D.Nodup ∧ ∀ x, WordBit a x ↔ x ∈ D

theorem words_replicate (k : Nat) : Words (Array.replicate k (.int 0)) ∧ ∀ x, ¬ WordBit (Array.replicate k (.int 0)) x := by
  constructor
  · intro x hx
    rw [Array.mem_replicate] at hx
    exact ⟨0, hx.2, by decide⟩
  · rintro x ⟨m, hm, hb⟩
    rw [Array.getElem?_replicate] at hm
    split at hm
    · cases hm; simp at hb
    · cases hm

/-- Piece `w` of `a` with the bits of `m` added. -/
theorem words_put {a b : Array Value} {w m m' : Nat} (ha : Words a) (hw : a[w]? = some (.int m')) (hm : m < 2 ^ 30)
    (hp : Put a w (.int (m' ||| m : Nat)) b) :
    Words b ∧ ∀ x, WordBit b x ↔ WordBit a x ∨ (x / 30 = w ∧ m.testBit (x % 30) = true) := by
  have hg : ∀ j : Nat, b[j]? = if j = w then some (.int (m' ||| m : Nat)) else a[j]? := by
    intro j
    have := hp.2 j
    rw [get_nat, get_nat] at this
    rw [this]
    by_cases e : j = w
    · simp [e]
    · simp [e, show ¬ (j : Int) = w by omega]
  obtain ⟨m'', e, hm'⟩ := ha _ (Array.mem_of_getElem? hw)
  cases e
  constructor
  · intro x hx
    obtain ⟨j, hj⟩ := Array.mem_iff_getElem?.mp hx
    rw [hg] at hj
    split at hj
    · cases hj; exact ⟨_, rfl, Nat.or_lt_two_pow hm' hm⟩
    · exact ha x (Array.mem_of_getElem? hj)
  · intro x
    unfold WordBit
    rw [hg]
    by_cases e : x / 30 = w
    · subst e; simp [hw, Nat.testBit_or, Int.natCast_inj]
    · simp [e]


/-- The piece of `vs` where `v` is. -/
def pieceOf : Expr := .op2 .get (.var 4) (.op2 .get (.var 7) (.const (.int 0)))

theorem place_eval {env : Env} {v : Nat} (h7 : env[7]? = some (place v)) :
    (Expr.op2 .get (.var 7) (.const (.int 0))).eval C env = some (.int (v / 30 : Nat)) ∧
      (Expr.op2 .get (.var 7) (.const (.int 1))).eval C env = some (.int (2 ^ (v % 30) : Nat)) := by
  rw [eval_op2 ((eval_var _ _).trans h7) (eval_const _ _), eval_op2 ((eval_var _ _).trans h7) (eval_const _ _)]
  exact ⟨rfl, rfl⟩

theorem piece_eval {env : Env} {a : Array Value} {v : Nat} (h4 : env[4]? = some (.list a)) (h7 : env[7]? = some (place v)) :
    pieceOf.eval C env = a[v / 30]? := by
  rw [pieceOf, eval_op2 ((eval_var _ _).trans h4) (place_eval h7).1, op_get, get_nat]

/-- `require vs[q[0]] & q[1] == 0`, with `q` the place of `v`: `v` is new. -/
theorem mark_fresh {env : Env} {a : Array Value} {D : List Nat} {v : Nat} (ha : Marks a D)
    (h4 : env[4]? = some (.list a)) (h7 : env[7]? = some (place v))
    (h : (Expr.op2 .eq (.op2 .and pieceOf (.op2 .get (.var 7) (.const (.int 1)))) (.const (.int 0))).eval C env = some (.bool true)) :
    v ∉ D := by
  obtain ⟨x, h1, h2⟩ := eq_true h
  rw [eval_const] at h2
  cases h2
  obtain ⟨y, z, hy, hz, h1⟩ := op2_some h1
  rw [piece_eval h4 h7] at hy
  cases (place_eval h7).2.symm.trans hz
  obtain ⟨m, rfl, -⟩ := ha.1 _ (Array.mem_of_getElem? hy)
  rw [op_meet] at h1
  have h1 : m &&& 2 ^ (v % 30) = 0 := by simpa using h1
  intro hv
  obtain ⟨m', hm', hb⟩ := (ha.2.2 v).mpr hv
  rw [hy] at hm'
  cases hm'
  rw [(and_bit _ _).mp h1] at hb
  cases hb

/-- `vs[q[0]] := vs[q[0]] | q[1]`, with `q` the place of `v`: `v` is added. -/
theorem mark_put {env env' : Env} {a : Array Value} {D : List Nat} {v : Nat} (ha : Marks a D) (hv : v ∉ D)
    (h4 : env[4]? = some (.list a)) (h7 : env[7]? = some (place v))
    (h : (Stmt.set 4 (.op2 .push (.const (.list #[])) (.op2 .get (.var 7) (.const (.int 0))))
      (.op2 .or pieceOf (.op2 .get (.var 7) (.const (.int 1))))).exec C env = some env') :
    ∃ b, env' = env.set 4 (.list b) ∧ Marks b (D ++ [v]) := by
  obtain ⟨u, i, b, hu, hi, hp, rfl⟩ := put_some h h4
  cases (place_eval h7).1.symm.trans hi
  obtain ⟨y, z, hy, hz, hu⟩ := op2_some hu
  rw [piece_eval h4 h7] at hy
  cases (place_eval h7).2.symm.trans hz
  obtain ⟨m, rfl, -⟩ := ha.1 _ (Array.mem_of_getElem? hy)
  rw [op_join] at hu
  cases hu
  obtain ⟨hw, hb⟩ := words_put ha.1 hy (Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide))) hp
  refine ⟨b, rfl, hw, ?_, fun x => ?_⟩
  · exact List.nodup_append.mpr ⟨ha.2.1, by simp, fun x hx y hy => by
      rw [List.mem_singleton] at hy; subst hy; exact fun e => hv (e ▸ hx)⟩
  · rw [hb, ha.2.2, Nat.testBit_two_pow, List.mem_append, List.mem_singleton, decide_eq_true_eq]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact .inl h
      · exact .inr (by omega)
    · rintro (h | rfl)
      · exact .inl h
      · exact .inr ⟨rfl, rfl⟩


/-- `if l < 0: l := 0 - l`, for `l` in place 6. -/
theorem abs_some {e0 e' : Env} {l : Int} (h6 : 6 < e0.length)
    (h : (Stmt.ite (.op2 .lt (.var 6) (.const (.int 0)))
      (.set 6 noPath (.op2 .add (.const (.int 0)) (.op2 .mul (.const (.int (-1))) (.var 6)))) .skip).exec C (e0.set 6 (.int l)) = some e') :
    e' = e0.set 6 (.int (l.natAbs : Int)) := by
  have g : (e0.set 6 (.int l))[6]? = some (.int l) := by simp [h6]
  rcases ite_some h with ⟨hc, h⟩ | ⟨hc, h⟩
  · rw [eval_op2 ((eval_var _ _).trans g) (eval_const _ _), op_lt] at hc
    have hc : l < 0 := by simpa using hc
    obtain ⟨x, hx, rfl⟩ := set_some h
    rw [eval_op2 (eval_const _ _) (eval_op2 (eval_const _ _) ((eval_var _ _).trans g)), op_add] at hx
    cases hx
    rw [List.set_set, show (0 + -1 * l) = (l.natAbs : Int) by omega]
  · rw [eval_op2 ((eval_var _ _).trans g) (eval_const _ _), op_lt] at hc
    have hc : ¬ l < 0 := by simpa using hc
    simp only [Stmt.exec] at h
    cases h
    rw [show (l.natAbs : Int) = l by omega]


theorem marks_zero (k : Nat) : Marks (Array.replicate k (.int 0)) [] :=
  ⟨(words_replicate k).1, List.nodup_nil, fun x => iff_of_false ((words_replicate k).2 x) List.not_mem_nil⟩

/-- `X.at[v]` -/
theorem at_eval {n : Nat} {cs : List (List Int)} {occ ps pl : Array Value} {env : Env} {s v : Nat} (hA : At (n + cs.length) pl)
    (h0 : env[0]? = some (indexValue n cs occ ps pl)) (hs : env[s]? = some (.int (v : Nat))) (hv : v ≤ n + cs.length) :
    (Expr.op2 .get (.op2 .get (.var 0) (.const (.int 3))) (.var s)).eval C env = some (place v) := by
  rw [eval_op2 (eval_op2 ((eval_var _ _).trans h0) (eval_const _ _)) ((eval_var _ _).trans hs)]
  exact (get_nat _ _).trans (hA.2 v hv)

/-- `require V & bit(v) == 0` -/
theorem bit_free {a b : Expr} {env : Env} {V v : Nat}
    (h : (Expr.op2 .eq (.op2 .and a (.op1 .bit b)) (.const (.int 0))).eval C env = some (.bool true))
    (ha : a.eval C env = some (.int V)) (hb : b.eval C env = some (.int v)) : V.testBit v = false := by
  rw [eval_op2 ((eval_op2 ha ((eval_op1 hb).trans (op_bit v))).trans (op_meet V _)) (eval_const _ _), op_eq] at h
  have h : ((V &&& 2 ^ v : Nat) : Int) = 0 := by simpa using h
  exact (and_bit V v).mp (by omega)

/-- `not V & bit(v) == 0` -/
theorem bit_test {a b : Expr} {env : Env} {V v : Nat} {r : Bool}
    (h : (Expr.op1 .not (.op2 .eq (.op2 .and a (.op1 .bit b)) (.const (.int 0)))).eval C env = some (.bool r))
    (ha : a.eval C env = some (.int V)) (hb : b.eval C env = some (.int v)) : V.testBit v = r := by
  rw [eval_op1 (eval_op2 ((eval_op2 ha ((eval_op1 hb).trans (op_bit v))).trans (op_meet V _)) (eval_const _ _)), op_not] at h
  have h := Value.bool.inj (Option.some.inj h)
  by_cases hz : V &&& 2 ^ v = 0
  · rw [(and_bit V v).mp hz, ← h]; simp [hz]
  · rw [← h]
    have : V.testBit v = true := by
      cases e : V.testBit v
      · exact absurd ((and_bit V v).mpr e) hz
      · rfl
    rw [this]; simp; omega

/-- `require V & W == 0` -/
theorem meet_zero {a b : Expr} {env : Env} {V W : Nat}
    (h : (Expr.op2 .eq (.op2 .and a b) (.const (.int 0))).eval C env = some (.bool true))
    (ha : a.eval C env = some (.int V)) (hb : b.eval C env = some (.int W)) : V &&& W = 0 := by
  rw [eval_op2 ((eval_op2 ha hb).trans (op_meet V W)) (eval_const _ _), op_eq] at h
  have h : ((V &&& W : Nat) : Int) = 0 := by simpa using h
  omega

theorem ints_of_words {a : Array Value} (ha : Words a) : ∀ x ∈ a, ∃ i : Int, x = .int i := fun x hx => by
  obtain ⟨m, rfl, -⟩ := ha x hx
  exact ⟨m, rfl⟩

/-- Pieces that stand for clauses, each with a literal of `A`. -/
def Clauses (cs : List (List Int)) (A : List Int) (a : Array Value) : Prop :=
  Words a ∧ ∀ i, WordBit a i → ∀ c, cs[i]? = some c → ∃ l ∈ A, l ∈ c

/-- `ps := X.parts[n + l]; for j < len(ps): cs[ps[j][0]] := cs[ps[j][0]] | ps[j][1]` with `l` the literal `L[j]` of a branch. -/
theorem clause_round {n : Nat} {cs : List (List Int)} {occ ps pl : Array Value} {P B w4 w6 w7 w9 w12 w13 : Value} {t N j : Nat}
    {L A : List Int} {fld : Int} {a : Array Value} {e' : Env} (hP : Parts n cs ps) (hB : Op2.eval .get B (.int fld) = some (ints L))
    (hj : j < L.length) (hL : L[j] ∈ A) (ha : Clauses cs A a)
    (h : (Stmt.seq (.set 12 noPath (.op2 .get (.op2 .get (.var 0) (.const (.int 2)))
        (.op2 .add (.var 3) (.op2 .get (.op2 .get (.var 2) (.const (.int fld))) (.var 5)))))
      (.loop 13 (.op1 .len (.var 12)) (.set 11 (.op2 .push (.const (.list #[])) (.op2 .get (.op2 .get (.var 12) (.var 13)) (.const (.int 0))))
        (.op2 .or (.op2 .get (.var 11) (.op2 .get (.op2 .get (.var 12) (.var 13)) (.const (.int 0))))
          (.op2 .get (.op2 .get (.var 12) (.var 13)) (.const (.int 1))))))).exec C
      [indexValue n cs occ ps pl, P, B, .int n, w4, .int j, w6, w7, .int t, w9, .int N, .list a, w12, w13] = some e') :
    ∃ (b : Array Value) (w12 w13 : Value),
      e' = [indexValue n cs occ ps pl, P, B, .int n, w4, .int j, w6, w7, .int t, w9, .int N, .list b, w12, w13] ∧ Clauses cs A b := by
  obtain ⟨e1, h1, h2⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  ev_at hx [hB, get_ints hj, indexValue]
  obtain ⟨qs, rfl, hq⟩ := hP _ _ hx
  obtain ⟨b, w, rfl, hb⟩ := put_loop
    (E := fun a w => [indexValue n cs occ ps pl, P, B, .int n, w4, .int j, w6, w7, .int t, w9, .int N, a, .list qs, w])
    (s := 11) (i := 13) places (Clauses cs A) (n := qs.size) (a := a) (w := w13) h2 (by ev []) ha
    (fun k a b v i hk ha hv hi hp => by
      obtain ⟨w, m, hqk, hm, hc⟩ := hq _ (Array.getElem_mem hk)
      have hqk : qs[k]? = some (.list #[.int w, .int m]) := by rw [Array.getElem?_eq_getElem hk, hqk]
      ev_at hi [get_nat, hqk]
      subst hi
      obtain ⟨y, z, hy, hz, hv⟩ := op2_some hv
      ev_at hy [get_nat, hqk]
      ev_at hz [get_nat, hqk]
      subst hz
      obtain ⟨m', rfl, -⟩ := ha.1 _ (Array.mem_of_getElem? hy)
      rw [op_join] at hv
      cases hv
      obtain ⟨hw, hb⟩ := words_put ha.1 hy hm hp
      refine ⟨hw, fun x hx c hxc => ?_⟩
      rcases (hb x).mp hx with hx | ⟨e, hx⟩
      · exact ha.2 x hx c hxc
      · exact ⟨_, hL, hc _ c hx (by rw [← e, show 30 * (x / 30) + x % 30 = x by omega]; exact hxc)⟩)
  exact ⟨b, _, _, rfl, hb⟩

end ExtendWords

open ExtendWords in
theorem extendWords_spec {n : Nat} {cs : List (List Int)} {S O V K : Nat} {k : Int} {outer lits chosen free hints : List Int} {X v}
    (hX : IndexOk n cs X)
    (h : components.extendWords.call [X, componentValue n cs S O V outer K k, branchValue lits chosen free hints] = some v) :
    ∃ (V' K' : Nat) (k' : Int), v = extendedValue V' K' k' ∧ Extends n cs S O V K k lits chosen free V' K' k' := by
  obtain ⟨occ, ps, pl, rfl, -, hP, hA⟩ := hX
  let X : Value := indexValue n cs occ ps pl
  let P : Value := componentValue n cs S O V outer K k
  let B : Value := branchValue lits chosen free hints
  have cGather : components.extendWords.calls[components.gather.pos]? = some components.gather.call := rfl
  obtain ⟨env, h, hr⟩ := call_some h
  simp only [show components.extendWords.locals = 11 from rfl, List.replicate, List.cons_append, List.nil_append] at h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨e3, h3, h⟩ := seq_some h
  obtain ⟨e4, h4, h⟩ := seq_some h
  obtain ⟨e5, h5, h⟩ := seq_some h
  obtain ⟨e6, h6, h⟩ := seq_some h
  obtain ⟨e7, h7, h⟩ := seq_some h
  obtain ⟨e8, h8, h⟩ := seq_some h
  obtain ⟨e9, h9, h⟩ := seq_some h
  obtain ⟨e10, h10, h11⟩ := seq_some h
  -- n := X.F.nvars
  obtain ⟨x, hx, rfl⟩ := set_some h1
  ev_at hx [indexValue]
  subst hx
  -- vs := array(X.at[n][0] + 1, 0)
  obtain ⟨x, hx, rfl⟩ := set_some h2
  ev_at hx [indexValue, get_nat, hA.2 n (by omega)]
  rw [show (n : Int) / 30 + 1 = ((n / 30 + 1 : Nat) : Int) by omega, op_fill] at hx
  cases hx
  -- the variables of the literals: `vs` stands for them
  obtain ⟨a1, w5, w6, w7, rfl, hm1, hr1⟩ := loop_inv (n := lits.length)
    (fun j e => ∃ (a : Array Value) (w5 w6 w7 : Value),
      e = [X, P, B, .int n, .list a, w5, w6, w7, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0] ∧
      Marks a ((lits.take j).map Int.natAbs) ∧ ∀ l ∈ lits.take j, l ≠ 0 ∧ l.natAbs ≤ n)
    h3 (by ev [B, branchValue]) ⟨_, _, _, _, rfl, marks_zero _, by simp⟩ (by
      rintro j e e' hj ⟨a, w5, w6, w7, rfl, hm, hr⟩ h
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨e2, h2, h⟩ := seq_some h
      obtain ⟨e3, h3, h⟩ := seq_some h
      obtain ⟨e4, h4, h⟩ := seq_some h
      obtain ⟨e5, h5, h6⟩ := seq_some h
      obtain ⟨x, hx, rfl⟩ := set_some h1
      ev_at hx [B, branchValue, get_ints hj]
      subst hx
      cases abs_some (by simp) h2
      obtain ⟨hq, rfl⟩ := require_some h3
      obtain ⟨h0, hn⟩ := and_true hq
      ev_at h0 []
      have hn := not_lt_some hn
      obtain ⟨x, hx, rfl⟩ := set_some h4
      cases (at_eval hA rfl rfl (by omega)).symm.trans hx
      obtain ⟨hq, rfl⟩ := require_some h5
      have hv := mark_fresh hm rfl rfl hq
      obtain ⟨b, rfl, hb⟩ := mark_put hm hv rfl rfl h6
      refine ⟨b, _, _, _, rfl, ?_, ?_⟩
      · rwa [List.take_succ_eq_append_getElem hj, List.map_append]
      · rw [List.take_succ_eq_append_getElem hj]
        intro l hl
        rcases List.mem_append.mp hl with hl | hl
        · exact hr l hl
        · rw [List.mem_singleton] at hl; subst hl; omega)
  rw [List.take_length] at hm1 hr1
  -- the variables of the chosen literals, not in `S`
  obtain ⟨a2, w5, w6, w7, rfl, hm2, hr2⟩ := loop_inv (n := chosen.length)
    (fun j e => ∃ (a : Array Value) (w5 w6 w7 : Value),
      e = [X, P, B, .int n, .list a, w5, w6, w7, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0] ∧
      Marks a (lits.map Int.natAbs ++ (chosen.take j).map Int.natAbs) ∧
      ∀ l ∈ chosen.take j, l ≠ 0 ∧ l.natAbs ≤ n ∧ S.testBit l.natAbs = false)
    h4 (by ev [B, branchValue]) ⟨_, _, _, _, rfl, by simpa using hm1, by simp⟩ (by
      rintro j e e' hj ⟨a, w5, w6, w7, rfl, hm, hr⟩ h
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨e2, h2, h⟩ := seq_some h
      obtain ⟨e3, h3, h⟩ := seq_some h
      obtain ⟨e4, h4, h⟩ := seq_some h
      obtain ⟨e5, h5, h6⟩ := seq_some h
      obtain ⟨x, hx, rfl⟩ := set_some h1
      ev_at hx [B, branchValue, get_ints hj]
      subst hx
      cases abs_some (by simp) h2
      obtain ⟨hq, rfl⟩ := require_some h3
      obtain ⟨hq, hS⟩ := and_true hq
      obtain ⟨h0, hn⟩ := and_true hq
      ev_at h0 []
      have hn := not_lt_some hn
      have hS := bit_free (V := S) hS rfl rfl
      obtain ⟨x, hx, rfl⟩ := set_some h4
      cases (at_eval hA rfl rfl (by omega)).symm.trans hx
      obtain ⟨hq, rfl⟩ := require_some h5
      have hv := mark_fresh hm rfl rfl hq
      obtain ⟨b, rfl, hb⟩ := mark_put hm hv rfl rfl h6
      refine ⟨b, _, _, _, rfl, ?_, ?_⟩
      · rwa [List.take_succ_eq_append_getElem hj, List.map_append, ← List.append_assoc]
      · rw [List.take_succ_eq_append_getElem hj]
        intro l hl
        rcases List.mem_append.mp hl with hl | hl
        · exact hr l hl
        · rw [List.mem_singleton] at hl; subst hl; exact ⟨by omega, by omega, hS⟩)
  rw [List.take_length] at hm2 hr2
  -- twos := 0
  obtain ⟨x, hx, rfl⟩ := set_some h5
  cases hx
  -- the free variables, and how many of them are in `O`
  obtain ⟨a3, t, w5, w6, w7, w9, rfl, hm3, hr3, ht⟩ := loop_inv (n := free.length)
    (fun j e => ∃ (a : Array Value) (t : Nat) (w5 w6 w7 w9 : Value),
      e = [X, P, B, .int n, .list a, w5, w6, w7, .int t, w9, .int 0, .int 0, .int 0, .int 0] ∧
      Marks a (lits.map Int.natAbs ++ chosen.map Int.natAbs ++ (free.take j).map Int.toNat) ∧
      (∀ f ∈ free.take j, 0 < f ∧ f ≤ n) ∧ t = (free.take j).countP (fun f => O.testBit f.toNat))
    h6 (by ev [B, branchValue]) ⟨_, 0, _, _, _, _, rfl, by simpa using hm2, by simp, by simp⟩ (by
      rintro j e e' hj ⟨a, t, w5, w6, w7, w9, rfl, hm, hr, ht⟩ h
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨e2, h2, h⟩ := seq_some h
      obtain ⟨e3, h3, h⟩ := seq_some h
      obtain ⟨e4, h4, h⟩ := seq_some h
      obtain ⟨e5, h5, h6⟩ := seq_some h
      obtain ⟨x, hx, rfl⟩ := set_some h1
      ev_at hx [B, branchValue, get_ints hj]
      subst hx
      obtain ⟨hq, rfl⟩ := require_some h2
      obtain ⟨h0, hn⟩ := and_true hq
      ev_at h0 []
      have hn := not_lt_some hn
      obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ free[j] by omega)
      obtain ⟨x, hx, rfl⟩ := set_some h3
      cases (at_eval (v := v) hA rfl (by simp [hv]) (by omega)).symm.trans hx
      obtain ⟨hq, rfl⟩ := require_some h4
      have hv' := mark_fresh hm rfl rfl hq
      obtain ⟨b, rfl, hb⟩ := mark_put hm hv' rfl rfl h5
      have hb : Marks b (lits.map Int.natAbs ++ chosen.map Int.natAbs ++ (free.take (j + 1)).map Int.toNat) := by
        rwa [List.take_succ_eq_append_getElem hj, List.map_append, ← List.append_assoc, List.map_singleton, hv, Int.toNat_natCast]
      have hr' : ∀ f ∈ free.take (j + 1), 0 < f ∧ f ≤ n := by
        rw [List.take_succ_eq_append_getElem hj]
        intro l hl
        rcases List.mem_append.mp hl with hl | hl
        · exact hr l hl
        · rw [List.mem_singleton] at hl; subst hl; omega
      rcases ite_some h6 with ⟨hc, h⟩ | ⟨hc, h⟩
      · have hO := bit_test (V := O) (v := v) hc rfl (by simp [eval_var, hv])
        obtain ⟨x, hx, rfl⟩ := set_some h
        ev_at hx []
        subst hx
        refine ⟨b, t + 1, .int j, w6, place v, .int free[j], by simp, hb, hr', ?_⟩
        simp [List.take_succ_eq_append_getElem hj, List.countP_append, hv, hO, ht]
      · have hO := bit_test (V := O) (v := v) hc rfl (by simp [eval_var, hv])
        simp only [Stmt.exec] at h
        cases h
        refine ⟨b, t, _, _, _, _, rfl, hb, hr', ?_⟩
        simp [List.take_succ_eq_append_getElem hj, List.countP_append, hv, hO, ht])
  rw [List.take_length] at hm3 hr3 ht
  -- new := gather(vs): the new variables
  obtain ⟨N, hN, hNb⟩ := pack_bits hm3.1
  obtain ⟨x, hx, rfl⟩ := set_some h7
  rw [eval_call cGather (vs := [.list a3]) rfl] at hx
  have hx : x = .int (N : Nat) := by rw [gather_some (ints_of_words hm3.1) hx, hN]
  subst hx
  have hnew : ∀ x, N.testBit x = true ↔ x ∈ newVars lits chosen free := fun x => (hNb x).trans (hm3.2.2 x)
  -- require p.vars & new == 0
  obtain ⟨hq, rfl⟩ := require_some h8
  have hVN := meet_zero (V := V) (W := N) hq rfl rfl
  -- cs := array(X.at[len(X.F.clauses)][0] + 1, 0)
  obtain ⟨x, hx, rfl⟩ := set_some h9
  ev_at hx [X, indexValue, get_nat, hA.2 cs.length (by omega)]
  rw [show (cs.length : Int) / 30 + 1 = ((cs.length / 30 + 1 : Nat) : Int) by omega, op_fill] at hx
  cases hx
  -- the clauses with a literal of the branch
  let I : Nat → Env → Prop := fun _ e => ∃ (a : Array Value) (w4 w5 w6 w7 w9 w12 w13 : Value),
    e = [X, P, B, .int n, w4, w5, w6, w7, .int t, w9, .int N, .list a, w12, w13] ∧ Clauses cs (lits ++ chosen) a
  have h0 : Clauses cs (lits ++ chosen) (Array.replicate (cs.length / 30 + 1) (.int 0)) :=
    ⟨(words_replicate _).1, fun i hi => absurd hi ((words_replicate _).2 i)⟩
  obtain ⟨a4, w4, w5, w6, w7, w9, w12, w13, rfl, ha4⟩ := loop_inv (n := lits.length) I h10 (by ev [B, branchValue])
    ⟨_, _, _, _, _, _, _, _, rfl, h0⟩ (by
      rintro j e e' hj ⟨a, w4, w5, w6, w7, w9, w12, w13, rfl, ha⟩ h
      obtain ⟨b, w12, w13, rfl, hb⟩ := clause_round (L := lits) (fld := 0) hP rfl hj (List.mem_append_left _ (List.getElem_mem hj)) ha h
      exact ⟨b, _, _, _, _, _, _, _, rfl, hb⟩)
  obtain ⟨a5, w4, w5, w6, w7, w9, w12, w13, rfl, ha5⟩ := loop_inv (n := chosen.length) I h11 (by ev [B, branchValue])
    ⟨_, _, _, _, _, _, _, _, rfl, ha4⟩ (by
      rintro j e e' hj ⟨a, w4, w5, w6, w7, w9, w12, w13, rfl, ha⟩ h
      obtain ⟨b, w12, w13, rfl, hb⟩ := clause_round (L := chosen) (fld := 1) hP rfl hj (List.mem_append_right _ (List.getElem_mem hj)) ha h
      exact ⟨b, _, _, _, _, _, _, _, rfl, hb⟩)
  -- return Extended(p.vars | new, p.clauseSet | gather(cs), p.n * bit(twos))
  obtain ⟨G, hG, hGb⟩ := pack_bits ha5.1
  have hg : ∀ y, components.gather.call [.list a5] = some y → y = .int (G : Nat) := fun y hy => by
    rw [gather_some (ints_of_words ha5.1) hy, hG]
  cases hc : components.gather.call [.list a5] with
  | none => simp [components.extendWords, Expr.eval, cGather, hc, P, fields (n : Int) cs S O V outer K k, op_push, op_join] at hr
  | some y =>
    cases hg y hc
    refine ⟨V ||| N, K ||| G, k * (2 ^ t : Nat), ?_, ?_⟩
    · refine Option.some.inj (hr.symm.trans ?_)
      simp [components.extendWords, Expr.eval, cGather, hc, P, fields (n : Int) cs S O V outer K k, extendedValue, op_push, op_mul, op_bit, op_join]
    · refine ⟨hr1, hr2, hr3, hm3.2.1, fun x hx => ?_, ?_, ⟨G, rfl, fun i c hi hb => ha5.2 i ((hGb i).mp hb) c hi⟩, ?_⟩
      · have := congrArg (·.testBit x) hVN
        simp only [Nat.testBit_and, Nat.zero_testBit, (hnew x).mpr hx, Bool.and_true] at this
        exact this
      · apply Nat.eq_of_testBit_eq
        intro x
        rw [Nat.testBit_or, testBit_addVars]
        congr 1
        cases e : N.testBit x
        · exact (decide_eq_false fun h => by rw [(hnew x).mpr h] at e; cases e).symm
        · exact (decide_eq_true ((hnew x).mp e)).symm
      · rw [ht]; push_cast; rfl

end Cert.Components
