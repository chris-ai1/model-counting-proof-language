import Sat.Proof.Meaning
/-
What the functions of `sat.lib` find: `contains`, `resolvents`, and the steps of `derive`.
-/
namespace Cert.Sat
open Cert Cert.Count Cert.Cnf

set_option linter.unusedSimpArgs false

variable {n : Nat}

theorem contains_run (c : List Int) (l : Int) : sat.contains.call [ints c, .int l] = some (.bool (decide (l ∈ c))) := by
  have e : c.any (fun m => decide (m = l)) = decide (l ∈ c) := by
    apply Bool.eq_iff_iff.mpr; simp
  rw [← e]
  refine (any_loop c (fun m => decide (m = l)) (E := fun a w => [ints c, .int l, a, w]) (w := .int 0) ?_ ?_ ?_).elim
    fun w h => call_run (seq_run rfl h) rfl
  · exact places
  · ev []
  · intro k h b; ev [get_ints h]

/-- `gs` has the resolvents of `c` on `p` with these clauses, except for those that are always true. -/
def Resolvents (n : Nat) (ds : List (List Int)) (c : List Int) (p : Int) (gs : List (List Int)) : Prop :=
  InScope n gs ∧ ∀ d ∈ ds, -p ∈ d → p ∉ d → ∃ g ∈ gs, ∀ σ, clause σ g = true → clause σ c = true ∨ ∃ l ∈ d, l ≠ -p ∧ lit σ l = true

theorem resolvents_some {cs : List (List Int)} {c : List Int} {p : Int} {v} (hs : InScope n cs) (hc : Scope n c)
    (h : sat.resolvents.call [cls cs, ints c, .int p] = some v) : ∃ gs, v = cls gs ∧ Resolvents n cs c p gs := by
  have cContains : sat.resolvents.calls[sat.contains.pos]? = some sat.contains.call := rfl
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h2⟩ := seq_some h
  cases h1
  obtain ⟨gs, w1, w2, w3, w4, rfl, hg, hall⟩ := loop_inv (n := cs.length)
    (fun i e => ∃ gs w1 w2 w3 w4, e = [cls cs, ints c, .int p, cls gs, w1, w2, w3, w4] ∧ Resolvents n (cs.take i) c p gs)
    h2 (by ev []) ⟨[], _, _, _, _, rfl, by simp [InScope], by simp⟩ (by
      rintro i e e' hi ⟨gs, w1, w2, w3, w4, rfl, hg, hall⟩ h
      obtain ⟨e1, h1, h2⟩ := seq_some h
      obtain ⟨x, hx, rfl⟩ := set_some h1
      ev_at hx [get_cls hi]
      subst hx
      have hm := List.getElem_mem hi
      rcases ite_some h2 with ⟨-, h⟩ | ⟨hq, h⟩
      · obtain ⟨e1, h1, h⟩ := seq_some h
        obtain ⟨e2, h2, h3⟩ := seq_some h
        cases h1
        obtain ⟨r, w, rfl, hr, hd⟩ := loop_inv (n := cs[i].length)
          (fun k e => ∃ r w, e = [cls cs, ints c, .int p, cls gs, .int i, ints cs[i], ints r, w] ∧ Scope n r ∧
            ∀ l ∈ r, l ∈ c ∨ (l ∈ cs[i] ∧ l ≠ -p))
          h2 (by ev []) ⟨c, _, rfl, hc, fun l hl => .inl hl⟩ (by
            rintro k e e' hk ⟨r, w, rfl, hr, hd⟩ h
            rcases ite_some h with ⟨h1, h⟩ | ⟨-, h⟩
            · ev_at h1 [get_ints hk]
              obtain ⟨v, hv, rfl⟩ := push_some h rfl
              ev_at hv [get_ints hk]
              subst hv
              refine ⟨r ++ [cs[i][k]], .int k, ?_, fun l hl => ?_, fun l hl => ?_⟩
              · simp [ints]
              · rcases List.mem_append.mp hl with hl | hl
                · exact hr l hl
                · cases List.mem_singleton.mp hl; exact hs _ hm _ (List.getElem_mem hk)
              · rcases List.mem_append.mp hl with hl | hl
                · exact hd l hl
                · cases List.mem_singleton.mp hl; exact .inr ⟨List.getElem_mem hk, h1⟩
            · cases h; exact ⟨r, _, rfl, hr, hd⟩)
        obtain ⟨v, hv, rfl⟩ := push_some h3 rfl
        cases hv
        refine ⟨gs ++ [r], .int i, ints cs[i], ints r, w, ?_, fun g hg' => ?_, fun d hd' h1 h2 => ?_⟩
        · simp [cls]
        · rcases List.mem_append.mp hg' with h | h
          · exact hg g h
          · cases List.mem_singleton.mp h; exact hr
        · rw [List.take_succ_eq_append_getElem hi] at hd'
          rcases List.mem_append.mp hd' with h | h
          · obtain ⟨g, a, b⟩ := hall d h h1 h2; exact ⟨g, List.mem_append_left _ a, b⟩
          · cases List.mem_singleton.mp h
            refine ⟨r, by simp, fun σ hσ => ?_⟩
            obtain ⟨l, hl, e⟩ := clause_iff.mp hσ
            exact (hd l hl).imp (fun h => clause_iff.mpr ⟨l, h, e⟩) fun h => ⟨l, h.1, h.2, e⟩
      · cases h
        refine ⟨gs, _, _, _, _, rfl, hg, fun d hd' h1 h2 => ?_⟩
        rw [List.take_succ_eq_append_getElem hi] at hd'
        rcases List.mem_append.mp hd' with h | h
        · exact hall d h h1 h2
        · cases List.mem_singleton.mp h
          have e1 : (0 : Int) + -1 * p = -p := by omega
          rw [eval_op2 (x := .bool true) (y := .bool true) ((eval_call cContains (vs := [ints cs[i], .int (-p)]) (by ev [])).trans (by
              rw [contains_run, decide_eq_true h1]))
            ((eval_op1 ((eval_call cContains (vs := [ints cs[i], .int p]) (by ev [])).trans (contains_run _ _))).trans (by
              rw [op_not, decide_eq_false h2]; rfl))] at hq
          cases hq)
  rw [List.take_length] at hall
  exact ⟨gs, (Option.some.inj hr).symm, hg, hall⟩

/-! `derive` -/

structure Lemma' where
  drop : List Int
  clause : List Int
  pivot : Int
  hints : List (List Int)

def lemmaValue (s : Lemma') : Value := .list #[ints s.drop, ints s.clause, .int s.pivot, cls s.hints]

theorem lemma_ok {C : Calls} (v : Value) : sat.Lemma.Ok C v ↔ ∃ s, v = lemmaValue s := by
  constructor
  · rintro ⟨x, _, rfl, hx, y, _, e, hy, z, _, e', ⟨p, rfl⟩, w, _, e'', hw, e3⟩
    cases e; cases e'; cases e''; cases e3
    obtain ⟨a, rfl⟩ := (ints_ok _).mp hx
    obtain ⟨b, rfl⟩ := (ints_ok _).mp hy
    obtain ⟨c, rfl⟩ := (cls_ok _).mp hw
    exact ⟨⟨a, b, p, c⟩, rfl⟩
  · rintro ⟨⟨a, b, p, c⟩, rfl⟩
    exact ⟨_, _, rfl, (ints_ok _).mpr ⟨_, rfl⟩, _, _, rfl, (ints_ok _).mpr ⟨_, rfl⟩, _, _, rfl, ⟨_, rfl⟩, _, _, rfl, (cls_ok _).mpr ⟨_, rfl⟩, rfl⟩

def stepBody : Stmt := (sat.derive.body.drop 5).round
def checkBody : Stmt := (stepBody.nth 6).round

/-- The variables of `derive`: `S` are the steps, `L` the first ones of each step. -/
def E (K z S : Value) (n : Nat) (es : List (List Int)) (a : Array Value) (t : Int) (L M : List Value) : Env :=
  [K, z, S, .int n, cls es, .list a, .int t] ++ (L ++ M)

/-- One clause follows by unit propagation. -/
theorem check_some {K z S : Value} {es gs : List (List Int)} {a : Array Value} {t : Int} {g : Nat} (hs : InScope n es) {i : Nat} {w c p : Value}
    {u1 u2 u3 u4 u5 u6 u7 : Value} {e' : Env} {s : Lemma'}
    (hS : Op2.eval .get S (.int i) = some (lemmaValue s)) (hb : Before (t + 1) a) (hg : g < gs.length) (hgs : InScope n gs)
    (h : checkBody.exec sat.derive.calls (E K z S n es a t [.int i, w, c, p, cls gs, .int g] [u1, u2, u3, u4, u5, u6, u7]) = some e') :
    (∀ σ, cnf σ es = true → clause σ gs[g] = true) ∧
      ∃ a' v1 v2 v3 v4 v5 v6 v7, Before (t + 1 + 1) a' ∧
        e' = E K z S n es a' (t + 1) [.int i, w, c, p, cls gs, .int g] [v1, v2, v3, v4, v5, v6, v7] := by
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨e3, h3, h⟩ := seq_some h
  obtain ⟨e4, h4, h⟩ := seq_some h
  obtain ⟨e5, h5, h⟩ := seq_some h
  obtain ⟨e6, h6, h7⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  ev_at hx [E, get_cls hg]
  subst hx
  obtain ⟨x, hx, rfl⟩ := set_some h2
  obtain ⟨hints, rfl⟩ : ∃ hints, x = ints hints := by
    ev_at hx [E, hS, lemmaValue]
    obtain ⟨d, -, rfl⟩ := get_cls_some hx
    exact ⟨d, rfl⟩
  cases h3
  cases h4
  let c' := gs[g]
  have hsc : Scope n c' := hgs _ (List.getElem_mem hg)
  let G : Assignment → Prop := fun σ => cnf σ es = true ∧ clause σ c' = false
  let I : Array Value → Prop := fun a => Before (t + 1 + 1) a ∧ Known n (.int (t + 1)) (Fails G) a
  let T : Array Value → Value → Value → Value → Value → Value → Value → Env := fun a done k h d u _ =>
    [K, z, S, .int n, cls es, .list a, .int (t + 1), .int i, w, c, p, cls gs, .int g, ints c', ints hints, done, k, h, d, u]
  obtain ⟨a, done, w1, rfl, ha, hdone⟩ := loop_inv (n := c'.length)
    (fun _ e => ∃ a done w1, e = T a done w1 u5 u6 u7 u7 ∧ I a ∧ (done = .bool true → ∀ σ, ¬ G σ))
    h5 ((eval_op1 rfl).trans (len_ints _)) ⟨a, _, u4, rfl, ⟨fun j v h => (hb j v h).imp fun z h => ⟨h.1, by omega⟩, fun l _ h => by
        obtain ⟨z, e, hz⟩ := hb _ _ h
        cases e; omega⟩, fun h => by cases h⟩ (by
      rintro k e e' hk ⟨a, done, w1, rfl, ha, hdone⟩ h
      have hm := List.getElem_mem hk
      obtain ⟨e1, h1, h2⟩ := seq_some h
      obtain ⟨x, hx, rfl⟩ := set_some h1
      obtain ⟨v, j, b, hv, hj, hp, rfl⟩ := put_some h2 rfl
      cases hv
      ev_at hj [T, get_ints hk]
      subst hj
      refine ⟨b, x, _, rfl, ⟨ha.1.put (by omega) hp, ha.2.put hp fun _ σ hσ => not_clause hσ.2 hm⟩, ?_⟩
      rintro rfl
      rcases or_true hx with h | h
      · exact hdone (Option.some.inj h)
      · obtain ⟨y, h1, h2⟩ := eq_true h
        cases h2
        ev_at h1 [T, get_ints hk]
        have h0 := (hsc _ hm).1
        intro σ hσ
        have h1 := ha.2 (-c'[k]) (by omega) h1 σ hσ
        rw [lit_neg h0, not_clause hσ.2 hm] at h1
        cases h1)
  obtain ⟨a, done, w1, w2, w3, w4, rfl, ha, hdone⟩ := loop_inv (n := hints.length)
    (fun _ e => ∃ a done w1 w2 w3 w4, e = T a done w1 w2 w3 w4 w4 ∧ I a ∧ (done = .bool true → ∀ σ, ¬ G σ))
    h6 (by ev [T]) ⟨a, done, _, _, _, _, rfl, ha, hdone⟩ (by
      rintro k e e' hk ⟨a, done, w1, w2, w3, w4, rfl, ha, hdone⟩ h
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨e2, h2, h⟩ := seq_some h
      obtain ⟨e3, h3, h⟩ := seq_some h
      obtain ⟨e4, h4, h5⟩ := seq_some h
      obtain ⟨x, hx, rfl⟩ := set_some h1
      cases h2
      rw [eval_op2 (x := cls es) (y := .int hints[k]) rfl (by ev [T, get_ints hk])] at hx
      obtain ⟨d, hm, rfl⟩ := get_cls_some hx
      obtain ⟨l, w', rfl, hl⟩ := unit_loop (P := Fails G) (d := d) (u := 19) (i := 16)
        (E := fun u w' => T a done w' (.int k) (ints d) u u)
        places h3 (by ev [T]) (fun a k h => by ev [T, get_ints h])
        (fun u k h ht => by
          obtain ⟨x, h1, h2⟩ := eq_true ht
          cases h2
          ev_at h1 [T, get_ints h]
          exact ha.2 _ (hs d hm _ (List.getElem_mem h)).1 h1)
        (fun l hl => (hs d hm l hl).1)
      obtain ⟨hneg, hzero⟩ := unit_next (G := G) (fun σ hσ => List.all_eq_true.mp hσ.1 d hm) hl
      obtain ⟨done', rfl, hdone'⟩ : ∃ done', e4 = T a done' w' (.int k) (ints d) (.int l) (.int l) ∧ (done' = .bool true → ∀ σ, ¬ G σ) := by
        rcases ite_some h4 with ⟨h6, h7⟩ | ⟨-, h7⟩
        · cases h7
          ev_at h6 [T]
          exact ⟨_, rfl, fun _ => hzero h6⟩
        · cases h7
          exact ⟨_, rfl, hdone⟩
      obtain ⟨v, j, b, hv, hj, hp, rfl⟩ := put_some h5 rfl
      cases hv
      ev_at hj [T]
      subst hj
      exact ⟨b, _, _, _, _, _, rfl, ⟨ha.1.put (by omega) hp, ha.2.put hp hneg⟩, hdone'⟩)
  obtain ⟨hq, rfl⟩ := require_some h7
  have hno := hdone (Option.some.inj hq)
  refine ⟨fun σ hσ => ?_, a, _, _, _, _, _, _, _, ha.1, rfl⟩
  cases e : clause σ gs[g]
  · exact (hno σ ⟨hσ, e⟩).elim
  · rfl

/-- A clause that is replaced by one that is always true -/
theorem drop_some {es : List (List Int)} {j : Int} {b : Array Value} (h0 : 0 < n) (hs : InScope n es)
    (hp : Put (es.map ints).toArray j (ints [1, -1]) b) :
    ∃ es', Value.list b = cls es' ∧ InScope n es' ∧ ∀ σ, cnf σ es = true → cnf σ es' = true := by
  have key : ∀ x ∈ b.toList, ∃ d, x = ints d ∧ (d = [1, -1] ∨ d ∈ es) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp hx)
    have h := hp.2 (i : Int)
    rw [get_nat, Array.getElem?_eq_getElem hi] at h
    split at h
    · exact ⟨_, Option.some.inj h, .inl rfl⟩
    · obtain ⟨d, hd, e⟩ := get_cls_some (ds := es) (i := .int i) h.symm
      exact ⟨d, e, .inr hd⟩
  obtain ⟨es', e⟩ := exists_map (f := ints) fun x hx => (key x hx).imp fun d h => h.1
  have mem : ∀ d ∈ es', d = [1, -1] ∨ d ∈ es := by
    intro d hd
    obtain ⟨d', e', h⟩ := key (ints d) (by rw [e]; exact List.mem_map_of_mem hd)
    cases ints_inj e'; exact h
  refine ⟨es', ?_, fun d hd => ?_, fun σ hσ => cnf_iff.mpr fun d hd => ?_⟩
  · rw [cls, ← e]
  · rcases mem d hd with rfl | h
    · intro l hl; simp at hl; omega
    · exact hs d h
  · rcases mem d hd with rfl | h
    · cases e : σ 1 <;> simp [clause, lit, e]
    · exact cnf_iff.mp hσ d h

/-- Between two steps -/
def Fine (n : Nat) (ds es : List (List Int)) (a : Array Value) (t : Int) : Prop :=
  Before (t + 1) a ∧ InScope n es ∧ (Model ds → Model es)

theorem step_some {K z S : Value} {ds es : List (List Int)} {a : Array Value} {t : Int} {i : Nat} {s : Lemma'} (h0 : 0 < n)
    (hS : Op2.eval .get S (.int i) = some (lemmaValue s)) (hf : Fine n ds es a t)
    {w1 w2 w3 w4 w5 u1 u2 u3 u4 u5 u6 u7 : Value} {e' : Env}
    (h : stepBody.exec sat.derive.calls (E K z S n es a t [.int i, w1, w2, w3, w4, w5] [u1, u2, u3, u4, u5, u6, u7]) = some e') :
    ∃ es' a' t' w1 w2 w3 w4 w5 w6 u1 u2 u3 u4 u5 u6 u7, Fine n ds es' a' t' ∧
      e' = E K z S n es' a' t' [w1, w2, w3, w4, w5, w6] [u1, u2, u3, u4, u5, u6, u7] := by
  obtain ⟨hb, hs, hm⟩ := hf
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨e3, h3, h⟩ := seq_some h
  obtain ⟨e4, h4, h⟩ := seq_some h
  obtain ⟨e5, h5, h⟩ := seq_some h
  obtain ⟨e6, h6, h⟩ := seq_some h
  obtain ⟨e7, h7, h8⟩ := seq_some h
  obtain ⟨es, w1, rfl, hs, hm⟩ := loop_inv (n := s.drop.length)
    (fun _ e => ∃ es w1, e = E K z S n es a t [.int i, w1, w2, w3, w4, w5] [u1, u2, u3, u4, u5, u6, u7] ∧ InScope n es ∧ (Model ds → Model es))
    h1 (by ev [E, hS, lemmaValue]) ⟨es, w1, rfl, hs, hm⟩ (by
      rintro k e e' hk ⟨es, w1, rfl, hs, hm⟩ h
      obtain ⟨v, j, b, hv, hj, hp, rfl⟩ := put_some h rfl
      have hv : v = ints [1, -1] := by ev_at hv [E]; rw [← hv]; rfl
      subst hv
      obtain ⟨es', e, h1, h2⟩ := drop_some h0 hs hp
      rw [e]
      exact ⟨es', _, rfl, h1, fun h => (hm h).imp h2⟩)
  obtain ⟨x, hx, rfl⟩ := set_some h2
  ev_at hx [E, hS, lemmaValue]
  subst hx
  obtain ⟨x, hx, rfl⟩ := set_some h3
  ev_at hx [E, hS, lemmaValue]
  subst hx
  obtain ⟨hq, rfl⟩ := require_some h4
  rw [eval_call (run := cnf.inScope.call) rfl (vs := [.int n, ints s.clause]) rfl, inScope_run] at hq
  have hc := scopeB_iff.mp (Value.bool.inj (Option.some.inj hq))
  cases h5
  -- The clauses to check, and what they give
  obtain ⟨gs, rfl, hgs, hall⟩ : ∃ gs, e6 = E K z S n es a t [.int i, w1, ints s.clause, .int s.pivot, cls gs, w5] [u1, u2, u3, u4, u5, u6, u7] ∧
      InScope n gs ∧ ∀ σ, cnf σ es = true → (∀ g ∈ gs, clause σ g = true) → Model (es ++ [s.clause]) := by
    rcases ite_some h6 with ⟨h1, h⟩ | ⟨-, h⟩
    · ev_at h1 [E]
      obtain ⟨e1, h2, h⟩ := seq_some h
      obtain ⟨hq, rfl⟩ := require_some h2
      rw [eval_call (run := sat.contains.call) rfl (vs := [ints s.clause, .int s.pivot]) rfl, contains_run] at hq
      have hp := of_decide_eq_true (Value.bool.inj (Option.some.inj hq))
      obtain ⟨x, hx, rfl⟩ := set_some h
      rw [eval_call (run := sat.resolvents.call) rfl (vs := [cls es, ints s.clause, .int s.pivot]) rfl] at hx
      obtain ⟨gs, rfl, hgs, hr⟩ := resolvents_some hs hc hx
      refine ⟨gs, rfl, hgs, fun σ hσ hg => rat hp h1 hσ fun d hd a b => ?_⟩
      obtain ⟨g, hm, hg'⟩ := hr d hd a b
      exact hg' σ (hg g hm)
    · cases h
      refine ⟨[s.clause], rfl, fun c hc' => ?_, fun σ hσ hg => ⟨σ, cnf_push hσ (hg _ (by simp))⟩⟩
      cases List.mem_singleton.mp hc'; exact hc
  obtain ⟨a, t, w5, u1, u2, u3, u4, u5, u6, u7, rfl, hb, hg⟩ := loop_inv (n := gs.length)
    (fun j e => ∃ a t w5 u1 u2 u3 u4 u5 u6 u7, e = E K z S n es a t [.int i, w1, ints s.clause, .int s.pivot, cls gs, w5] [u1, u2, u3, u4, u5, u6, u7] ∧
      Before (t + 1) a ∧ ∀ σ, cnf σ es = true → ∀ k (h : k < gs.length), k < j → clause σ gs[k] = true)
    h7 ((eval_op1 rfl).trans (len_cls _)) ⟨a, t, w5, _, _, _, _, _, _, _, rfl, hb, fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩ (by
      rintro j e e' hj ⟨a, t, w5, u1, u2, u3, u4, u5, u6, u7, rfl, hb, hg⟩ h
      obtain ⟨hc, a', v1, v2, v3, v4, v5, v6, v7, hb, rfl⟩ := check_some hs hS hb hj hgs h
      refine ⟨a', _, _, _, _, _, _, _, _, _, rfl, hb, fun σ hσ k hk hkj => ?_⟩
      by_cases e : k = j
      · subst e; exact hc σ hσ
      · exact hg σ hσ k hk (by omega))
  obtain ⟨v, hv, rfl⟩ := push_some h8 rfl
  cases hv
  refine ⟨es ++ [s.clause], a, t, .int i, w1, ints s.clause, .int s.pivot, cls gs, w5, u1, u2, u3, u4, u5, u6, u7, ⟨hb, fun d hd => ?_, fun h => ?_⟩, ?_⟩
  rotate_left 2
  · have : Value.list ((es.map ints).toArray.push (ints s.clause)) = cls (es ++ [s.clause]) := by simp [cls]
    rw [this]; rfl
  · rcases List.mem_append.mp hd with hd | hd
    · exact hs d hd
    · cases List.mem_singleton.mp hd; exact hc
  · obtain ⟨σ, hσ⟩ := hm h
    refine hall σ hσ fun g hm => ?_
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
    exact hg σ hσ k hk hk

theorem scope_more {m : Nat} {cs : List (List Int)} (h : InScope m cs) (hn : m ≤ n) : InScope n cs :=
  fun c hc l hl => ⟨(h c hc l hl).1, Nat.le_trans (h c hc l hl).2 hn⟩

theorem derive_some {x : Value} {m : Nat} {size : Int} {ds : List (List Int)} {steps : List Lemma'} {v} (hd : InScope m ds)
    (h : sat.derive.call [.list #[x, cnfValue m ds], .int size, .list (steps.map lemmaValue).toArray] = some v) :
    ∃ (n : Nat) (es : List (List Int)), v = .list #[x, cnfValue n es] ∧ InScope n es ∧ (Model ds → Model es) := by
  let K : Value := .list #[x, cnfValue m ds]
  let S : Value := .list (steps.map lemmaValue).toArray
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨e3, h3, h⟩ := seq_some h
  obtain ⟨e4, h4, h⟩ := seq_some h
  obtain ⟨e5, h5, h6⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  obtain ⟨hq1, hq2⟩ := and_true hq
  ev_at hq1 []
  have hq2 := not_lt_some hq2 rfl rfl
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ size by omega)
  cases h2
  cases h3
  obtain ⟨y, hy, rfl⟩ := set_some h4
  have hy : y = .list (Array.replicate (2 * n + 1) (.int 0)) := by
    rw [eval_op2 (x := .int (2 * n + 1 : Nat)) (y := .int 0) (by ev [sat.derive]) rfl, op_fill] at hy
    exact (Option.some.inj hy).symm
  subst hy
  cases h5
  obtain ⟨es, a, t, w1, w2, w3, w4, w5, w6, u1, u2, u3, u4, u5, u6, u7, hf, rfl⟩ := loop_inv (n := steps.length)
    (fun _ e => ∃ es a t w1 w2 w3 w4 w5 w6 u1 u2 u3 u4 u5 u6 u7, Fine n ds es a t ∧
      e = E K (.int n) S n es a t [w1, w2, w3, w4, w5, w6] [u1, u2, u3, u4, u5, u6, u7])
    h6 (by ev []) ⟨ds, _, 0, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨fun j v h => ⟨_, (get_fill h).1, by omega⟩, scope_more hd (by omega), id⟩, rfl⟩ (by
      rintro i e e' hi ⟨es, a, t, w1, w2, w3, w4, w5, w6, u1, u2, u3, u4, u5, u6, u7, hf, rfl⟩ h
      have hS : Op2.eval .get S (.int i) = some (lemmaValue steps[i]) := get_map lemmaValue steps hi
      exact step_some (by omega) hS hf h)
  exact ⟨n, es, (Option.some.inj hr).symm, hf.2.1, hf.2.2⟩

end Cert.Sat
