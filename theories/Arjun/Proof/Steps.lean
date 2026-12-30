import Arjun.Proof.State
/-
The part of `reduce` that adds and drops clauses.
-/
namespace Cert.Arjun
open Cert Cert.Count Cert.Cnf Cert.Components

set_option linter.unusedSimpArgs false

variable {C : Calls}

/-- What is true of the clauses and variables between two operations. `N` is the count of the input. -/
structure Right (N n : Nat) (cs : List (List Int)) (bs : List Bool) (xs : List Nat) (k : Nat) : Prop where
  same : cs.length = bs.length
  nodup : xs.Nodup
  range : ∀ v ∈ xs, 1 ≤ v ∧ v ≤ n
  scope : ∀ c ∈ alive cs bs, ∀ l ∈ c, l.natAbs ∈ xs
  count : N = k * models xs (alive cs bs)

def tallies (cs : List (List Int)) (bs : List Bool) (l : Int) : Int := tally (alive cs bs) l

def State (N n : Nat) (cs : List (List Int)) (bs : List Bool) (xs : List Nat) (k : Nat) (e : Env) : Prop :=
  Regs n cs bs (tallies cs bs) xs k e ∧ Right N n cs bs xs k

/-- After some operations -/
def Done (N n : Nat) (e : Env) : Prop := ∃ cs bs xs k, State N n cs bs xs k e

theorem Right.nonzero {N n cs bs xs k} (w : Right N n cs bs xs k) {c l} (hc : c ∈ alive cs bs) (hl : l ∈ c) : l ≠ 0 := by
  have := w.range _ (w.scope c hc l hl); omega

section
variable {n : Nat} {cs : List (List Int)} {bs : List Bool} {T : Int → Int} {xs : List Nat} {k : Nat} {e e' : Env}

/-- Statements that change only what `no` says. -/
theorem Regs.check {s : Stmt} (r : Regs n cs bs T xs k e) (h : s.exec C e = some e')
    (ha : (s.keeps 4 && s.keeps 5 && s.keeps 6 && s.keeps 7 && s.keeps 10 && s.keeps 12) = true)
    {t x L c} (hs : Said n t x L c e') : Regs n cs bs T xs k e' := by
  obtain ⟨hl, hk⟩ := exec_keeps h
  simp only [Bool.and_eq_true] at ha
  obtain ⟨⟨⟨⟨⟨h4, h5⟩, h6⟩, h7⟩, h10⟩, h12⟩ := ha
  obtain ⟨h14, a, h13, hb, -⟩ := hs
  exact ⟨hl.trans r.len, (hk 4 h4).trans r.top, (hk 5 h5).trans r.cs, (hk 6 h6).trans r.live, by rw [hk 7 h7]; exact r.num,
    by rw [hk 10 h10]; exact r.used, (hk 12 h12).trans r.factor, a, t, h13, h14, hb⟩
end

/-- `w` is `x` or `-x`, the one that is not negative. -/
theorem abs_some {w x : Nat} {env env' : Env} {l : Int}
    (h : (Stmt.ite (.op2 .lt (.var x) (.const (.int 0))) (.set w noPath (.op2 .add (.const (.int 0)) (.op2 .mul (.const (.int (-1))) (.var x))))
      .skip).exec C env = some env') (hx : env[x]? = some (.int l)) (hw : env[w]? = some (.int l)) (hl : w < env.length) :
    env'[w]? = some (.int l.natAbs) := by
  rcases ite_some h with ⟨h1, h⟩ | ⟨h1, h⟩
  · ev_at h1 [hx]
    obtain ⟨v, hv, rfl⟩ := set_some h
    ev_at hv [hx]
    rw [List.getElem?_set_self hl, ← hv]
    congr 2; omega
  · ev_at h1 [hx]
    cases h
    rw [hw]; congr 2; omega

theorem eq_bool {a b : Expr} {env v} (h : (Expr.op2 .eq a b).eval C env = some v) : ∃ r, v = .bool r := by
  obtain ⟨x, y, -, -, h⟩ := op2_some h
  exact ⟨_, ((op_eq x y).symm.trans h |> Option.some.inj).symm⟩

theorem not_lt_false {a b : Expr} {env x y} (h : (Expr.op1 .not (.op2 .lt a b)).eval C env = some (.bool false))
    (ha : a.eval C env = some (.int x)) (hb : b.eval C env = some (.int y)) : x < y := by
  simpa [Expr.eval, ha, hb, Op1.eval, Op2.eval] using h

/-- A clause that all assignments satisfy that satisfy `L`: this is what a check shows. -/
theorem implied {L : List (List Int)} {c : List Int} (h : ∀ σ, ¬ Bad 0 L c σ) (hL : ∀ d ∈ L, ∀ l ∈ d, l ≠ 0) (σ : Assignment)
    (hσ : cnf σ L = true) : clause σ c = true := by
  cases e : clause σ c with
  | true => rfl
  | false =>
    refine (h σ ⟨fun d hd => ?_, fun l hl => ?_⟩).elim
    · obtain ⟨l, hl, e⟩ := clause_iff.mp (cnf_iff.mp hσ d hd)
      have := hL d hd l hl
      exact ⟨l, hl, value_iff.mpr ⟨e, this, by omega, this⟩⟩
    · apply Bool.eq_false_iff.mpr
      intro e'
      have h1 := (value_iff.mp e').1
      rw [not_clause e hl] at h1; cases h1

def stepValue (d : Int) (c hs : List Int) : Value := .list #[.int d, ints c, ints hs]

/-- Clause `c` counts as false, and `done` if that cannot be. -/
def Found (L : List (List Int)) (c : List Int) (e : Env) : Prop :=
  ∃ done, e[24]? = some (.bool done) ∧ (done = true → (∀ σ, ¬ Bad 0 L c σ) ∨ (0 : Int) ∈ c)

theorem step_some {N n : Nat} {cs bs xs k} {e e' : Env} {d : Int} {c hs : List Int} (h0 : State N n cs bs xs k e)
    (hi : (Expr.op2 .get (.op2 .get (.var 16) (.const (.int 1))) (.var 8)).eval C e = some (stepValue d c hs))
    (h : stepBody.exec C e = some e') : Done N n e' := by
  obtain ⟨r, w⟩ := h0
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨e3, h3, h⟩ := seq_some h
  obtain ⟨e4, h4, h⟩ := seq_some h
  obtain ⟨e5, h5, h⟩ := seq_some h
  obtain ⟨e6, h6, h⟩ := seq_some h
  obtain ⟨e7, h7, h⟩ := seq_some h
  obtain ⟨e8, h8, h9⟩ := seq_some h
  have r2 := (r.aside h1 rfl).aside h2 rfl
  have s1 : e1[22]? = some (stepValue d c hs) := by
    obtain ⟨v, hv, rfl⟩ := set_some h1
    rw [List.getElem?_set_self (by rw [r.len]; omega), ← hv, hi]
  have s2 : e2[22]? = some (stepValue d c hs) := ((exec_keeps h2).2 22 rfl).trans s1
  have c2 : e2[23]? = some (ints c) := by
    obtain ⟨v, hv, rfl⟩ := set_some h2
    ev_at hv [s1, stepValue]
    rw [List.getElem?_set_self (by rw [(exec_keeps h1).1, r.len]; omega), ← hv]
  have s3 : e3[22]? = some (stepValue d c hs) := ((exec_keeps h3).2 22 rfl).trans s2
  -- The clause to look at, and the ones it has to follow from.
  obtain ⟨c, bs1, c3, r3, hc⟩ : ∃ c' bs1, e3[23]? = some (ints c') ∧ Regs n cs bs1 (tallies cs bs) xs k e3 ∧
      ((0 ≤ d ∧ ∃ i : Nat, cs[i]? = some c' ∧ bs[i]? = some true ∧ bs1 = bs.set i false) ∨ (d < 0 ∧ bs1 = bs)) := by
    rcases ite_some h3 with ⟨hq, h3⟩ | ⟨hq, h3⟩
    · have hd := not_lt_some hq (y := 0) (x := d) (by ev [s2, stepValue]) rfl
      obtain ⟨a1, a, h3⟩ := seq_some h3
      obtain ⟨a2, b, h3⟩ := seq_some h3
      obtain ⟨v, hv, rfl⟩ := set_some a
      obtain ⟨hq, rfl⟩ := require_some b
      rw [eval_op2 ((eval_var _ _).trans r2.cs) (y := .int d) (by ev [s2, stepValue])] at hv
      obtain ⟨m, em, c', hm, rfl⟩ := cls_get hv
      cases em
      have ra := r2.set_other (s := 23) (v := ints c') (by omega)
      have sa : (e2.set 23 (ints c'))[22]? = some (stepValue m c hs) := by rw [List.getElem?_set_ne (by omega)]; exact s2
      rw [eval_op2 ((eval_var _ _).trans ra.live) (y := .int m) (by ev [sa, stepValue])] at hq
      obtain ⟨m', em, b, hb, eb⟩ := flag_get hq
      cases em; cases eb
      have := flag_some h3 ra.live (i := m) (b := false) (by ev [sa, stepValue]) rfl (List.getElem?_eq_some_iff.mp hb).1
      subst this
      refine ⟨c', _, ?_, ra.setLive _, .inl ⟨hd, m, hm, hb, rfl⟩⟩
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by rw [r2.len]; omega)]
    · have hd := not_lt_false hq (y := 0) (x := d) (by ev [s2, stepValue]) rfl
      cases h3
      exact ⟨c, bs, c2, r2, .inr ⟨hd, rfl⟩⟩
  let L := alive cs bs1
  have hsub : ∀ d ∈ L, d ∈ alive cs bs := by
    rcases hc with ⟨-, i, h1, h2, rfl⟩ | ⟨-, rfl⟩
    · exact fun d hd => (alive_drop h1 h2).mem_iff.mpr (List.mem_cons_of_mem _ hd)
    · exact fun d hd => hd
  have nz : ∀ d ∈ L, ∀ l ∈ d, l ≠ 0 := fun d hd l hl => w.nonzero (hsub d hd) hl
  -- The check
  obtain ⟨a, t, h13, h14, hbf⟩ := r3.no
  have w4 : Said n (t + 1) 0 L c e4 := Said.start h13 h14 hbf (by rw [r3.len]; omega) h4
  have r4 := r3.check h4 rfl w4
  have w5 := w4.keep h5 rfl rfl
  have r5 := r4.check h5 rfl w5
  have c5 : e5[23]? = some (ints c) := ((exec_keeps h5).2 23 rfl).trans (((exec_keeps h4).2 23 rfl).trans c3)
  have f5 : Found L c e5 := by
    obtain ⟨v, hv, rfl⟩ := set_some h5
    cases hv
    exact ⟨false, List.getElem?_set_self (by rw [r4.len]; omega), fun h => by cases h⟩
  have p6 := loop_keeps (n := c.length) (fun _ e => Said n (t + 1) 0 L c e ∧ Found L c e) h6
    (by rw [eval_op1 ((eval_var _ _).trans c5), len_ints]) (by rw [r5.len]; omega) ⟨w5, f5⟩ (by
      rintro j e e' hj hle hk h9 ⟨e0, ⟨hw, hf⟩, h0⟩ h
      have hw : Said n (t + 1) 0 L c e := by unfold Said; rw [h0 13 (by omega), h0 14 (by omega)]; exact hw
      obtain ⟨done, hd, hf⟩ := hf
      have hd := (h0 24 (by omega)).trans hd
      have h4' : e[4]? = some (.int n) := (hk 4 rfl).trans r5.top
      have item : (Expr.op2 .get (.var 23) (.var 9)).eval C e = some (.int c[j]) := by
        rw [eval_op2 ((eval_var _ _).trans ((hk 23 rfl).trans c5)) ((eval_var _ _).trans h9), get_ints hj]
      have neg : (Expr.op2 .add (.var 4) (.op2 .mul (.const (.int (-1))) (.op2 .get (.var 23) (.var 9)))).eval C e = some (.int (n + -c[j])) := by
        rw [eval_op2 ((eval_var _ _).trans h4') (eval_op2 (eval_const _ _) item), op_add]
        congr 2; omega
      obtain ⟨e1, h1, h2⟩ := seq_some h
      have hw1 := hw.keep h1 rfl rfl
      have hl1 := (exec_keeps h1).1
      refine ⟨hw1.put h2 (by rw [hl1, hle, r5.len]; omega) (m := c[j]) ?_ ?_, ?_⟩
      · have := (exec_keeps h1).2
        rw [eval_op2 ((eval_var _ _).trans ((this 4 rfl).trans h4')) (y := .int c[j]) ?_, op_add]
        rw [eval_op2 ((eval_var _ _).trans ((this 23 rfl).trans ((hk 23 rfl).trans c5))) ((eval_var _ _).trans ((this 9 rfl).trans h9)), get_ints hj]
      · exact fun _ σ hσ => hσ.2 _ (List.getElem_mem hj)
      · obtain ⟨v, hv, rfl⟩ := set_some h1
        have hvt := hv
        obtain ⟨x, y, hx, hy, hv⟩ := op2_some hv
        cases (eval_var e 24).symm.trans hx |>.symm.trans hd |> Option.some.inj
        obtain ⟨b, rfl⟩ := eq_bool hy
        cases hv
        refine ⟨done || b, ?_, fun h => ?_⟩
        · rw [(exec_keeps h2).2 24 rfl]; exact List.getElem?_set_self (by rw [hle, r5.len]; omega)
        · rcases (Bool.or_eq_true _ _).mp h with h | rfl
          · exact hf h
          · by_cases hz : c[j] = 0
            · exact .inr (hz ▸ List.getElem_mem hj)
            · refine .inl fun σ hσ => ?_
              have h1 := hw.get neg hy σ hσ
              have h2 := hσ.2 _ (List.getElem_mem hj)
              cases e : lit σ c[j]
              · rw [value_iff.mpr ⟨by rw [lit_neg hz, e]; rfl, by omega, by omega, by omega⟩] at h1; cases h1
              · rw [value_iff.mpr ⟨e, by omega, by omega, by omega⟩] at h2; cases h2)
  have r6 := r5.check h6 rfl p6.1
  have k46 : ∀ i, i = 22 ∨ i = 23 → e6[i]? = e3[i]? := by
    rintro i (rfl | rfl) <;> exact ((exec_keeps h6).2 _ rfl).trans (((exec_keeps h5).2 _ rfl).trans ((exec_keeps h4).2 _ rfl))
  have s6 := (k46 22 (.inl rfl)).trans s3
  have p7 := loop_keeps (n := hs.length) (fun _ e => Said n (t + 1) 0 L c e ∧ Found L c e) h7
    (by ev [s6, stepValue]) (by rw [r6.len]; omega) p6 (by
      rintro j e e' hj hle hk h25 ⟨e0, ⟨hw, hf⟩, h0⟩ h
      have hw : Said n (t + 1) 0 L c e := by unfold Said; rw [h0 13 (by omega), h0 14 (by omega)]; exact hw
      obtain ⟨done, hd, hf⟩ := hf
      have hd := (h0 24 (by omega)).trans hd
      have item : (Expr.op2 .get (.op2 .get (.var 22) (.const (.int 2))) (.var 25)).eval C e = some (.int hs[j]) := by
        ev [(hk 22 rfl).trans s6, stepValue, h25, get_ints hj]
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨e2, h2, h3⟩ := seq_some h
      obtain ⟨hq, rfl⟩ := require_some h1
      rw [eval_op2 ((eval_var _ _).trans ((hk 6 rfl).trans r6.live)) item] at hq
      obtain ⟨m, em, b, hb, eb⟩ := flag_get hq
      cases eb
      have hw2 := hw.keep h2 rfl rfl
      have k2 := exec_keeps h2
      obtain ⟨v, hv, rfl⟩ := set_some h2
      rw [eval_op2 ((eval_var _ _).trans ((hk 5 rfl).trans r6.cs)) item, em] at hv
      obtain ⟨m', em, d, hm, rfl⟩ := cls_get hv
      cases em
      have hmem : d ∈ L := mem_alive hm hb
      obtain ⟨hw3, done', hd', hf'⟩ := unit_some (by rw [k2.1, hle, r6.len]) h3 ((k2.2 4 rfl).trans ((hk 4 rfl).trans r6.top)) hw2
        (List.getElem?_set_self (by rw [hle, r6.len]; omega)) ((k2.2 24 rfl).trans hd) (fun σ hσ => hσ.1 d hmem)
      exact ⟨hw3, done', hd', fun h => (hf' h).elim hf .inl⟩)
  have r7 := r6.check h7 rfl p7.1
  obtain ⟨hq, rfl⟩ := require_some h8
  obtain ⟨done, hd, hf⟩ := p7.2
  rw [eval_var, hd] at hq
  cases hq
  have hf := hf rfl
  have s7 := ((exec_keeps h7).2 22 rfl).trans s6
  have c7 : e8[23]? = some (ints c) := ((exec_keeps h7).2 23 rfl).trans ((k46 23 (.inr rfl)).trans c3)
  have cl7 : (Expr.op1 .len (.var 23)).eval C e8 = some (.int c.length) := by rw [eval_op1 ((eval_var _ _).trans c7), len_ints]
  rcases ite_some h9 with ⟨hq, h9⟩ | ⟨hq, h9⟩
  · -- It goes.
    have hd := not_lt_some hq (y := 0) (x := d) (by ev [s7, stepValue]) rfl
    obtain ⟨-, i, hi1, hi2, rfl⟩ := hc.resolve_right (by omega)
    have pm := alive_drop hi1 hi2
    have hcm : c ∈ alive cs bs := mem_alive hi1 hi2
    have p := loop_keeps (n := c.length) (fun j e => Regs n cs (bs.set i false) (fun l => tallies cs bs l + -(c.take j).count l) xs k e) h9
      cl7 (by rw [r7.len]; omega) (r7.congr fun l => by simp) (by
        rintro j e e' hj hle hk h9 ⟨e0, hr, h0⟩ h
        have hr := hr.same (e' := e) (by rw [hle, r7.len, hr.len]) fun i hi => h0 i (by omega)
        have pl : (Expr.op2 .add (.var 4) (.op2 .get (.var 23) (.var 9))).eval C e = some (.int (n + c[j])) := by
          rw [eval_op2 ((eval_var _ _).trans hr.top) (eval_op2 ((eval_var _ _).trans ((hk 23 rfl).trans c7)) ((eval_var _ _).trans h9) |>.trans (get_ints hj)), op_add]
        refine (hr.addNum h pl (d := -1) (by ev [])).congr fun l => ?_
        rw [count_take hj]; split <;> omega)
    refine ⟨cs, _, xs, k, p.congr fun l => ?_, ?_⟩
    · rw [List.take_length]
      have := tally_perm pm l
      simp only [tallies, tally_cons] at this ⊢; omega
    · have hno := hf.resolve_right fun h => w.nonzero hcm h rfl
      refine ⟨by simpa using w.same, w.nodup, w.range, fun d hd => w.scope d (hsub d hd), w.count.trans ?_⟩
      congr 1
      refine models_same fun σ => ?_
      rw [cnf_perm pm]
      have : clause σ c = true ∨ cnf σ L = false := by
        cases e : cnf σ L
        · exact .inr rfl
        · exact .inl (implied hno nz σ e)
      show (clause σ c && cnf σ L) = cnf σ L
      rcases this with h | h <;> simp [h]
  · -- It comes.
    have hd := not_lt_false hq (y := 0) (x := d) (by ev [s7, stepValue]) rfl
    obtain ⟨-, rfl⟩ := hc.resolve_left (by omega)
    obtain ⟨e9, h9, h⟩ := seq_some h9
    obtain ⟨e10, h10, h11⟩ := seq_some h
    have p := loop_keeps (n := c.length) (fun j e => Regs n cs bs1 (fun l => tallies cs bs1 l + (c.take j).count l) xs k e ∧
        ∀ i (h : i < c.length), i < j → c[i].natAbs ∈ xs) h9
      cl7 (by rw [r7.len]; omega) ⟨r7.congr fun l => by simp, fun i _ h => absurd h (Nat.not_lt_zero i)⟩ (by
        rintro j e e' hj hle hk h9 ⟨e0, ⟨hr, hin⟩, h0⟩ h
        have hr := hr.same (e' := e) (by rw [hle, r7.len, hr.len]) fun i hi => h0 i (by omega)
        have c0 := (hk 23 rfl).trans c7
        obtain ⟨e1, h1, h⟩ := seq_some h
        obtain ⟨e2, h2, h⟩ := seq_some h
        obtain ⟨e3, h3, h4⟩ := seq_some h
        have hr2 := (hr.aside h1 rfl).aside h2 rfl
        have v1 : e1[11]? = some (.int c[j]) := by
          obtain ⟨v, hv, rfl⟩ := set_some h1
          rw [eval_op2 ((eval_var _ _).trans c0) ((eval_var _ _).trans h9), get_ints hj] at hv
          cases hv
          exact List.getElem?_set_self (by rw [hr.len]; omega)
        have v2 := abs_some h2 v1 v1 (by rw [(exec_keeps h1).1, hr.len]; omega)
        obtain ⟨hq, rfl⟩ := require_some h3
        obtain ⟨m, em, -, hm⟩ := hr2.getUsed hq ((eval_var _ _).trans v2)
        have hm := hm.mp rfl
        rw [← Int.ofNat.inj em] at hm
        have k2 (i) (h1' : i = 23 ∨ i = 9) : e3[i]? = e[i]? := by
          rcases h1' with rfl | rfl <;> exact ((exec_keeps h2).2 _ rfl).trans ((exec_keeps h1).2 _ rfl)
        have pl : (Expr.op2 .add (.var 4) (.op2 .get (.var 23) (.var 9))).eval C e3 = some (.int (n + c[j])) := by
          rw [eval_op2 ((eval_var _ _).trans hr2.top) (eval_op2 ((eval_var _ _).trans ((k2 23 (.inl rfl)).trans c0))
            ((eval_var _ _).trans ((k2 9 (.inr rfl)).trans h9)) |>.trans (get_ints hj)), op_add]
        refine ⟨(hr2.addNum h4 pl (d := 1) (by ev [])).congr fun l => ?_, fun i hi hij => ?_⟩
        · rw [count_take hj]; split <;> omega
        · by_cases e : i = j
          · subst e; exact hm
          · exact hin i hi (by omega))
    obtain ⟨r9, hin⟩ := p
    have hin : ∀ l ∈ c, l.natAbs ∈ xs := fun l hl => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl; exact hin i hi hi
    have c9 : e9[23]? = some (ints c) := ((exec_keeps h9).2 23 rfl).trans c7
    have r11 := (r9.pushCs ((eval_var _ _).trans c9) h10).pushLive h11
    have ha := alive_push c w.same
    refine ⟨_, _, xs, k, r11.congr fun l => ?_, ?_⟩
    · simp only [tallies, ha, tally_append, tally_cons, tally_nil, List.take_length]; omega
    · have hno := hf.resolve_right fun h => by have := w.range _ (hin 0 h); omega
      refine ⟨by simp [w.same], w.nodup, w.range, fun d hd => ?_, w.count.trans ?_⟩
      · rw [ha] at hd
        rcases List.mem_append.mp hd with hd | hd
        · exact w.scope d hd
        · cases List.mem_singleton.mp hd; exact hin
      · congr 1
        refine models_same fun σ => ?_
        rw [ha, cnf, cnf, List.all_append]
        have : clause σ c = true ∨ cnf σ L = false := by
          cases e : cnf σ L
          · exact .inr rfl
          · exact .inl (implied hno nz σ e)
        have h' : (alive cs bs1).all (clause σ) = cnf σ L := rfl
        rw [h']
        rcases this with h | h <;> simp [h]

end Cert.Arjun
