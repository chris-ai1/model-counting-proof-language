import Arjun.Proof.Vars
/-
The part of `reduce` that removes a variable that the others define.
-/
namespace Cert.Arjun
open Cert Cert.Count Cert.Cnf Cert.Components

set_option linter.unusedSimpArgs false

variable {C : Calls}

def elimBody : Stmt := (roundBody.nth 3).round

def elimValue (x : Int) (yes no into : List Int) (proof : List (List Int × List Int)) : Value :=
  .list #[.int x, ints yes, ints no, ints into, .list (proof.map rupValue).toArray]

/-! The others define it -/

/-- All clauses are true, even where the literals on `x` count as false. -/
def Sat (x : Int) (L : List (List Int)) (σ : Assignment) : Prop := ∀ d ∈ L, ∃ l ∈ d, value x σ l = true

theorem proof_some {n : Nat} {cs bs T xs k} {e e' : Env} {x : Int} {yes no into proof}
    (r : Regs n cs bs T xs k e) (hx : e[17]? = some (.int x)) (hg : e[28]? = some (elimValue x yes no into proof))
    (h29 : e[29]? = some (cls [])) (h30 : e[30]? = some (.bool false))
    (h : (elimBody.nth 5).exec C e = some e') :
    Regs n cs bs T xs k e' ∧ ∃ only, e'[30]? = some (.bool only) ∧ (only = true → ∀ σ, ¬ Sat x (alive cs bs) σ) := by
  let L := alive cs bs
  let I : Env → Prop := fun e => Regs n cs bs T xs k e ∧ ∃ more only, e[29]? = some (cls more) ∧ e[30]? = some (.bool only) ∧
    (∀ c ∈ more, ∀ σ, Sat x L σ → ∃ l ∈ c, value x σ l = true) ∧ (only = true → [] ∈ more)
  have p : I e' := loop_keeps (n := proof.length) (fun _ => I) h (by ev [hg, elimValue]) (by rw [r.len]; omega)
    ⟨r, [], false, h29, h30, by simp, fun h => by cases h⟩ (by
      rintro j e e' hj hle hk h31 ⟨e0, ⟨hr, more, only, hm, ho, hmore, honly⟩, h0⟩ h
      have hr := hr.same (e' := e) (by rw [hle, r.len, hr.len]) fun i hi => h0 i (by omega)
      have hm := (h0 29 (by omega)).trans hm
      have ho := (h0 30 (by omega)).trans ho
      have hx := (hk 17 rfl).trans hx
      have hg := (hk 28 rfl).trans hg
      let c := proof[j].1
      let hs := proof[j].2
      have item : (Expr.op2 .get (.op2 .get (.var 28) (.const (.int 4))) (.var 31)).eval C e = some (rupValue proof[j]) := by
        rw [eval_op2 (x := .list (proof.map rupValue).toArray) (y := .int j) (by ev [hg, elimValue]) ((eval_var _ _).trans h31)]
        exact get_map rupValue proof hj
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
      have r1 := hr.aside h1 rfl
      have r2 := r1.aside h2 rfl
      have c1 : e1[23]? = some (ints c) := set_get h1 (by rw [eval_op2 item (eval_const _ _)]; rfl) (by rw [hr.len]; omega)
      have hs2 : e2[32]? = some (ints hs) := by
        refine set_get h2 ?_ (by rw [r1.len]; omega)
        have : (Expr.op2 .get (.op2 .get (.var 28) (.const (.int 4))) (.var 31)).eval C e1 = some (rupValue proof[j]) := by
          rw [← item]; simp only [Expr.eval, (exec_keeps h1).2 28 rfl, (exec_keeps h1).2 31 rfl]
        rw [eval_op2 this (eval_const _ _)]; rfl
      have c2 := ((exec_keeps h2).2 23 rfl).trans c1
      have x2 := ((exec_keeps h2).2 17 rfl).trans (((exec_keeps h1).2 17 rfl).trans hx)
      obtain ⟨a, t, h13, h14, hbf⟩ := r2.no
      have w3 : Said n (t + 1) x L c e3 := Said.start h13 h14 hbf (by rw [r2.len]; omega) h3
      have r3 := r2.check h3 rfl w3
      have x3 := ((exec_keeps h3).2 17 rfl).trans x2
      have w4 := w3.put h4 (by rw [r3.len]; omega) (m := x) (by ev [r3.top, x3]) (fun _ σ _ => by simp [value, litNot])
      have r4 := r3.check h4 rfl w4
      have x4 := ((exec_keeps h4).2 17 rfl).trans x3
      have w5 := w4.put h5 (by rw [r4.len]; omega) (m := -x) (by ev [r4.top, x4]) (fun _ σ _ => by simp [value, litNot])
      have r5 := r4.check h5 rfl w5
      have c5 : e5[23]? = some (ints c) := by
        rw [(exec_keeps h5).2 23 rfl, (exec_keeps h4).2 23 rfl, (exec_keeps h3).2 23 rfl]; exact c2
      have w6 := loop_keeps (n := c.length) (fun _ e => Said n (t + 1) x L c e) h6
        (by rw [eval_op1 ((eval_var _ _).trans c5), len_ints]) (by rw [r5.len]; omega) w5 (by
          rintro i e e' hi hle hk h9 ⟨e0, hw, h0⟩ h
          have hw : Said n (t + 1) x L c e := by unfold Said; rw [h0 13 (by omega), h0 14 (by omega)]; exact hw
          refine hw.put h (by rw [hle, r5.len]; omega) (m := c[i]) ?_ fun _ σ hσ => hσ.2 _ (List.getElem_mem hi)
          rw [eval_op2 ((eval_var _ _).trans ((hk 4 rfl).trans r5.top)) (eval_op2 ((eval_var _ _).trans ((hk 23 rfl).trans c5))
            ((eval_var _ _).trans h9) |>.trans (get_ints hi)), op_add])
      have r6 := r5.check h6 rfl w6
      have w7 := w6.keep h7 rfl rfl
      have r7 := r6.check h7 rfl w7
      have d7 : e7[24]? = some (.bool false) := set_get h7 rfl (by rw [r6.len]; omega)
      have hs7 : e7[32]? = some (ints hs) := by
        rw [(exec_keeps h7).2 32 rfl, (exec_keeps h6).2 32 rfl, (exec_keeps h5).2 32 rfl, (exec_keeps h4).2 32 rfl, (exec_keeps h3).2 32 rfl]
        exact hs2
      have m7 : e7[29]? = some (cls more) := by
        rw [(exec_keeps h7).2 29 rfl, (exec_keeps h6).2 29 rfl, (exec_keeps h5).2 29 rfl, (exec_keeps h4).2 29 rfl, (exec_keeps h3).2 29 rfl,
          (exec_keeps h2).2 29 rfl, (exec_keeps h1).2 29 rfl]; exact hm
      have p8 := loop_keeps (n := hs.length) (fun _ e => Said n (t + 1) x L c e ∧
          ∃ done, e[24]? = some (.bool done) ∧ (done = true → ∀ σ, ¬ Bad x L c σ)) h8
        (by rw [eval_op1 ((eval_var _ _).trans hs7), len_ints]) (by rw [r7.len]; omega) ⟨w7, false, d7, fun h => by cases h⟩ (by
          rintro i e e' hi hle hk h25 ⟨e0, ⟨hw, done, hd, hf⟩, h0⟩ h
          have hw : Said n (t + 1) x L c e := by unfold Said; rw [h0 13 (by omega), h0 14 (by omega)]; exact hw
          have hd := (h0 24 (by omega)).trans hd
          have hcs := (hk 5 rfl).trans r7.cs
          have hmo := (hk 29 rfl).trans m7
          have ihs : (Expr.op2 .get (.var 32) (.var 25)).eval C e = some (.int hs[i]) := by
            rw [eval_op2 ((eval_var _ _).trans ((hk 32 rfl).trans hs7)) ((eval_var _ _).trans h25), get_ints hi]
          obtain ⟨e1, h1, h2⟩ := seq_some h
          have hw1 := hw.keep h1 rfl rfl
          have k1 := exec_keeps h1
          obtain ⟨d, hd26, hd'⟩ : ∃ d, e1[26]? = some (ints d) ∧ ∀ σ, Sat x L σ → ∃ l ∈ d, value x σ l = true := by
            rcases ite_some h1 with ⟨-, h1⟩ | ⟨-, h1⟩
            · obtain ⟨e2, a, b⟩ := seq_some h1
              obtain ⟨hq, rfl⟩ := require_some a
              rw [eval_op2 ((eval_var _ _).trans ((hk 6 rfl).trans r7.live)) ihs] at hq
              obtain ⟨m, em, b', hb, eb⟩ := flag_get hq
              cases eb
              obtain ⟨v, hv, rfl⟩ := set_some b
              rw [eval_op2 ((eval_var _ _).trans hcs) ihs, em] at hv
              obtain ⟨m', em, d, hm, rfl⟩ := cls_get hv
              cases em
              exact ⟨d, List.getElem?_set_self (by rw [hle, r7.len]; omega), fun σ hσ => hσ d (mem_alive hm hb)⟩
            · obtain ⟨v, hv, rfl⟩ := set_some h1
              obtain ⟨y, z, hy, -, hv⟩ := op2_some hv
              cases (eval_var e 29).symm.trans hy |>.symm.trans hmo |> Option.some.inj
              obtain ⟨d, hd, rfl⟩ := get_cls_some hv
              exact ⟨d, List.getElem?_set_self (by rw [hle, r7.len]; omega), hmore d hd⟩
          obtain ⟨hw2, done', hd2, hf2⟩ := unit_some (by rw [k1.1, hle, r7.len]) h2 ((k1.2 4 rfl).trans ((hk 4 rfl).trans r7.top)) hw1
            hd26 ((k1.2 24 rfl).trans hd) (fun σ hσ => hd' σ hσ.1)
          exact ⟨hw2, done', hd2, fun h => (hf2 h).elim hf id⟩)
      have r8 := r7.check h8 rfl p8.1
      obtain ⟨hq, rfl⟩ := require_some h9
      obtain ⟨done, hd, hf⟩ := p8.2
      rw [eval_var, hd] at hq
      cases hq
      have hf := hf rfl
      have c8 : e9[23]? = some (ints c) := by
        rw [(exec_keeps h8).2 23 rfl, (exec_keeps h7).2 23 rfl, (exec_keeps h6).2 23 rfl]; exact c5
      have m8 := ((exec_keeps h8).2 29 rfl).trans m7
      have r10 := r8.aside h10 rfl
      have r11 := r10.aside h11 rfl
      have m10 : e10[29]? = some (cls (more ++ [c])) := by
        obtain ⟨v, hv, rfl⟩ := push_some h10 m8
        cases (eval_var _ _).symm.trans hv |>.symm.trans c8 |> Option.some.inj
        rw [List.getElem?_set_self (by rw [r8.len]; omega)]; simp [cls]
      have o10 : e10[30]? = some (.bool only) := by
        rw [(exec_keeps h10).2 30 rfl, (exec_keeps h8).2 30 rfl, (exec_keeps h7).2 30 rfl, (exec_keeps h6).2 30 rfl, (exec_keeps h5).2 30 rfl,
          (exec_keeps h4).2 30 rfl, (exec_keeps h3).2 30 rfl, (exec_keeps h2).2 30 rfl, (exec_keeps h1).2 30 rfl]; exact ho
      have c10 := ((exec_keeps h10).2 23 rfl).trans c8
      refine ⟨r11, more ++ [c], only || decide ((c.length : Int) = 0), ((exec_keeps h11).2 29 rfl).trans m10,
        set_get h11 (by ev [o10, c10]) (by rw [r10.len]; omega), fun d hd σ hσ => ?_, fun h => ?_⟩
      · rcases List.mem_append.mp hd with hd | hd
        · exact hmore d hd σ hσ
        · cases List.mem_singleton.mp hd
          apply Classical.byContradiction
          intro hn
          refine hf σ ⟨hσ, fun l hl => Bool.eq_false_iff.mpr fun e => hn ⟨l, hl, e⟩⟩
      · rcases (Bool.or_eq_true _ _).mp h with h | h
        · exact List.mem_append_left _ (honly h)
        · have : c = [] := List.eq_nil_of_length_eq_zero (Int.ofNat.inj (of_decide_eq_true h))
          rw [this]; simp)
  obtain ⟨hr, more, only, -, ho, hmore, honly⟩ := p
  refine ⟨hr, only, ho, fun h σ hσ => ?_⟩
  obtain ⟨l, hl, -⟩ := hmore [] (honly h) σ hσ
  cases hl

/-! Its clauses go -/

/-- The loop over `yes` (`f` is 1) or `no` (2). `q` gives the literal that must not be there, `p` the place of the one that must. -/
def goLoop (f : Int) (v : Nat) (q p : Expr) : Stmt :=
  let i : Expr := .op2 .get (.op2 .get (.var 28) (.const (.int f))) (.var v)
  let c : Expr := .op2 .add (.var 4) (.op2 .get (.var 23) (.var 9))
  .loop v (.op1 .len (.op2 .get (.var 28) (.const (.int f)))) (.seq (.require (.op2 .get (.var 6) i))
    (.seq (.set 6 (.op2 .push (.const (.list #[])) i) (.const (.bool false))) (.seq (.set 23 noPath (.op2 .get (.var 5) i))
    (.seq (.set 34 noPath (.op2 .get (.var 7) p)) (.seq (.loop 9 (.op1 .len (.var 23)) (.seq
      (.require (.op1 .not (.op2 .eq (.op2 .get (.var 23) (.var 9)) q)))
      (.set 7 (.op2 .push (.const (.list #[])) c) (.op2 .add (.op2 .get (.var 7) c) (.op2 .mul (.const (.int (-1))) (.const (.int 1)))))))
    (.require (.op2 .lt (.op2 .get (.var 7) p) (.var 34))))))))

/-- `Y` are the clauses with the numbers `is`. -/
def At (cs : List (List Int)) (is : List Int) (Y : List (List Int)) : Prop :=
  ∀ c ∈ Y, ∃ a, ∃ (h : a < is.length), ∃ m : Nat, is[a] = m ∧ cs[m]? = some c

theorem go_some {n : Nat} {cs bs xs k} {e e' : Env} {f : Int} {v : Nat} {q p : Expr} {y : Int} {is : List Int} {x : Int}
    (hv : v = 33 ∨ v = 35) (r : Regs n cs bs (tallies cs bs) xs k e) (hx : e[17]? = some (.int x))
    (hi : (Expr.op2 .get (.var 28) (.const (.int f))).eval C e = some (ints is))
    (hq : ∀ e : Env, e[17]? = some (.int x) → q.eval C e = some (.int (-y)))
    (hp : ∀ e : Env, e[4]? = some (.int n) → e[17]? = some (.int x) → p.eval C e = some (.int (n + y)))
    (h : (goLoop f v q p).exec C e = some e') :
    ∃ bs' Y, bs'.length = bs.length ∧ Regs n cs bs' (tallies cs bs') xs k e' ∧ (alive cs bs).Perm (Y ++ alive cs bs') ∧
      (∀ c ∈ Y, y ∈ c ∧ -y ∉ c) ∧ At cs is Y := by
  have hs : v < 40 ∧ v ≠ 4 ∧ v ≠ 5 ∧ v ≠ 6 ∧ v ≠ 7 ∧ v ≠ 9 ∧ v ≠ 10 ∧ v ≠ 12 ∧ v ≠ 13 ∧ v ≠ 14 ∧ v ≠ 17 ∧ v ≠ 23 ∧ v ≠ 28 ∧ v ≠ 34 := by omega
  have ks {i} (hi : i = 4 ∨ i = 5 ∨ i = 17 ∨ i = 28 ∨ i = 10 ∨ i = 12) : (goLoop f v q p).keeps i = true := by
    rcases hv with rfl | rfl <;> rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  refine loop_keeps (n := is.length) (fun j e => ∃ bs' Y, bs'.length = bs.length ∧ Regs n cs bs' (tallies cs bs') xs k e ∧
      (alive cs bs).Perm (Y ++ alive cs bs') ∧ (∀ c ∈ Y, y ∈ c ∧ -y ∉ c) ∧ At cs is Y) h (by rw [eval_op1 hi, len_ints]) (by rw [r.len]; omega)
    ⟨bs, [], rfl, r, .refl _, by simp, fun c h => by cases h⟩ ?_
  rintro j e1 e' hj hle hk hvj ⟨e0, ⟨bs', Y, hlen, hr, hperm, hY, hat⟩, h0⟩ h
  have hr := hr.same (e' := e1) (by rw [hle, r.len, hr.len]) fun i hi => h0 i (by omega)
  have hx := (hk 17 (ks (by simp))).trans hx
  have hi : (Expr.op2 .get (.var 28) (.const (.int f))).eval C e1 = some (ints is) := by
    rw [← hi]; simp only [Expr.eval, hk 28 (ks (by simp))]
  have item : (Expr.op2 .get (.op2 .get (.var 28) (.const (.int f))) (.var v)).eval C e1 = some (.int is[j]) := by
    rw [eval_op2 hi ((eval_var _ _).trans hvj), get_ints hj]
  obtain ⟨e2, h1, h⟩ := seq_some h
  obtain ⟨e3, h2, h⟩ := seq_some h
  obtain ⟨e4, h3, h⟩ := seq_some h
  obtain ⟨e5, h4, h⟩ := seq_some h
  obtain ⟨e6, h5, h6⟩ := seq_some h
  obtain ⟨hq1, rfl⟩ := require_some h1
  rw [eval_op2 ((eval_var _ _).trans hr.live) item] at hq1
  obtain ⟨m, em, b, hb, eb⟩ := flag_get hq1
  cases eb
  rw [em] at item
  have h2k := exec_keeps h2
  have := flag_some h2 hr.live item rfl (List.getElem?_eq_some_iff.mp hb).1
  have r3 : Regs n cs (bs'.set m false) (tallies cs bs') xs k e3 := by rw [this]; exact hr.setLive _
  have item3 : (Expr.op2 .get (.op2 .get (.var 28) (.const (.int f))) (.var v)).eval C e3 = some (.int m) := by
    rw [← item]; simp only [Expr.eval, h2k.2 28 rfl, h2k.2 v (by rcases hv with rfl | rfl <;> rfl)]
  have x3 := (h2k.2 17 rfl).trans hx
  have r4 := r3.aside h3 rfl
  obtain ⟨c, hc, c4⟩ : ∃ c, cs[m]? = some c ∧ e4[23]? = some (ints c) := by
    obtain ⟨u, hu, rfl⟩ := set_some h3
    rw [eval_op2 ((eval_var _ _).trans r3.cs) item3] at hu
    obtain ⟨m', em, c, hm, rfl⟩ := cls_get hu
    cases em
    exact ⟨c, hm, List.getElem?_set_self (by rw [r3.len]; omega)⟩
  have x4 := ((exec_keeps h3).2 17 rfl).trans x3
  have r5 := r4.aside h4 rfl
  have b5 : e5[34]? = some (.int (tallies cs bs' y)) := by
    obtain ⟨u, hu, rfl⟩ := set_some h4
    have := r4.getNum hu (hp _ r4.top x4)
    rw [List.getElem?_set_self (by rw [r4.len]; omega), this.2]
  have x5 := ((exec_keeps h4).2 17 rfl).trans x4
  have c5 := ((exec_keeps h4).2 23 rfl).trans c4
  have p6 := loop_keeps (n := c.length) (fun j e => Regs n cs (bs'.set m false) (fun l => tallies cs bs' l + -(c.take j).count l) xs k e ∧
      ∀ i (h : i < c.length), i < j → c[i] ≠ -y) h5
    (by rw [eval_op1 ((eval_var _ _).trans c5), len_ints]) (by rw [r5.len]; omega)
    ⟨r5.congr fun l => by simp, fun i _ h => absurd h (Nat.not_lt_zero i)⟩ (by
      rintro i e e' hi hle hk h9 ⟨e0, ⟨hr, hn⟩, h0⟩ h
      have hr := hr.same (e' := e) (by rw [hle, r5.len, hr.len]) fun i hi => h0 i (by omega)
      have it : (Expr.op2 .get (.var 23) (.var 9)).eval C e = some (.int c[i]) := by
        rw [eval_op2 ((eval_var _ _).trans ((hk 23 rfl).trans c5)) ((eval_var _ _).trans h9), get_ints hi]
      obtain ⟨e1, h1, h2⟩ := seq_some h
      obtain ⟨hq', rfl⟩ := require_some h1
      have hne := (eval_op2 it (hq _ ((hk 17 rfl).trans x5))).symm.trans (not_true hq')
      rw [op_eq] at hne
      have hne : c[i] ≠ -y := by simpa using hne
      refine ⟨(hr.addNum h2 ((eval_op2 ((eval_var _ _).trans hr.top) it).trans (op_add _ _)) (d := -1) (by ev [])).congr fun l => ?_,
        fun i' hi' hij => ?_⟩
      · rw [count_take hi]; split <;> omega
      · by_cases e : i' = i
        · subst e; exact hne
        · exact hn i' hi' (by omega))
  obtain ⟨r6, hn⟩ := p6
  have x6 := ((exec_keeps h5).2 17 rfl).trans x5
  obtain ⟨hlt, rfl⟩ := require_some h6
  obtain ⟨a, b, ha, hb', hlt⟩ := lt_eval hlt
  have ha := (r6.getNum ha (hp _ r6.top x6)).2
  cases ha
  cases (eval_var _ _).symm.trans hb' |>.symm.trans (((exec_keeps h5).2 34 rfl).trans b5) |> Option.some.inj
  have hlt := hlt.mp rfl
  rw [List.take_length] at hlt
  have pm := alive_drop hc hb
  refine ⟨_, c :: Y, by simp [hlen], r6.congr fun l => ?_, ?_, fun d hd => ?_, fun d hd => ?_⟩
  · rw [List.take_length]
    have := tally_perm pm l
    simp only [tallies, tally_cons] at this ⊢; omega
  · exact hperm.trans ((pm.append_left Y).trans List.perm_middle)
  · rcases List.mem_cons.mp hd with rfl | hd
    · refine ⟨List.count_pos_iff.mp (by omega), fun h => ?_⟩
      obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
      exact hn i hi hi e
    · exact hY d hd
  · rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨j, hj, m, by simpa using em, hc⟩
    · exact hat d hd

/-! All resolvents are there -/

/-- One of the two clauses is true because of a literal that is not on `x`. -/
def Res (x : Int) (R : List (List Int)) (a b : List Int) : Prop :=
  ∀ σ, cnf σ R = true → (∃ l ∈ a, l ≠ x ∧ lit σ l = true) ∨ ∃ l ∈ b, l ≠ -x ∧ lit σ l = true

def without (x : Int) (c : List Int) : List Int := c.filter fun l => !decide (l = x)

theorem mem_without {x l : Int} {c : List Int} : l ∈ without x c ↔ l ∈ c ∧ l ≠ x := by simp [without]

theorem res_of {x : Int} {R : List (List Int)} {a b : List Int} (hR : ∀ d ∈ R, ∀ l ∈ d, l ≠ 0)
    (h : ∀ σ, ¬ Bad 0 R (without x a ++ without (-x) b) σ) : Res x R a b := by
  intro σ hσ
  obtain ⟨l, hl, e⟩ := clause_iff.mp (implied h hR σ hσ)
  rcases List.mem_append.mp hl with hl | hl
  · exact .inl ⟨l, (mem_without.mp hl).1, (mem_without.mp hl).2, e⟩
  · exact .inr ⟨l, (mem_without.mp hl).1, (mem_without.mp hl).2, e⟩

def resBody : Stmt := (elimBody.nth 11).round.round

theorem one_res {n : Nat} {cs bs T xs k} {e e' : Env} {x : Int} {yes no into proof} {i j : Nat}
    (r : Regs n cs bs T xs k e) (hx : e[17]? = some (.int x)) (hg : e[28]? = some (elimValue x yes no into proof))
    (h33 : e[33]? = some (.int i)) (h35 : e[35]? = some (.int j)) (hi : i < yes.length) (hj : j < no.length)
    (hR : ∀ d ∈ alive cs bs, ∀ l ∈ d, l ≠ 0) (h : resBody.exec C e = some e') :
    Regs n cs bs T xs k e' ∧ ∃ (a b : Nat) (A B : List Int), yes[i] = a ∧ no[j] = b ∧ cs[a]? = some A ∧ cs[b]? = some B ∧
      ((∀ l ∈ B, l ≠ 0) → Res x (alive cs bs) A B) := by
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨e3, h3, h⟩ := seq_some h
  obtain ⟨e4, h4, h⟩ := seq_some h
  obtain ⟨e5, h5, h⟩ := seq_some h
  obtain ⟨e6, h6, h7⟩ := seq_some h
  obtain ⟨a, A, ha, hA⟩ : ∃ (a : Nat) (A : List Int), yes[i] = a ∧ cs[a]? = some A := by
    obtain ⟨v, hv, -⟩ := set_some h2
    rw [eval_op2 ((eval_var _ _).trans (((exec_keeps h1).2 5 rfl).trans r.cs)) (y := .int yes[i]) (by
      ev [(exec_keeps h1).2 28 rfl, (exec_keeps h1).2 33 rfl, hg, h33, elimValue, get_ints hi])] at hv
    obtain ⟨a, ea, A, hA, -⟩ := cls_get hv
    exact ⟨a, A, by simpa using ea, hA⟩
  obtain ⟨b, B, hb, hB⟩ : ∃ (b : Nat) (B : List Int), no[j] = b ∧ cs[b]? = some B := by
    obtain ⟨v, hv, -⟩ := set_some h4
    have k (i) (h : i = 5 ∨ i = 28 ∨ i = 35) : e3[i]? = e[i]? := by
      rcases h with rfl | rfl | rfl <;> exact ((exec_keeps h3).2 _ rfl).trans (((exec_keeps h2).2 _ rfl).trans ((exec_keeps h1).2 _ rfl))
    rw [eval_op2 ((eval_var _ _).trans ((k 5 (by simp)).trans r.cs)) (y := .int no[j]) (by
      ev [k 28 (by simp), k 35 (by simp), hg, h35, elimValue, get_ints hj])] at hv
    obtain ⟨b, eb, B, hB, -⟩ := cls_get hv
    exact ⟨b, B, by simpa using eb, hB⟩
  let R := alive cs bs
  let c := without x A ++ without (-x) B
  obtain ⟨u, t, h13, h14, hbf⟩ := r.no
  have w1 : Said n (t + 1) 0 R c e1 := Said.start h13 h14 hbf (by rw [r.len]; omega) h1
  have r1 := r.check h1 rfl w1
  have w2 := w1.keep h2 rfl rfl
  have r2 := r1.check h2 rfl w2
  have c2 : e2[23]? = some (ints A) := by
    refine set_get h2 ?_ (by rw [r1.len]; omega)
    rw [eval_op2 ((eval_var _ _).trans r1.cs) (y := .int a) (by
      ev [(exec_keeps h1).2 28 rfl, (exec_keeps h1).2 33 rfl, hg, h33, elimValue, get_ints hi, ha])]
    obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.mp hA
    rw [get_cls hl, e]
  have x2 := ((exec_keeps h2).2 17 rfl).trans (((exec_keeps h1).2 17 rfl).trans hx)
  have w3 := loop_keeps (n := A.length) (fun _ e => Said n (t + 1) 0 R c e) h3
    (by rw [eval_op1 ((eval_var _ _).trans c2), len_ints]) (by rw [r2.len]; omega) w2 (by
      rintro i e e' hi hle hk h9 ⟨e0, hw, h0⟩ h
      have hw : Said n (t + 1) 0 R c e := by unfold Said; rw [h0 13 (by omega), h0 14 (by omega)]; exact hw
      have it : (Expr.op2 .get (.var 23) (.var 9)).eval C e = some (.int A[i]) := by
        rw [eval_op2 ((eval_var _ _).trans ((hk 23 rfl).trans c2)) ((eval_var _ _).trans h9), get_ints hi]
      rcases ite_some h with ⟨hq, h⟩ | ⟨-, h⟩
      · have hne := (eval_op2 it ((eval_var _ _).trans ((hk 17 rfl).trans x2))).symm.trans (not_true hq)
        rw [op_eq] at hne
        have hne : A[i] ≠ x := by simpa using hne
        exact hw.put h (by rw [hle, r2.len]; omega) ((eval_op2 ((eval_var _ _).trans ((hk 4 rfl).trans r2.top)) it).trans (op_add _ _))
          fun _ σ hσ => hσ.2 _ (List.mem_append_left _ (mem_without.mpr ⟨List.getElem_mem hi, hne⟩))
      · cases h; exact hw)
  have r3 := r2.check h3 rfl w3
  have w4 := w3.keep h4 rfl rfl
  have r4 := r3.check h4 rfl w4
  have k3 : ∀ i, i = 17 ∨ i = 28 ∨ i = 33 ∨ i = 35 → e3[i]? = e[i]? := by
    rintro i (rfl | rfl | rfl | rfl) <;>
      exact ((exec_keeps h3).2 _ rfl).trans (((exec_keeps h2).2 _ rfl).trans ((exec_keeps h1).2 _ rfl))
  have c4 : e4[23]? = some (ints B) := by
    refine set_get h4 ?_ (by rw [r3.len]; omega)
    rw [eval_op2 ((eval_var _ _).trans r3.cs) (y := .int b) (by
      ev [k3 28 (by simp), k3 35 (by simp), hg, h35, elimValue, get_ints hj, hb])]
    obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.mp hB
    rw [get_cls hl, e]
  have w5 := w4.keep h5 rfl rfl
  have r5 := r4.check h5 rfl w5
  have d5 : e5[24]? = some (.bool false) := set_get h5 rfl (by rw [r4.len]; omega)
  have c5 := ((exec_keeps h5).2 23 rfl).trans c4
  have x5 : e5[17]? = some (.int x) := by
    rw [(exec_keeps h5).2 17 rfl, (exec_keeps h4).2 17 rfl, k3 17 (by simp)]; exact hx
  have p6 := loop_keeps (n := B.length) (fun _ e => Said n (t + 1) 0 R c e ∧
      ∃ done, e[24]? = some (.bool done) ∧ (done = true → (∀ l ∈ B, l ≠ 0) → ∀ σ, ¬ Bad 0 R c σ)) h6
    (by rw [eval_op1 ((eval_var _ _).trans c5), len_ints]) (by rw [r5.len]; omega) ⟨w5, false, d5, fun h => by cases h⟩ (by
      rintro i e e' hi hle hk h9 ⟨e0, ⟨hw, done, hd, hf⟩, h0⟩ h
      have hw : Said n (t + 1) 0 R c e := by unfold Said; rw [h0 13 (by omega), h0 14 (by omega)]; exact hw
      have hd := (h0 24 (by omega)).trans hd
      have h4' := (hk 4 rfl).trans r5.top
      have hx' := (hk 17 rfl).trans x5
      have it : (Expr.op2 .get (.var 23) (.var 9)).eval C e = some (.int B[i]) := by
        rw [eval_op2 ((eval_var _ _).trans ((hk 23 rfl).trans c5)) ((eval_var _ _).trans h9), get_ints hi]
      rcases ite_some h with ⟨hq, h⟩ | ⟨-, h⟩
      · have hne := (eval_op2 it (y := .int (-x)) (by ev [hx'])).symm.trans (not_true hq)
        rw [op_eq] at hne
        have hne : B[i] ≠ -x := by simpa using hne
        have hmem : B[i] ∈ c := List.mem_append_right _ (mem_without.mpr ⟨List.getElem_mem hi, hne⟩)
        obtain ⟨e1, h1, h2⟩ := seq_some h
        have hw1 := hw.keep h1 rfl rfl
        have k1 := exec_keeps h1
        refine ⟨hw1.put h2 (by rw [k1.1, hle, r5.len]; omega) (m := B[i]) ?_ fun _ σ hσ => hσ.2 _ hmem, ?_⟩
        · rw [← op_add, eval_op2 ((eval_var _ _).trans ((k1.2 4 rfl).trans h4')) (y := .int B[i]) ?_]
          rw [← it]; simp only [Expr.eval, k1.2 23 rfl, k1.2 9 rfl]
        · obtain ⟨v, hv, rfl⟩ := set_some h1
          obtain ⟨y, z, hy, hz', hv⟩ := op2_some hv
          cases (eval_var e 24).symm.trans hy |>.symm.trans hd |> Option.some.inj
          obtain ⟨b, rfl⟩ := eq_bool hz'
          cases hv
          refine ⟨done || b, ?_, fun h => ?_⟩
          · rw [(exec_keeps h2).2 24 rfl]; exact List.getElem?_set_self (by rw [hle, r5.len]; omega)
          · rcases (Bool.or_eq_true _ _).mp h with h | rfl
            · exact hf h
            · intro hz σ hσ
              have h0 := hz _ (List.getElem_mem hi)
              have h1 := hw.get (m := -B[i]) (by
                rw [eval_op2 ((eval_var _ _).trans h4') (eval_op2 (eval_const _ _) it), op_add]; congr 2; omega) hz' σ hσ
              have h2 := hσ.2 _ hmem
              cases e : lit σ B[i]
              · rw [value_iff.mpr ⟨by rw [lit_neg h0, e]; rfl, by omega, by omega, by omega⟩] at h1; cases h1
              · rw [value_iff.mpr ⟨e, by omega, by omega, by omega⟩] at h2; cases h2
      · cases h; exact ⟨hw, done, hd, hf⟩)
  obtain ⟨w6, done, hd, hf⟩ := p6
  have r6 := r5.check h6 rfl w6
  rcases ite_some h7 with ⟨hq, h7⟩ | ⟨hq, h7⟩
  · obtain ⟨e7, h7, h⟩ := seq_some h7
    obtain ⟨e8, h8, h9⟩ := seq_some h
    have w7 := w6.keep h7 rfl rfl
    have r7 := r6.check h7 rfl w7
    obtain ⟨hq, rfl⟩ := require_some h8
    obtain ⟨y, z, hy, hz', hq⟩ := op2_some hq
    cases (eval_var _ _).symm.trans hy |>.symm.trans r7.live |> Option.some.inj
    obtain ⟨m, rfl, b', hb', eb⟩ := flag_get hq
    cases eb
    have hl : m < cs.length ∨ cs.length ≤ m := by omega
    have w9 := w7.keep h9 rfl rfl
    have r9 := r7.check h9 rfl w9
    refine ⟨r9, a, b, A, B, ha, hb, hA, hB, fun _ => res_of hR fun σ hσ => ?_⟩
    -- The bound of the last loop reads the clause.
    obtain ⟨d, hd'⟩ : ∃ d, cs[m]? = some d := by
      rcases hl with hl | hl
      · exact ⟨_, List.getElem?_eq_getElem hl⟩
      · exfalso
        have h9 := h9
        unfold Stmt.exec at h9
        split at h9 <;> try contradiction
        rename_i hb
        obtain ⟨y, hy, -⟩ := op1_some hb
        rw [eval_op2 ((eval_var _ _).trans r7.cs) hz'] at hy
        obtain ⟨m', em, d, hd, -⟩ := cls_get hy
        cases em
        rw [List.getElem?_eq_none hl] at hd; cases hd
    have hget : ∀ e : Env, e[5]? = some (cls cs) → e[36]? = some (.int m) →
        (Expr.op2 .get (.var 5) (.var 36)).eval C e = some (ints d) := fun e h5 h36 => by
      obtain ⟨hl, e'⟩ := List.getElem?_eq_some_iff.mp hd'
      rw [eval_op2 ((eval_var _ _).trans h5) ((eval_var _ _).trans h36), get_cls hl, e']
    have all := loop_keeps (n := d.length) (fun j _ => ∀ i (h : i < d.length), i < j → False' 0 R c d[i]) h9
      (by rw [eval_op1 (hget _ r7.cs ((eval_var _ _).symm.trans hz')), len_ints]) (by rw [r7.len]; omega)
      (fun i _ h => absurd h (Nat.not_lt_zero i)) (by
        rintro j e e' hj hle hk h9 ⟨e0, ih, h0⟩ h
        have hw : Said n (t + 1) 0 R c e := by unfold Said; rw [hk 13 rfl, hk 14 rfl]; exact w7
        obtain ⟨hq, rfl⟩ := require_some h
        intro i hi hij
        by_cases e : i = j
        · subst e
          refine hw.get ?_ hq
          rw [eval_op2 ((eval_var _ _).trans ((hk 4 rfl).trans r7.top)) (eval_op2 (hget _ ((hk 5 rfl).trans r7.cs)
            ((hk 36 rfl).trans ((eval_var _ _).symm.trans hz'))) ((eval_var _ _).trans h9) |>.trans (get_ints hi)), op_add]
        · exact ih i hi (by omega))
    obtain ⟨l, hl, e⟩ := hσ.1 d (mem_alive hd' hb')
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    rw [all i hi hi σ hσ] at e; cases e
  · cases h7
    have hq := not_false hq
    rw [eval_var, hd] at hq
    cases hq
    exact ⟨r6, a, b, A, B, ha, hb, hA, hB, fun hz => res_of hR (hf rfl hz)⟩

theorem res_some {n : Nat} {cs bs T xs k} {e e' : Env} {x : Int} {yes no into proof} {Y N : List (List Int)}
    (r : Regs n cs bs T xs k e) (hx : e[17]? = some (.int x)) (hg : e[28]? = some (elimValue x yes no into proof))
    (hY : At cs yes Y) (hN : At cs no N) (hz : ∀ c ∈ N, ∀ l ∈ c, l ≠ 0)
    (hR : ∀ d ∈ alive cs bs, ∀ l ∈ d, l ≠ 0) (h : (elimBody.nth 11).exec C e = some e') :
    Regs n cs bs T xs k e' ∧ ∀ a ∈ Y, ∀ b ∈ N, Res x (alive cs bs) a b := by
  let P (i j : Nat) : Prop := ∀ (hi : i < yes.length) (hj : j < no.length) (a b : Nat) (A B : List Int), yes[i] = a → no[j] = b →
    cs[a]? = some A → cs[b]? = some B → B ∈ N → Res x (alive cs bs) A B
  have p := loop_keeps (n := yes.length) (fun i e => Regs n cs bs T xs k e ∧ ∀ i', i' < i → ∀ j, j < no.length → P i' j) h
    (by ev [hg, elimValue]) (by rw [r.len]; omega) ⟨r, fun i h => absurd h (Nat.not_lt_zero i)⟩ (by
      rintro i e e' hi hle hk h33 ⟨e0, ⟨hr, ih⟩, h0⟩ h
      have hr := hr.same (e' := e) (by rw [hle, r.len, hr.len]) fun i hi => h0 i (by omega)
      have hx := (hk 17 rfl).trans hx
      have hg := (hk 28 rfl).trans hg
      have p := loop_keeps (n := no.length) (fun j e => Regs n cs bs T xs k e ∧ ∀ j', j' < j → P i j') h
        (by ev [hg, elimValue]) (by rw [hr.len]; omega) ⟨hr, fun i h => absurd h (Nat.not_lt_zero i)⟩ (by
          rintro j e1 e' hj hle hk h35 ⟨e0, ⟨hr', ih⟩, h0⟩ h
          have hr' := hr'.same (e' := e1) (by rw [hle, hr.len, hr'.len]) fun i hi => h0 i (by omega)
          have one := one_res (i := i) (j := j) hr' ((hk 17 rfl).trans hx) ((hk 28 rfl).trans hg) ((hk 33 rfl).trans h33) h35 hi hj hR h
          refine ⟨one.1, fun j' hj' => ?_⟩
          by_cases e : j' = j
          · subst e
            intro hi hj a b A B ha hb hA hB hm
            obtain ⟨a', b', A', B', ha', hb', hA', hB', hres⟩ := one.2
            cases Int.ofNat.inj (ha.symm.trans ha')
            cases Int.ofNat.inj (hb.symm.trans hb')
            cases hA.symm.trans hA'
            cases hB.symm.trans hB'
            exact hres (hz B hm)
          · exact ih j' (by omega))
      refine ⟨p.1, fun i' hi' j hj => ?_⟩
      by_cases e : i' = i
      · subst e; exact p.2 j hj
      · exact ih i' (by omega) j hj)
  refine ⟨p.1, fun A hA B hB => ?_⟩
  obtain ⟨i, hi, a, ha, ha'⟩ := hY A hA
  obtain ⟨j, hj, b, hb, hb'⟩ := hN B hB
  exact p.2 i hi j hj hi hj a b A B ha hb ha' hb' hB

/-! All together -/

theorem elim_some {N n : Nat} {cs bs xs k} {e e' : Env} {x : Int} {yes no into proof} (h0 : State N n cs bs xs k e)
    (hi : (Expr.op2 .get (.op2 .get (.var 16) (.const (.int 2))) (.var 8)).eval C e = some (elimValue x yes no into proof))
    (h : elimBody.exec C e = some e') : Done N n e' := by
  obtain ⟨r, w⟩ := h0
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨e3, h3, h⟩ := seq_some h
  obtain ⟨e4, h4, h⟩ := seq_some h
  obtain ⟨e5, h5, h⟩ := seq_some h
  obtain ⟨e6, h6, h⟩ := seq_some h
  obtain ⟨e7, h7, h⟩ := seq_some h
  obtain ⟨e8, h8, h⟩ := seq_some h
  obtain ⟨e9, h9, h⟩ := seq_some h
  obtain ⟨e10, h10, h⟩ := seq_some h
  obtain ⟨e11, h11, h12⟩ := seq_some h
  have r1 := r.aside h1 rfl
  have g1 := set_get h1 hi (by rw [r.len]; omega)
  have r2 := r1.aside h2 rfl
  have x2 : e2[17]? = some (.int x) := set_get h2 (by ev [g1, elimValue]) (by rw [r1.len]; omega)
  have g2 := ((exec_keeps h2).2 28 rfl).trans g1
  obtain ⟨hq, rfl⟩ := require_some h3
  obtain ⟨hpos, hu⟩ := and_true hq
  obtain ⟨x, rfl, hxn, hxs⟩ := r2.getUsed hu ((eval_var _ _).trans x2)
  have hxs := hxs.mp rfl
  have r4 := r2.aside h4 rfl
  have r5 := r4.aside h5 rfl
  have x5 := ((exec_keeps h5).2 17 rfl).trans (((exec_keeps h4).2 17 rfl).trans x2)
  have g5 := ((exec_keeps h5).2 28 rfl).trans (((exec_keeps h4).2 28 rfl).trans g2)
  have m5 : e5[29]? = some (cls []) := ((exec_keeps h5).2 29 rfl).trans (set_get h4 rfl (by rw [r2.len]; omega))
  obtain ⟨r6, only, ho, hdef⟩ := proof_some r5 x5 g5 m5 (set_get h5 rfl (by rw [r4.len]; omega)) h6
  have x6 := ((exec_keeps h6).2 17 rfl).trans x5
  have g6 := ((exec_keeps h6).2 28 rfl).trans g5
  obtain ⟨hq, rfl⟩ := require_some h7
  cases (eval_var _ _).symm.trans hq |>.symm.trans ho |> Option.some.inj
  have hdef := hdef rfl
  have h8 : (goLoop 1 33 (.op2 .add (.const (.int 0)) (.op2 .mul (.const (.int (-1))) (.var 17)))
    (.op2 .add (.var 4) (.var 17))).exec C _ = some e8 := h8
  have h9 : (goLoop 2 35 (.var 17) (.op2 .add (.var 4) (.op2 .mul (.const (.int (-1))) (.var 17)))).exec C _ = some e9 := h9
  obtain ⟨bs1, Y, l1, r8, pY, hY, aY⟩ := go_some (y := x) (is := yes) (.inl rfl) r6 x6 (by ev [g6, elimValue])
    (fun e h => by ev [h]) (fun e h h' => by ev [h, h']) h8
  have x8 := ((exec_keeps h8).2 17 rfl).trans x6
  have g8 := ((exec_keeps h8).2 28 rfl).trans g6
  obtain ⟨bs2, Z, l2, r9, pZ, hZ, aZ⟩ := go_some (y := -x) (is := no) (.inr rfl) r8 x8 (by ev [g8, elimValue])
    (fun e h => by ev [h]) (fun e h h' => by ev [h, h']) h9
  have x9 := ((exec_keeps h9).2 17 rfl).trans x8
  have g9 := ((exec_keeps h9).2 28 rfl).trans g8
  obtain ⟨hq, rfl⟩ := require_some h10
  obtain ⟨z1, z2⟩ := and_true hq
  have z1 := r9.zero z1 (m := x) (by ev [r9.top, x9])
  have z2 := r9.zero z2 (m := -x) (by ev [r9.top, x9])
  have hno := absent (L := alive cs bs2) (x := x) (by simpa [tallies] using z1) (by simpa [tallies] using z2)
  have r11 := r9.putUsed (xs' := xs.erase x) h11 ((eval_var _ _).trans x9) hxn (by simp [w.erase]) (fun v hv => by simp [w.erase, hv])
  have hmem (c) : c ∈ alive cs bs ↔ c ∈ Y ∨ c ∈ Z ∨ c ∈ alive cs bs2 := by
    rw [pY.mem_iff, List.mem_append, pZ.mem_iff, List.mem_append]
  obtain ⟨r12, hres⟩ := res_some r11 (((exec_keeps h11).2 17 rfl).trans x9) (((exec_keeps h11).2 28 rfl).trans g9) aY aZ
    (fun c hc l hl => w.nonzero ((hmem c).mpr (.inr (.inl hc))) hl)
    (fun c hc l hl => w.nonzero ((hmem c).mpr (.inr (.inr hc))) hl) h12
  have hx1 := (w.range x hxs).1
  refine ⟨cs, bs2, _, k, r12, by rw [l2, l1]; exact w.same, w.nodup.erase _, fun v hv => w.range v (w.erase.mp hv).2,
    fun c hc l hl => w.erase.mpr ⟨hno c hc l hl, w.scope c ((hmem c).mpr (.inr (.inr hc))) l hl⟩, ?_⟩
  rw [w.count, models_perm (List.perm_cons_erase hxs), models_elim (fun h => (w.erase.mp h).1 rfl) hx1 hmem hY
    (fun c hc => by have := hZ c hc; rwa [Int.neg_neg] at this)
    (fun c hc => ⟨fun h => hno c hc _ h (by simp), fun h => hno c hc _ h (by simp)⟩) (fun σ hσ => hdef σ fun d hd => ?_)
    (fun a ha b hb σ hσ => hres a ha b hb σ hσ)]
  obtain ⟨l, hl, e⟩ := hσ d hd
  obtain ⟨e1, e2, e3⟩ := litNot_iff.mp e
  exact ⟨l, hl, value_iff.mpr ⟨e1, e2, e3, w.nonzero hd hl⟩⟩

end Cert.Arjun
