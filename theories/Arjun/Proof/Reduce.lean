import Arjun.Proof.Eliminate
/-
All of `reduce`: the start, the rounds, and the new names in the end.
-/
namespace Cert.Arjun
open Cert Cert.Count Cert.Cnf Cert.Components

set_option linter.unusedSimpArgs false

variable {C : Calls}

/-- The count, as `components.lib` defines it -/
def number (n : Nat) (cs : List (List Int)) : Nat := (table n).countP fun r => cnf (ofRow r) cs

/-! Data -/

abbrev Eliminated := Int × List Int × List Int × List Int × List (List Int × List Int)
abbrev Round := List (Int × List Int) × List (Int × List Int × List Int) × List Eliminated × List Int

def gateV (p : Int × List Int) : Value := gateValue p.1 p.2
def stepV (p : Int × List Int × List Int) : Value := stepValue p.1 p.2.1 p.2.2
def elimV (p : Eliminated) : Value := elimValue p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
def roundV (p : Round) : Value :=
  .list #[.list (p.1.map gateV).toArray, .list (p.2.1.map stepV).toArray, .list (p.2.2.1.map elimV).toArray, ints p.2.2.2]

theorem gate_ok (v : Value) : arjun.AndGate.Ok C v ↔ ∃ p, v = gateV p := by
  constructor
  · rintro ⟨x, _, rfl, ⟨a, rfl⟩, y, _, e, hy, e'⟩
    cases e; cases e'
    obtain ⟨b, rfl⟩ := (ints_ok _).mp hy
    exact ⟨(a, b), rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨_, _, rfl, ⟨_, rfl⟩, _, _, rfl, (ints_ok _).mpr ⟨_, rfl⟩, rfl⟩

theorem step_ok (v : Value) : arjun.ClauseStep.Ok C v ↔ ∃ p, v = stepV p := by
  constructor
  · rintro ⟨x, _, rfl, ⟨a, rfl⟩, y, _, e, hy, z, _, e', hz, e''⟩
    cases e; cases e'; cases e''
    obtain ⟨b, rfl⟩ := (ints_ok _).mp hy
    obtain ⟨c, rfl⟩ := (ints_ok _).mp hz
    exact ⟨(a, b, c), rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨_, _, rfl, ⟨_, rfl⟩, _, _, rfl, (ints_ok _).mpr ⟨_, rfl⟩, _, _, rfl, (ints_ok _).mpr ⟨_, rfl⟩, rfl⟩

theorem elim_ok (v : Value) : arjun.Eliminated.Ok C v ↔ ∃ p, v = elimV p := by
  constructor
  · rintro ⟨x, _, rfl, ⟨a, rfl⟩, y, _, e, hy, z, _, e', hz, w, _, e'', hw, u, _, e3, hu, e4⟩
    cases e; cases e'; cases e''; cases e3; cases e4
    obtain ⟨b, rfl⟩ := (ints_ok _).mp hy
    obtain ⟨c, rfl⟩ := (ints_ok _).mp hz
    obtain ⟨d, rfl⟩ := (ints_ok _).mp hw
    obtain ⟨p, rfl⟩ := (list_ok rup_ok _).mp hu
    exact ⟨(a, b, c, d, p), rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨_, _, rfl, ⟨_, rfl⟩, _, _, rfl, (ints_ok _).mpr ⟨_, rfl⟩, _, _, rfl, (ints_ok _).mpr ⟨_, rfl⟩,
      _, _, rfl, (ints_ok _).mpr ⟨_, rfl⟩, _, _, rfl, (list_ok rup_ok _).mpr ⟨_, rfl⟩, rfl⟩

theorem round_ok (v : Value) : arjun.Round.Ok C v ↔ ∃ p, v = roundV p := by
  constructor
  · rintro ⟨x, _, rfl, hx, y, _, e, hy, z, _, e', hz, w, _, e'', hw, e3⟩
    cases e; cases e'; cases e''; cases e3
    obtain ⟨a, rfl⟩ := (list_ok gate_ok _).mp hx
    obtain ⟨b, rfl⟩ := (list_ok step_ok _).mp hy
    obtain ⟨c, rfl⟩ := (list_ok elim_ok _).mp hz
    obtain ⟨d, rfl⟩ := (ints_ok _).mp hw
    exact ⟨(a, b, c, d), rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨_, _, rfl, (list_ok gate_ok _).mpr ⟨_, rfl⟩, _, _, rfl, (list_ok step_ok _).mpr ⟨_, rfl⟩,
      _, _, rfl, (list_ok elim_ok _).mpr ⟨_, rfl⟩, _, _, rfl, (ints_ok _).mpr ⟨_, rfl⟩, rfl⟩

/-! The rounds -/

theorem Done.same {N n} {e e' : Env} (d : Done N n e) (hl : e'.length = e.length)
    (h : ∀ i, i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 10 ∨ i = 12 ∨ i = 13 ∨ i = 14 → e'[i]? = e[i]?) : Done N n e' := by
  obtain ⟨cs, bs, xs, k, r, w⟩ := d
  exact ⟨cs, bs, xs, k, r.same hl h, w⟩

theorem Done.len {N n} {e : Env} (d : Done N n e) : e.length = 40 := by obtain ⟨_, _, _, _, r, _⟩ := d; exact r.len

/-- A loop over one of the four lists of a round -/
theorem each_some {α} {N n : Nat} {e e' : Env} {f : Int} {body : Stmt} {xs : List α} {g : α → Value} {R : Value} (d : Done N n e)
    (h16 : e[16]? = some R) (hR : Op2.eval .get R (.int f) = some (.list (xs.map g).toArray)) (hb : body.keeps 16 = true)
    (hs : ∀ (e e' : Env) a, Done N n e → (Expr.op2 .get (.op2 .get (.var 16) (.const (.int f))) (.var 8)).eval C e = some (g a) →
      body.exec C e = some e' → Done N n e')
    (h : (Stmt.loop 8 (.op1 .len (.op2 .get (.var 16) (.const (.int f)))) body).exec C e = some e') : Done N n e' := by
  have hl : (Expr.op2 .get (.var 16) (.const (.int f))).eval C e = some (.list (xs.map g).toArray) := by
    rw [eval_op2 ((eval_var _ _).trans h16) (eval_const _ _), hR]
  refine loop_keeps (n := xs.length) (fun _ => Done N n) h (by rw [eval_op1 hl, op_len]; simp) (by rw [d.len]; omega) d ?_
  rintro j e1 e' hj hle hk h8 ⟨e0, d0, h0⟩ h
  refine hs e1 e' xs[j] (d0.same (by rw [hle, d.len, d0.len]) fun i hi => h0 i (by omega)) ?_ h
  rw [eval_op2 (x := .list (xs.map g).toArray) (y := .int j) ?_ ((eval_var _ _).trans h8)]
  · exact get_map g xs hj
  · rw [eval_op2 ((eval_var _ _).trans ((hk 16 (by simp [Stmt.keeps, hb, show Nat.beq 8 16 = false from rfl])).trans h16)) (eval_const _ _), hR]

theorem rounds_some {N n : Nat} {e e' : Env} {rs : List Round} (d : Done N n e) (h2 : e[2]? = some (.list (rs.map roundV).toArray))
    (h : (arjun.reduce.body.nth 11).exec C e = some e') : Done N n e' := by
  refine loop_keeps (n := rs.length) (fun _ => Done N n) h (by rw [eval_op1 ((eval_var _ _).trans h2), op_len]; simp) (by rw [d.len]; omega) d ?_
  rintro j e1 e' hj hle hk h15 ⟨e0, d0, h0⟩ h
  have d1 : Done N n e1 := d0.same (by rw [hle, d.len, d0.len]) fun i hi => h0 i (by omega)
  obtain ⟨e2, h1, h⟩ := seq_some h
  obtain ⟨e3, h3, h⟩ := seq_some h
  obtain ⟨e4, h4, h⟩ := seq_some h
  obtain ⟨e5, h5, h6⟩ := seq_some h
  have r2 : e2[16]? = some (roundV rs[j]) := set_get h1 (by
    rw [eval_op2 ((eval_var _ _).trans ((hk 2 rfl).trans h2)) ((eval_var _ _).trans h15)]
    exact get_map roundV rs hj) (by rw [d1.len]; omega)
  have d2 : Done N n e2 := by
    obtain ⟨cs, bs, xs, k, r, w⟩ := d1
    exact ⟨cs, bs, xs, k, r.aside h1 rfl, w⟩
  have r3 := ((exec_keeps h3).2 16 rfl).trans r2
  have r4 := ((exec_keeps h4).2 16 rfl).trans r3
  have r5 := ((exec_keeps h5).2 16 rfl).trans r4
  have d3 := each_some (g := gateV) (body := gateBody) d2 r2 rfl rfl (fun e e' a ⟨_, _, _, _, s⟩ hi h => gate_some s hi h) h3
  have d4 := each_some (g := stepV) (body := stepBody) d3 r3 rfl rfl (fun e e' a ⟨_, _, _, _, s⟩ hi h => step_some s hi h) h4
  have d5 := each_some (g := elimV) (body := elimBody) d4 r4 rfl rfl (fun e e' a ⟨_, _, _, _, s⟩ hi h => elim_some s hi h) h5
  exact each_some (g := Value.int) (body := freeBody) d5 r5 rfl rfl (fun e e' a ⟨_, _, _, _, s⟩ hi h => free_some s hi h) h6

/-! The start -/

theorem tab_add {n : Nat} {a T} {e e' : Env} {p y : Expr} {m d : Int} (h7 : e[7]? = some (.list a)) (ht : Tab n a T) (hl : 7 < e.length)
    (h : (Stmt.set 7 (.op2 .push (.const (.list #[])) p) (.op2 .add (.op2 .get (.var 7) p) y)).exec C e = some e')
    (hp : p.eval C e = some (.int (n + m))) (hy : y.eval C e = some (.int d)) :
    ∃ b, e'[7]? = some (.list b) ∧ Tab n b (fun l => T l + if m = l then d else 0) := by
  obtain ⟨v, i, b, hv, hi, hput, rfl⟩ := put_some h h7
  cases hp.symm.trans hi
  obtain ⟨x, y', hx, hy', hv⟩ := op2_some hv
  cases hy.symm.trans hy'
  rw [eval_op2 ((eval_var _ _).trans h7) hp] at hx
  obtain ⟨-, rfl⟩ := ht _ _ hx
  exact ⟨b, List.getElem?_set_self hl, ht.put hx (Option.some.inj hv).symm hput⟩

theorem start_some {P : Prop} {m : Nat} {cs : List (List Int)} {top : Int} {R S : Value} {e e' : Env} (hl : e.length = 40)
    (h0 : e[0]? = some (cnfValue m cs)) (h1 : e[1]? = some (.int top)) (hc : InScope m cs) (hm : m ≤ top)
    (h2 : e[2]? = some R) (h3 : e[3]? = some S)
    (h : ∀ e2, ((arjun.reduce.body.drop 11).exec C e2 = some e') → ∀ n : Nat, top = n → Done (number m cs) n e2 → 
      e2[0]? = some (cnfValue m cs) → e2[2]? = some R → e2[3]? = some S → P)
    (hx : (arjun.reduce.body.drop 1).exec C e = some e') : P := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ top)
  obtain ⟨e1, x1, hx⟩ := seq_some hx
  obtain ⟨e2, x2, hx⟩ := seq_some hx
  obtain ⟨e3, x3, hx⟩ := seq_some hx
  obtain ⟨e4, x4, hx⟩ := seq_some hx
  obtain ⟨e5, x5, hx⟩ := seq_some hx
  obtain ⟨e6, x6, hx⟩ := seq_some hx
  obtain ⟨e7, x7, hx⟩ := seq_some hx
  obtain ⟨e8, x8, hx⟩ := seq_some hx
  obtain ⟨e9, x9, hx⟩ := seq_some hx
  obtain ⟨e10, x10, hx⟩ := seq_some hx
  have k1 := exec_keeps x1
  have k2 := exec_keeps x2
  have k3 := exec_keeps x3
  have k4 := exec_keeps x4
  have k5 := exec_keeps x5
  have k6 := exec_keeps x6
  have k7 := exec_keeps x7
  have k8 := exec_keeps x8
  have k9 := exec_keeps x9
  have k10 := exec_keeps x10
  have l1 := k1.1.trans hl
  have l2 := k2.1.trans l1
  have l3 := k3.1.trans l2
  have l4 := k4.1.trans l3
  have l5 := k5.1.trans l4
  have l6 := k6.1.trans l5
  have l7 := k7.1.trans l6
  have l8 := k8.1.trans l7
  have l9 := k9.1.trans l8
  have l10 := k10.1.trans l9
  have n1 : e1[4]? = some (.int n) := set_get x1 ((eval_var _ _).trans h1) (by omega)
  have c2 : e2[5]? = some (cls cs) := set_get x2 (by ev [(k1.2 0 rfl).trans h0]) (by omega)
  have b3 : e3[6]? = some (rowValue (List.replicate cs.length true)) := set_get x3 (by
    rw [eval_op2 (x := .int cs.length) (by ev [c2]) (eval_const _ _), op_fill]; simp [rowValue]) (by omega)
  have n3 := (k3.2 4 rfl).trans ((k2.2 4 rfl).trans n1)
  have t4 : e4[7]? = some (.list (Array.replicate (2 * n + 1) (.int 0))) := set_get x4 (by
    rw [eval_op2 (x := .int (2 * n + 1 : Nat)) (by ev [n3]) (eval_const _ _), op_fill]) (by omega)
  have n4 := (k4.2 4 rfl).trans n3
  have c4 := (k4.2 5 rfl).trans ((k3.2 5 rfl).trans c2)
  have p5 := loop_keeps (n := cs.length) (fun i e => ∃ a, e[7]? = some (.list a) ∧ Tab n a (fun l => tally (cs.take i) l)) x5
    (by ev [c4]) (by omega) ⟨_, t4, fun l v h => by
      obtain ⟨rfl, h1, h2⟩ := get_fill h
      exact ⟨by omega, by simp⟩⟩ (by
      rintro i e e' hi hle hk i8 ⟨e0, ⟨a, ha, ht⟩, h0⟩ h
      have ha := (h0 7 (by omega)).trans ha
      have c0 := (hk 5 rfl).trans c4
      have p := loop_keeps (n := cs[i].length) (fun j e => ∃ a, e[7]? = some (.list a) ∧
          Tab n a (fun l => tally (cs.take i) l + (cs[i].take j).count l)) h
        (by ev [c0, i8, get_cls hi]) (by omega) ⟨a, ha, ht.congr fun l => by simp⟩ (by
          rintro j e1 e' hj hle' hk' i9 ⟨e0, ⟨a, ha, ht⟩, h0⟩ h
          have ha := (h0 7 (by omega)).trans ha
          obtain ⟨b, hb, ht'⟩ := tab_add ha ht (by omega) h (m := cs[i][j]) (d := 1)
            (by ev [(hk' 4 rfl).trans ((hk 4 rfl).trans n4), (hk' 5 rfl).trans c0, (hk' 8 rfl).trans i8, i9, get_cls hi, get_ints hj])
            (eval_const _ _)
          refine ⟨b, hb, ht'.congr fun l => ?_⟩
          rw [count_take hj, Int.natCast_add, cast_ite]; omega)
      obtain ⟨a, ha, ht⟩ := p
      refine ⟨a, ha, ht.congr fun l => ?_⟩
      rw [List.take_length, List.take_succ_eq_append_getElem hi, tally_append]; simp)
  obtain ⟨a5, t5, ht5⟩ := p5
  rw [List.take_length] at ht5
  have n5 := (k5.2 4 rfl).trans n4
  have u6 : e6[10]? = some (.list (Array.replicate (n + 1) (.bool false))) := set_get x6 (by
    rw [eval_op2 (x := .int (n + 1 : Nat)) (by ev [n5]) (eval_const _ _), op_fill]) (by omega)
  have f6 : e6[0]? = some (cnfValue m cs) := by
    rw [k6.2 0 rfl, k5.2 0 rfl, k4.2 0 rfl, k3.2 0 rfl, k2.2 0 rfl, k1.2 0 rfl]; exact h0
  let vars (j : Nat) := (List.range j).map (· + 1)
  have mv (j v) : v ∈ vars j ↔ 1 ≤ v ∧ v ≤ j := by
    simp only [vars, List.mem_map, List.mem_range]
    exact ⟨fun ⟨w, h1, h2⟩ => by omega, fun h => ⟨v - 1, by omega, by omega⟩⟩
  have p7 := loop_keeps (n := m) (fun j e => ∃ a, e[10]? = some (.list a) ∧ Used n (vars j) a) x7
    (by ev [f6]) (by omega) ⟨_, u6, fun i v h => by
      obtain ⟨rfl, h1, h2⟩ := get_fill h
      exact ⟨i.toNat, by omega, by omega, by simp [vars]⟩⟩ (by
      rintro j e e' hj hle hk i11 ⟨e0, ⟨a, ha, hu⟩, h0⟩ h
      have ha := (h0 10 (by omega)).trans ha
      obtain ⟨v, i, b, hv, hi, hput, rfl⟩ := put_some h ha
      cases hv
      ev_at hi [i11]
      subst hi
      exact ⟨b, List.getElem?_set_self (by omega), hu.put (v := j + 1) (by omega) (by
        rwa [decide_eq_true ((mv _ _).mpr ⟨by omega, by omega⟩)]) fun w hw => by rw [mv, mv]; omega⟩)
  obtain ⟨a7, u7, hu7⟩ := p7
  have f8 : e8[12]? = some (.int 1) := set_get x8 (eval_const _ _) (by omega)
  have n8 : e8[4]? = some (.int n) := (k8.2 4 rfl).trans ((k7.2 4 rfl).trans ((k6.2 4 rfl).trans n5))
  have o9 : e9[13]? = some (.list (Array.replicate (2 * n + 1) (.int 0))) := set_get x9 (by
    rw [eval_op2 (x := .int (2 * n + 1 : Nat)) (by ev [n8]) (eval_const _ _), op_fill]) (by omega)
  have o10 : e10[14]? = some (.int 0) := set_get x10 (eval_const _ _) (by omega)
  have par (i) (hi : i = 0 ∨ i = 2 ∨ i = 3) : e10[i]? = e[i]? := by
    rcases hi with rfl | rfl | rfl <;>
      exact (k10.2 _ rfl).trans ((k9.2 _ rfl).trans ((k8.2 _ rfl).trans ((k7.2 _ rfl).trans ((k6.2 _ rfl).trans ((k5.2 _ rfl).trans
        ((k4.2 _ rfl).trans ((k3.2 _ rfl).trans ((k2.2 _ rfl).trans (k1.2 _ rfl)))))))))
  have nd : (vars m).Nodup := by
    simp only [vars, List.Nodup]
    rw [List.pairwise_map]; exact List.nodup_range.imp fun h e => h (by omega)
  refine h e10 hx n rfl ⟨cs, List.replicate cs.length true, vars m, 1, ⟨l10, ?_, ?_, ?_, ⟨a5, ?_, ?_⟩, ⟨a7, ?_, hu7⟩, ?_, ⟨Array.replicate (2 * n + 1) (.int 0), 0, ?_, o10, ?_⟩⟩,
    ⟨by simp, nd, fun v hv => by have := (mv _ _).mp hv; omega, ?_, ?_⟩⟩ ((par 0 (by simp)).trans h0) ((par 2 (by simp)).trans h2)
    ((par 3 (by simp)).trans h3)
  · rw [k10.2 4 rfl, k9.2 4 rfl]; exact n8
  · rw [k10.2 5 rfl, k9.2 5 rfl, k8.2 5 rfl, k7.2 5 rfl, k6.2 5 rfl, k5.2 5 rfl]; exact c4
  · rw [k10.2 6 rfl, k9.2 6 rfl, k8.2 6 rfl, k7.2 6 rfl, k6.2 6 rfl, k5.2 6 rfl, k4.2 6 rfl]; exact b3
  · rw [k10.2 7 rfl, k9.2 7 rfl, k8.2 7 rfl, k7.2 7 rfl, k6.2 7 rfl]; exact t5
  · exact ht5.congr fun l => by rw [tallies, alive_all]
  · rw [k10.2 10 rfl, k9.2 10 rfl, k8.2 10 rfl]; exact u7
  · rw [k10.2 12 rfl, k9.2 12 rfl]; exact f8
  · rw [k10.2 13 rfl]; exact o9
  · exact fun j v h => ⟨0, (get_fill h).1, by omega⟩
  · rw [alive_all]
    exact fun c hm l hl => (mv _ _).mpr (by have := hc c hm l hl; omega)
  · rw [alive_all, Nat.one_mul]; exact table_models hc nd (mv m)

/-! The end -/

theorem ints_put {s : Nat} {p x : Expr} {env env'} {c : List Int} {i : Nat} {l : Int}
    (h : (Stmt.set s (.op2 .push (.const (.list #[])) p) x).exec C env = some env') (hs : env[s]? = some (ints c))
    (hp : p.eval C env = some (.int i)) (he : x.eval C env = some (.int l)) (hi : i < c.length) : env' = env.set s (ints (c.set i l)) := by
  rw [put_run (is := [.int i]) he ((eval_op2 (eval_const _ _) hp).trans (op_push _ _)), update, hs] at h
  have : Value.put (.int l) [.int i] (ints c) = some (ints (c.set i l)) := put_map Value.int c hi rfl
  simp only [this] at h
  exact (Option.some.inj h).symm

/-- The new name of a variable -/
def nameOf (names : List Int) (v : Nat) : Nat := (names.getD v 0).toNat

theorem nameOf_get {names : List Int} {v : Nat} (h : v < names.length) (hp : 0 < names[v]) : names[v] = nameOf names v := by
  simp only [nameOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]; omega

theorem rename_some {n : Nat} {cs bs xs} {e e' : Env} {names c : List Int} {T k} (r : Regs n cs bs T xs k e)
    (h3 : e[3]? = some (ints names)) (h23 : e[23]? = some (ints c))
    (hx : ∀ v ∈ xs, ∃ h : v < names.length, 0 < names[v]) (hc : ∀ l ∈ c, l.natAbs ∈ xs)
    (h : (((arjun.reduce.body.nth 17).round.yes).nth 1).exec C e = some e') : e'[23]? = some (ints (c.map (renameWith (nameOf names)))) := by
  rw [← firsts_all]
  refine loop_keeps (n := c.length) (fun j e => e[23]? = some (ints (firsts (renameWith (nameOf names)) j c))) h (by ev [h23])
    (by rw [r.len]; omega) (by simpa using h23) ?_
  rintro j e1 e' hj hle hk i9 ⟨e0, h23, h0⟩ h
  have h23 := (h0 23 (by omega)).trans h23
  have h3 := (hk 3 rfl).trans h3
  have hlen : j < (firsts (renameWith (nameOf names)) j c).length := by simpa using hj
  have it : (Expr.op2 .get (.var 23) (.var 9)).eval C e1 = some (.int c[j]) := by
    rw [eval_op2 ((eval_var _ _).trans h23) ((eval_var _ _).trans i9), get_ints hlen]
    have := firsts_get (renameWith (nameOf names)) hj
    rw [List.getElem?_eq_getElem hlen] at this
    rw [Option.some.inj this]
  obtain ⟨hv, hpos⟩ := hx _ (hc _ (List.getElem_mem hj))
  have hname := nameOf_get hv hpos
  have name : Op2.eval .get (ints names) (.int c[j].natAbs) = some (.int (nameOf names c[j].natAbs)) := by rw [get_ints hv, hname]
  have goal {y : Expr} (hy : y.eval C e1 = some (.int (renameWith (nameOf names) c[j])))
      (h : (Stmt.set 23 (.op2 .push (.const (.list #[])) (.var 9)) y).exec C e1 = some e') :
      e'[23]? = some (ints (firsts (renameWith (nameOf names)) (j + 1) c)) := by
    rw [ints_put h h23 ((eval_var _ _).trans i9) hy hlen, firsts_set _ hj, List.getElem?_set_self (by rw [hle, r.len]; omega)]
  rcases ite_some h with ⟨hq, h⟩ | ⟨hq, h⟩
  · have hneg := (eval_op2 it (eval_const _ _)).symm.trans hq
    rw [op_lt] at hneg
    have hneg : c[j] < 0 := by simpa using hneg
    refine goal ?_ h
    have e : (0 : Int) + -1 * c[j] = c[j].natAbs := by omega
    rw [eval_op2 (eval_const _ _) (eval_op2 (eval_const _ _) (eval_op2 ((eval_var _ _).trans h3)
      ((eval_op2 (eval_const _ _) ((eval_op2 (eval_const _ _) it).trans (op_mul _ _))).trans (op_add _ _)) |>.trans (by rw [e]; exact name))
      |>.trans (op_mul _ _)), op_add, renameWith, ite_eq_left hneg]
    congr 2; omega
  · have hneg := (eval_op2 it (eval_const _ _)).symm.trans hq
    rw [op_lt] at hneg
    have hneg : ¬ c[j] < 0 := by simpa using hneg
    refine goal ?_ h
    rw [eval_op2 ((eval_var _ _).trans h3) it, renameWith, ite_eq_right hneg, ← name]
    congr 2; omega

theorem alive_take {cs : List (List Int)} {bs : List Bool} {j : Nat} (h : j < cs.length) (h' : j < bs.length) :
    alive (cs.take (j + 1)) (bs.take (j + 1)) = alive (cs.take j) (bs.take j) ++ if bs[j] then [cs[j]] else [] := by
  rw [List.take_succ_eq_append_getElem h, List.take_succ_eq_append_getElem h', alive_append _ _ (by simp; omega)]
  cases bs[j] <;> rfl

theorem inj_of_nodup {f : Nat → Nat} : ∀ {xs : List Nat}, (xs.map f).Nodup → ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y
  | [], _, _, h, _, _, _ => by cases h
  | z :: xs, hd, x, hx, y, hy, e => by
    obtain ⟨hz, hd⟩ := List.nodup_cons.mp hd
    rcases List.mem_cons.mp hx with h1 | h1 <;> rcases List.mem_cons.mp hy with h2 | h2
    · rw [h1, h2]
    · exact (hz (List.mem_map.mpr ⟨y, h2, by rw [← h1, e]⟩)).elim
    · exact (hz (List.mem_map.mpr ⟨x, h1, by rw [← h2, e]⟩)).elim
    · exact inj_of_nodup hd x h1 y h2 e

theorem finish_some {N n : Nat} {e e' : Env} {names : List Int} {F : Value} (d : Done N n e) (h0 : e[0]? = some F)
    (h3 : e[3]? = some (ints names)) (h : (arjun.reduce.body.drop 12).exec C e = some e') :
    ∃ (m : Nat) (ds : List (List Int)) (k : Nat), InScope m ds ∧ N = k * number m ds ∧
      arjun.reduce.ret.eval C e' = some (.list #[F, cnfValue m ds, .int k]) := by
  obtain ⟨cs, bs, xs, k, r, w⟩ := d
  obtain ⟨e1, x1, h⟩ := seq_some h
  obtain ⟨e2, x2, h⟩ := seq_some h
  obtain ⟨e3, x3, h⟩ := seq_some h
  obtain ⟨e4, x4, h⟩ := seq_some h
  obtain ⟨e5, x5, h⟩ := seq_some h
  obtain ⟨e6, x6, x7⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some x1
  have hlen : names.length = n + 1 := by ev_at hq [h3, r.top]; omega
  have r2 := r.aside x2 rfl
  have r3 := r2.aside x3 rfl
  have s3 : e3[37]? = some (.int 0) := ((exec_keeps x3).2 37 rfl).trans (set_get x2 (eval_const _ _) (by rw [r.len]; omega))
  have t3 : e3[38]? = some (.list (Array.replicate (n + 1) (.bool false))) := set_get x3 (by
    rw [eval_op2 (x := .int (n + 1 : Nat)) (by ev [r2.top]) (eval_const _ _), op_fill]) (by rw [r2.len]; omega)
  have m3 : e3[3]? = some (ints names) := ((exec_keeps x3).2 3 rfl).trans (((exec_keeps x2).2 3 rfl).trans h3)
  let ρ := nameOf names
  -- Names are taken, one after the other.
  have p4 := loop_keeps (n := n + 1) (fun j e => ∃ (ys : List Nat) (a : Array Value), e[37]? = some (.int ys.length) ∧ e[38]? = some (.list a) ∧
      Used n (ys.map ρ) a ∧ ys.Nodup ∧ (ys.map ρ).Nodup ∧ (∀ v, v ∈ ys ↔ v < j ∧ v ∈ xs) ∧
      ∀ v ∈ ys, ∃ h : v < names.length, 0 < names[v] ∧ ρ v ≤ n) x4
    (by ev [r3.top]) (by rw [r3.len]; omega) ⟨[], _, s3, t3, fun i v h => by
      obtain ⟨rfl, h1, h2⟩ := get_fill h
      exact ⟨i.toNat, by omega, by omega, by simp⟩, by simp, by simp, by simp, by simp⟩ (by
      rintro j e e' hj hle hk i11 ⟨e0, ⟨ys, a, h37, h38, hu, nd, nd', hm, hn⟩, h0⟩ h
      have h37 := (h0 37 (by omega)).trans h37
      have h38 := (h0 38 (by omega)).trans h38
      have hr : Regs n cs bs (tallies cs bs) xs k e := r3.same hle fun i hi => hk i (by
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      have name : (Expr.op2 .get (.var 3) (.var 11)).eval C e = some (.int (names[j]'(by omega))) := by
        rw [eval_op2 ((eval_var _ _).trans ((hk 3 rfl).trans m3)) ((eval_var _ _).trans i11), get_ints (by omega)]
      rcases ite_some h with ⟨hq, h⟩ | ⟨hq, h⟩
      · obtain ⟨v, ev', -, hv⟩ := hr.getUsed hq ((eval_var _ _).trans i11)
        cases Int.ofNat.inj ev'
        have hv := hv.mp rfl
        obtain ⟨e1, x1, h⟩ := seq_some h
        obtain ⟨e2, x2, x3⟩ := seq_some h
        have k1 := exec_keeps x1
        have g1 : e1[37]? = some (.int (ys.length + 1)) := set_get x1 (by ev [h37]) (by rw [hr.len]; omega)
        have h38 := (k1.2 38 rfl).trans h38
        have name : (Expr.op2 .get (.var 3) (.var 11)).eval C e1 = some (.int (names[j]'(by omega))) := by
          rw [← name]; simp only [Expr.eval, k1.2 3 rfl, k1.2 11 rfl]
        obtain ⟨hq, rfl⟩ := require_some x2
        obtain ⟨hpos, hfree⟩ := and_true hq
        have hpos : 0 < names[j]'(by omega) := by
          have := (eval_op2 (eval_const _ _) name).symm.trans hpos
          rw [op_lt] at this; simpa using this
        have hname := nameOf_get (names := names) (v := j) (by omega) hpos
        have hfree := not_true hfree
        rw [eval_op2 ((eval_var _ _).trans h38) name, op_get] at hfree
        obtain ⟨m, em, hmn, hb⟩ := hu.get hfree
        have em' : m = ρ j := by show m = nameOf names j; omega
        subst em'
        have hnew : ρ j ∉ ys.map ρ := fun h => by cases hb.mpr h
        obtain ⟨v, i, b, hv', hi, hput, rfl⟩ := put_some x3 h38
        cases hv'
        cases name.symm.trans hi
        rw [em] at hput
        have hjy : j ∉ ys := fun h => by have := (hm j).mp h; omega
        refine ⟨j :: ys, b, ?_, List.getElem?_set_self (by rw [k1.1, hr.len]; omega), hu.put hmn (by simpa using hput) fun w hw => by simp [hw],
          List.nodup_cons.mpr ⟨hjy, nd⟩, List.nodup_cons.mpr ⟨hnew, nd'⟩, fun v => ?_, fun v hv' => ?_⟩
        · rw [List.getElem?_set_ne (by omega), g1]; simp
        · rw [List.mem_cons, hm]
          constructor
          · rintro (rfl | h)
            · exact ⟨by omega, hv⟩
            · exact ⟨by omega, h.2⟩
          · rintro ⟨h1, h2⟩
            by_cases e : v = j
            · exact .inl e
            · exact .inr ⟨by omega, h2⟩
        · rcases List.mem_cons.mp hv' with rfl | hv'
          · exact ⟨by omega, hpos, hmn⟩
          · exact hn v hv'
      · cases h
        obtain ⟨v, ev', -, hv⟩ := hr.getUsed hq ((eval_var _ _).trans i11)
        cases Int.ofNat.inj ev'
        refine ⟨ys, a, h37, h38, hu, nd, nd', fun v => ?_, hn⟩
        rw [hm]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          by_cases e : v = j
          · subst e; cases hv.mpr h2
          · omega)
  obtain ⟨ys, a, h37, h38, hu, nd, nd', hm, hn⟩ := p4
  have hmem (v) : v ∈ ys ↔ v ∈ xs := by rw [hm]; exact ⟨fun h => h.2, fun h => ⟨by have := w.range v h; omega, h⟩⟩
  have r4 : Regs n cs bs (tallies cs bs) xs k e4 := r3.aside x4 rfl
  have r5 := r4.aside x5 rfl
  have m5 : e5[3]? = some (ints names) := ((exec_keeps x5).2 3 rfl).trans (((exec_keeps x4).2 3 rfl).trans m3)
  have o5 : e5[39]? = some (cls []) := set_get x5 rfl (by rw [r4.len]; omega)
  let ds := (alive cs bs).map (·.map (renameWith ρ))
  have p6 := loop_keeps (n := cs.length) (fun j e => e[39]? = some (cls ((alive (cs.take j) (bs.take j)).map (·.map (renameWith ρ))))) x6
    (by ev [r5.cs]) (by rw [r5.len]; omega) (by simpa [alive] using o5) (by
      rintro j e e' hj hle hk i8 ⟨e0, h39, h0⟩ h
      have h39 := (h0 39 (by omega)).trans h39
      have hj' : j < bs.length := by rw [← w.same]; exact hj
      have hr : Regs n cs bs (tallies cs bs) xs k e := r5.same hle fun i hi => hk i (by
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      have live : (Expr.op2 .get (.var 6) (.var 8)).eval C e = some (.bool bs[j]) := by
        rw [eval_op2 ((eval_var _ _).trans hr.live) ((eval_var _ _).trans i8)]; exact get_map Value.bool bs hj'
      rw [alive_take hj hj']
      rcases ite_some h with ⟨hq, h⟩ | ⟨hq, h⟩
      · have hb : bs[j] = true := Value.bool.inj (Option.some.inj (live.symm.trans hq))
        rw [hb]
        obtain ⟨e1, x1, h⟩ := seq_some h
        obtain ⟨e2, x2, x3⟩ := seq_some h
        have r1 := hr.aside x1 rfl
        have c1 : e1[23]? = some (ints cs[j]) := set_get x1 (by
          rw [eval_op2 ((eval_var _ _).trans hr.cs) ((eval_var _ _).trans i8), get_cls hj]) (by rw [hr.len]; omega)
        have c2 := rename_some r1 (((exec_keeps x1).2 3 rfl).trans ((hk 3 rfl).trans m5)) c1 (fun v hv => (hn v ((hmem v).mpr hv)).imp fun _ h => h.1)
          (w.scope _ (mem_alive (List.getElem?_eq_getElem hj) (by rw [List.getElem?_eq_getElem hj', hb]))) x2
        obtain ⟨v, hv, rfl⟩ := push_some x3 (((exec_keeps x2).2 39 rfl).trans (((exec_keeps x1).2 39 rfl).trans h39))
        cases (eval_var _ _).symm.trans hv |>.symm.trans c2 |> Option.some.inj
        rw [List.getElem?_set_self (by rw [(exec_keeps x2).1, r1.len]; omega)]
        simp [cls, ρ]
      · have hb : bs[j] = false := Value.bool.inj (Option.some.inj (live.symm.trans hq))
        cases h
        rw [hb]; simpa using h39)
  have p6 : e6[39]? = some (cls ds) := by
    rw [p6, List.take_length, List.take_of_length_le (by rw [w.same]; omega)]
  have k46 (i) (hi : i = 37 ∨ i = 38) : e6[i]? = e4[i]? := by
    rcases hi with rfl | rfl <;> exact ((exec_keeps x6).2 _ rfl).trans ((exec_keeps x5).2 _ rfl)
  have r6 := r5.aside x6 rfl
  have small := loop_keeps (n := n + 1) (fun j _ => ∀ v, v < j → v ∈ ys.map ρ → v ≤ ys.length) x7
    (by ev [r6.top]) (by rw [r6.len]; omega) (fun v h => absurd h (Nat.not_lt_zero v)) (by
      rintro j e e' hj hle hk i11 ⟨e0, ih, h0⟩ h v hv hvm
      obtain ⟨hq, rfl⟩ := require_some h
      by_cases e' : v = j
      · subst e'
        rcases or_true hq with hq | hq
        · have hq := not_true hq
          rw [eval_op2 ((eval_var _ _).trans ((hk 38 rfl).trans ((k46 38 (.inr rfl)).trans h38))) ((eval_var _ _).trans i11), op_get] at hq
          obtain ⟨m, em, -, hb⟩ := hu.get hq
          cases Int.ofNat.inj em
          cases hb.mpr hvm
        · have := not_lt_some hq ((eval_var _ _).trans ((hk 37 rfl).trans ((k46 37 (.inl rfl)).trans h37))) ((eval_var _ _).trans i11)
          omega
      · exact ih v (by omega) hvm)
  have one (v) (hv : v ∈ ys) : 1 ≤ ρ v ∧ ρ v ≤ n := by
    obtain ⟨h1, h2, h3⟩ := hn v hv
    have := nameOf_get h1 h2
    exact ⟨by show 1 ≤ nameOf names v; omega, h3⟩
  have names1 : (ys.map ρ).Perm ((List.range ys.length).map (· + 1)) := perm_of_nodup nd' (fun u hu => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    have := one v hv
    have := small (ρ v) (by omega) (List.mem_map.mpr ⟨v, hv, rfl⟩)
    exact List.mem_map.mpr ⟨ρ v - 1, List.mem_range.mpr (by omega), by omega⟩) (by simp)
  have mem1 (v) : v ∈ ys.map ρ ↔ 1 ≤ v ∧ v ≤ ys.length := by
    rw [names1.mem_iff]
    simp only [List.mem_map, List.mem_range]
    exact ⟨fun ⟨w, h1, h2⟩ => by omega, fun h => ⟨v - 1, by omega, by omega⟩⟩
  have inj : ∀ x ∈ ys, ∀ y ∈ ys, ρ x = ρ y → x = y := inj_of_nodup nd'
  have scope : ∀ c ∈ alive cs bs, ∀ l ∈ c, l.natAbs ∈ ys := fun c hc l hl => (hmem _).mpr (w.scope c hc l hl)
  have sc : InScope ys.length ds := by
    intro c hc l hl
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
    have := (mem1 _).mp (List.mem_map.mpr ⟨_, scope d hd k hk, rfl⟩)
    unfold renameWith
    split <;> omega
  refine ⟨ys.length, ds, k, sc, ?_, ?_⟩
  · rw [number, table_models sc nd' mem1, models_rename inj (fun v hv => (one v hv).1) scope,
      models_perm (perm_iff nd w.nodup hmem)]
    exact w.count
  · have k7 := (exec_keeps x7).2
    have f0 : e'[0]? = some F := by
      rw [k7 0 rfl, (exec_keeps x6).2 0 rfl, (exec_keeps x5).2 0 rfl, (exec_keeps x4).2 0 rfl, (exec_keeps x3).2 0 rfl, (exec_keeps x2).2 0 rfl]
      exact h0
    ev [arjun.reduce, f0, (k7 37 rfl).trans ((k46 37 (.inl rfl)).trans h37), (k7 39 rfl).trans p6, (k7 12 rfl).trans r6.factor, cnfValue]

end Cert.Arjun
