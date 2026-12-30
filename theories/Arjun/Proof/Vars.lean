import Arjun.Proof.Steps
/-
The parts of `reduce` that define a new variable, and remove one that is in no clause.
-/
namespace Cert.Arjun
open Cert Cert.Count Cert.Cnf Cert.Components

set_option linter.unusedSimpArgs false

variable {C : Calls}

def gateBody : Stmt := (roundBody.nth 1).round
def freeBody : Stmt := (roundBody.nth 4).round

/-! What variable `s` holds after `s := e` -/

theorem set_get {s : Nat} {x : Expr} {e e' : Env} {v} (h : (Stmt.set s noPath x).exec C e = some e') (hx : x.eval C e = some v)
    (hl : s < e.length) : e'[s]? = some v := by
  obtain ⟨u, hu, rfl⟩ := set_some h
  rw [List.getElem?_set_self hl, ← hu, hx]

theorem not_false {a : Expr} {env} (h : (Expr.op1 .not a).eval C env = some (.bool false)) : a.eval C env = some (.bool true) := by
  obtain ⟨x, hx, h⟩ := op1_some h
  match x with
  | .bool true => exact hx
  | .bool false => cases h
  | .int _ => cases h
  | .list _ => cases h

theorem cast_ite (p : Prop) [Decidable p] : ((if p then 1 else 0 : Nat) : Int) = if p then 1 else 0 := by split <;> rfl

def gateValue (on : Int) (ls : List Int) : Value := .list #[.int on, ints ls]

theorem gate_some {N n : Nat} {cs bs xs k} {e e' : Env} {on : Int} {ls : List Int} (h0 : State N n cs bs xs k e)
    (hi : (Expr.op2 .get (.op2 .get (.var 16) (.const (.int 0))) (.var 8)).eval C e = some (gateValue on ls))
    (h : gateBody.exec C e = some e') : Done N n e' := by
  obtain ⟨r, w⟩ := h0
  have hlen := r.len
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
  have r2 := r1.aside h2 rfl
  have r3 := r2.aside h3 rfl
  have r4 := r3.aside h4 rfl
  have x1 : e1[17]? = some (.int on) := set_get h1 (by rw [eval_op2 hi (eval_const _ _)]; rfl) (by omega)
  have x2 : e2[17]? = some (.int on) := ((exec_keeps h2).2 17 rfl).trans x1
  have x3 : e3[17]? = some (.int on) := ((exec_keeps h3).2 17 rfl).trans x2
  have x4 : e4[17]? = some (.int on) := ((exec_keeps h4).2 17 rfl).trans x3
  have l2 : e2[18]? = some (ints ls) := by
    have k := (exec_keeps h1).2
    refine set_get h2 ?_ (by rw [r1.len]; omega)
    have hi' : (Expr.op2 .get (.op2 .get (.var 16) (.const (.int 0))) (.var 8)).eval C e1 = some (gateValue on ls) := by
      rw [← hi]; simp only [Expr.eval, k 16 rfl, k 8 rfl]
    rw [eval_op2 hi' (eval_const _ _)]; rfl
  have l4 : e4[18]? = some (ints ls) := ((exec_keeps h4).2 18 rfl).trans (((exec_keeps h3).2 18 rfl).trans l2)
  have w4 := abs_some h4 x3 (set_get h3 ((eval_var _ _).trans x2) (by rw [r2.len]; omega)) (by rw [r3.len]; omega)
  obtain ⟨hq, rfl⟩ := require_some h5
  obtain ⟨hq1, hq2⟩ := and_true hq
  obtain ⟨m, em, hm, hu⟩ := r4.getUsed (not_true hq2) ((eval_var _ _).trans w4)
  cases Int.ofNat.inj em
  have hnew : on.natAbs ∉ xs := fun h => by cases hu.mpr h
  have hon : on ≠ 0 := by
    obtain ⟨a, b, ha, hb, hlt⟩ := lt_eval hq1
    cases ha
    cases (eval_var _ _).symm.trans hb |>.symm.trans w4 |> Option.some.inj
    have := hlt.mp rfl; omega
  have r6 := r4.aside h6 rfl
  have x6 : e6[17]? = some (.int on) := ((exec_keeps h6).2 17 rfl).trans x4
  have l6 : e6[18]? = some (ints ls) := ((exec_keeps h6).2 18 rfl).trans l4
  have g6 : e6[20]? = some (ints [on]) := set_get h6 (by ev [x4, ints]) (by rw [r4.len]; omega)
  have w6 : e6[19]? = some (.int on.natAbs) := ((exec_keeps h6).2 19 rfl).trans w4
  have p := loop_keeps (n := ls.length) (fun j e =>
      Regs n (cs ++ (ls.take j).map fun l => [-on, l]) (bs ++ List.replicate j true)
        (fun l => tallies cs bs l + (ls.take j).count l + ((ls.take j).map (- ·)).count l) xs k e ∧
      e[20]? = some (ints (on :: (ls.take j).map (- ·))) ∧ ∀ i (h : i < ls.length), i < j → ls[i].natAbs ∈ xs) h7
    (by rw [eval_op1 ((eval_var _ _).trans l6), len_ints]) (by rw [r6.len]; omega)
    ⟨by simpa using r6, by simpa using g6, fun i _ h => absurd h (Nat.not_lt_zero i)⟩ (by
      rintro j e e' hj hle hk i9 ⟨e0, ⟨hr, hg, hin⟩, h0⟩ h
      have hr := hr.same (e' := e) (by rw [hle, r6.len, hr.len]) fun i hi => h0 i (by omega)
      have hg := (h0 20 (by omega)).trans hg
      have hx := (hk 17 rfl).trans x6
      have hls := (hk 18 rfl).trans l6
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨e2, h2, h⟩ := seq_some h
      obtain ⟨e3, h3, h⟩ := seq_some h
      obtain ⟨e4, h4, h⟩ := seq_some h
      obtain ⟨e5, h5, h⟩ := seq_some h
      obtain ⟨e6, h6, h⟩ := seq_some h
      obtain ⟨e7, h7, h⟩ := seq_some h
      obtain ⟨e8, h8, h9⟩ := seq_some h
      have r1 := hr.aside h1 rfl
      have r2 := r1.aside h2 rfl
      have r3 := r2.aside h3 rfl
      have y1 : e1[21]? = some (.int ls[j]) := set_get h1 (by
        rw [eval_op2 ((eval_var _ _).trans hls) ((eval_var _ _).trans i9), get_ints hj]) (by rw [hr.len]; omega)
      have y2 : e2[21]? = some (.int ls[j]) := ((exec_keeps h2).2 21 rfl).trans y1
      have y3 : e3[21]? = some (.int ls[j]) := ((exec_keeps h3).2 21 rfl).trans y2
      have v3 := abs_some h3 y2 (set_get h2 ((eval_var _ _).trans y1) (by rw [r1.len]; omega)) (by rw [r2.len]; omega)
      obtain ⟨hq, rfl⟩ := require_some h4
      obtain ⟨m, em, -, hm⟩ := r3.getUsed hq ((eval_var _ _).trans v3)
      have hm := hm.mp rfl
      rw [← Int.ofNat.inj em] at hm
      have hx3 : e4[17]? = some (.int on) := ((exec_keeps h3).2 17 rfl).trans (((exec_keeps h2).2 17 rfl).trans (((exec_keeps h1).2 17 rfl).trans hx))
      have r5 := r3.pushCs (c := [-on, ls[j]]) (by ev [hx3, y3, ints]) h5
      have r6 := r5.pushLive h6
      have y6 : e6[21]? = some (.int ls[j]) := ((exec_keeps h6).2 21 rfl).trans (((exec_keeps h5).2 21 rfl).trans y3)
      have r7 := r6.addNum h7 (m := ls[j]) (d := 1) (by ev [r6.top, y6]) (by ev [])
      have y7 : e7[21]? = some (.int ls[j]) := ((exec_keeps h7).2 21 rfl).trans y6
      have r8 := r7.addNum h8 (m := -ls[j]) (d := 1) (by ev [r7.top, y7]) (by ev [])
      have y8 : e8[21]? = some (.int ls[j]) := ((exec_keeps h8).2 21 rfl).trans y7
      have g8 : e8[20]? = some (ints (on :: (ls.take j).map (- ·))) := by
        rw [(exec_keeps h8).2 20 rfl, (exec_keeps h7).2 20 rfl, (exec_keeps h6).2 20 rfl, (exec_keeps h5).2 20 rfl,
          (exec_keeps h3).2 20 rfl, (exec_keeps h2).2 20 rfl, (exec_keeps h1).2 20 rfl]; exact hg
      have r9 := r8.aside h9 rfl
      refine ⟨?_, ?_, fun i hi hij => ?_⟩
      · rw [List.take_succ_eq_append_getElem hj, List.map_append, ← List.append_assoc, List.replicate_succ', ← List.append_assoc]
        refine r9.congr fun l => ?_
        simp only [List.map_append, List.count_append, List.map_cons, List.map_nil, List.count_singleton, beq_iff_eq]
        simp only [Int.natCast_add, cast_ite]; omega
      · obtain ⟨v, hv, rfl⟩ := push_some h9 g8
        have : v = .int (-ls[j]) := by ev_at hv [y8]; exact hv.symm
        subst this
        rw [List.getElem?_set_self (by rw [r8.len]; omega), List.take_succ_eq_append_getElem hj]
        simp only [ints, List.map_append, List.map_cons, List.map_nil, List.push_toArray, List.cons_append]
      · by_cases e : i = j
        · subst e; exact hm
        · exact hin i hi (by omega))
  obtain ⟨r7, g7, hin⟩ := p
  rw [List.take_length] at r7 g7
  have hin : ∀ l ∈ ls, l.natAbs ∈ xs := fun l hl => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl; exact hin i hi hi
  have r8 := r7.pushCs ((eval_var _ _).trans g7) h8
  have r9 := r8.pushLive h9
  have x9 : e9[17]? = some (.int on) := by
    rw [(exec_keeps h9).2 17 rfl, (exec_keeps h8).2 17 rfl, (exec_keeps h7).2 17 rfl]; exact x6
  have r10 := r9.addNum h10 (m := on) (d := 1) (by ev [r9.top, x9]) (by ev [])
  have x10 : e10[17]? = some (.int on) := ((exec_keeps h10).2 17 rfl).trans x9
  have l10 : e10[18]? = some (ints ls) := by
    rw [(exec_keeps h10).2 18 rfl, (exec_keeps h9).2 18 rfl, (exec_keeps h8).2 18 rfl, (exec_keeps h7).2 18 rfl]; exact l6
  have r11 := r10.addNum h11 (m := -on) (d := ls.length) (by ev [r10.top, x10]) (by ev [l10])
  have w11 : e11[19]? = some (.int on.natAbs) := by
    rw [(exec_keeps h11).2 19 rfl, (exec_keeps h10).2 19 rfl, (exec_keeps h9).2 19 rfl, (exec_keeps h8).2 19 rfl, (exec_keeps h7).2 19 rfl]
    exact w6
  have r12 := r11.putUsed (xs' := on.natAbs :: xs) h12 ((eval_var _ _).trans w11) hm (by simp) (fun w hw => by simp [hw])
  have ec : cs ++ (ls.map fun l => [-on, l]) ++ [on :: ls.map (- ·)] = cs ++ defines on ls := by simp [defines]
  have eb : bs ++ List.replicate ls.length true ++ [true] = bs ++ List.replicate (defines on ls).length true := by
    simp [defines, List.replicate_succ']
  rw [ec, eb] at r12
  have ha : alive (cs ++ defines on ls) (bs ++ List.replicate (defines on ls).length true) = alive cs bs ++ defines on ls := by
    rw [alive_append _ _ w.same, alive_all]
  have hz (l) (hl : l ∈ ls) : l ≠ 0 := by have := w.range _ (hin l hl); omega
  refine ⟨_, _, _, k, r12.congr fun l => ?_, by simp [w.same], List.nodup_cons.mpr ⟨hnew, w.nodup⟩, fun v hv => ?_, fun c hc l hl => ?_, ?_⟩
  · simp only [tallies, ha, tally_append, tally_defines, List.count_singleton, beq_iff_eq]
    split <;> split <;> simp <;> omega
  · rcases List.mem_cons.mp hv with rfl | hv
    · omega
    · exact w.range v hv
  · rw [ha] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact List.mem_cons_of_mem _ (w.scope c hc l hl)
    · simp only [defines, List.mem_append, List.mem_map, List.mem_singleton] at hc
      rcases hc with ⟨m, hm, rfl⟩ | rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · rw [Int.natAbs_neg]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hin _ hm)
      · rcases List.mem_cons.mp hl with rfl | hl
        · exact List.mem_cons_self
        · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
          rw [Int.natAbs_neg]; exact List.mem_cons_of_mem _ (hin _ hm)
  · rw [ha, models_gate hon hnew w.scope fun l hl => ⟨hz l hl, hin l hl⟩]; exact w.count

/-- No clause has `x`, by the numbers in `num`. -/
theorem absent {L : List (List Int)} {x : Nat} (h1 : tally L x = 0) (h2 : tally L (-(x : Int)) = 0) : ∀ c ∈ L, ∀ l ∈ c, l.natAbs ≠ x := by
  intro c hc l hl e
  rcases (by omega : l = x ∨ l = -(x : Int)) with rfl | rfl
  · exact tally_zero h1 c hc hl
  · exact tally_zero h2 c hc hl

/-- `num[n + m] == 0` -/
theorem Regs.zero {n cs bs T xs k} {e : Env} (r : Regs n cs bs T xs k e) {p : Expr} {m : Int}
    (h : (Expr.op2 .eq (.op2 .get (.var 7) p) (.const (.int 0))).eval C e = some (.bool true)) (hp : p.eval C e = some (.int (n + m))) :
    T m = 0 := by
  obtain ⟨z, h1, h2⟩ := eq_true h
  cases h2
  exact (Value.int.inj (r.getNum h1 hp).2).symm

theorem Right.erase {N n cs bs xs k} (w : Right N n cs bs xs k) {x : Nat} {v : Nat} : v ∈ xs.erase x ↔ v ≠ x ∧ v ∈ xs :=
  w.nodup.mem_erase_iff

theorem free_some {N n : Nat} {cs bs xs k} {e e' : Env} {x : Int} (h0 : State N n cs bs xs k e)
    (hi : (Expr.op2 .get (.op2 .get (.var 16) (.const (.int 3))) (.var 8)).eval C e = some (.int x))
    (h : freeBody.exec C e = some e') : Done N n e' := by
  obtain ⟨r, w⟩ := h0
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨e2, h2, h⟩ := seq_some h
  obtain ⟨e3, h3, h4⟩ := seq_some h
  have r1 := r.aside h1 rfl
  have x1 := set_get h1 hi (by rw [r.len]; omega)
  obtain ⟨hq, rfl⟩ := require_some h2
  obtain ⟨hq, z2⟩ := and_true hq
  obtain ⟨hq, z1⟩ := and_true hq
  obtain ⟨-, hu⟩ := and_true hq
  obtain ⟨x, rfl, hxn, hx⟩ := r1.getUsed hu ((eval_var _ _).trans x1)
  have hx := hx.mp rfl
  have z1 := r1.zero z1 (m := x) (by ev [r1.top, x1])
  have z2 := r1.zero z2 (m := -x) (by ev [r1.top, x1])
  have hno := absent (L := alive cs bs) (x := x) (by simpa [tallies] using z1) (by simpa [tallies] using z2)
  have r3 := r1.putUsed (xs' := xs.erase x) h3 ((eval_var _ _).trans x1) hxn (by simp [w.erase]) (fun v hv => by simp [w.erase, hv])
  have r4 : Regs n cs bs (tallies cs bs) (xs.erase x) (2 * k) e' := by
    obtain ⟨v, hv, rfl⟩ := set_some h4
    rw [eval_op2 (eval_const _ _) ((eval_var _ _).trans r3.factor), op_mul] at hv
    cases hv
    have := r3.setFactor (2 * k)
    simpa using this
  refine ⟨cs, bs, _, 2 * k, r4, w.same, w.nodup.erase _, fun v hv => w.range v (w.erase.mp hv).2,
    fun c hc l hl => w.erase.mpr ⟨hno c hc l hl, w.scope c hc l hl⟩, ?_⟩
  rw [w.count, models_perm (List.perm_cons_erase hx), models_free (fun h => (w.erase.mp h).1 rfl) hno]
  ac_rfl

end Cert.Arjun
