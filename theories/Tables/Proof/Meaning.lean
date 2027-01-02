import Tables.Proof.Table
import Arjun.Proof.Admitted
/-
What the definitions in `tables.lib` compute.
-/
namespace Cert.Tables
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Arjun

set_option linter.unusedSimpArgs false

load_library tables

/-! Small functions -/

theorem sign_run (j k : Nat) : tables.sign.call [.int j, .int k] = some (.int (if j.testBit k then 1 else -1)) := by
  have cHas : tables.sign.calls[components.has.pos]? = some components.has.call := rfl
  have run := has_run j k
  unfold tables.sign.call Fn.run tables.sign
  cases h : j.testBit k
  · rw [h] at run
    ev [Stmt.exec, List.replicate, update, Value.put, cHas, run]
  · rw [h] at run
    ev [Stmt.exec, List.replicate, update, Value.put, cHas, run]

theorem truth_run (b : Bool) : tables.truth.call [.bool b] = some (.int (if b then 1 else 0)) := by
  unfold tables.truth.call Fn.run tables.truth
  cases b <;> ev [Stmt.exec, List.replicate, update, Value.put]

theorem before_run {vs : List Int} {k : Nat} (hk : k < vs.length) :
    tables.before.call [ints vs, .int k] = some (.int (if k = 0 then 0 else vs.getD (k - 1) 0)) := by
  unfold tables.before.call Fn.run tables.before
  by_cases h : k = 0
  · subst h
    ev [Stmt.exec, List.replicate, update, Value.put]
  · have e : (k : Int) + -1 = ((k - 1 : Nat) : Int) := by omega
    have g := get_ints (c := vs) (k := k - 1) (by omega)
    have h' : ¬ (k : Int) = 0 := by omega
    ev [Stmt.exec, List.replicate, update, Value.put, h, h', e, g]
    simp [List.getElem?_eq_getElem (show k - 1 < vs.length by omega)]

theorem pattern_run (U : List Int) (j : Nat) : tables.pattern.call [ints U, .int j] = some (ints (pat U j)) := by
  refine (push_loop (List.range U.length) (fun k => .int ((if j.testBit k then 1 else -1) * U.getD k 0)) (E := fun a w => [ints U, .int j, a, w])
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run rfl h) ?_
  · exact places
  · ev []
  · intro k h a
    have h : k < U.length := by simpa using h
    ev [get_ints h, show tables.pattern.calls[tables.sign.pos]? = some tables.sign.call from rfl, sign_run,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  · have : ints (pat U j) = .list ((List.range U.length).map fun k => Value.int ((if j.testBit k then 1 else -1) * U.getD k 0)).toArray := by
      simp [ints, pat, List.map_map]
    rw [this]; rfl

theorem negated_run (c : List Int) : tables.negated.call [ints c] = some (ints (c.map (- ·))) := by
  refine (push_loop c (fun l => .int (-l)) (E := fun a w => [ints c, a, w])
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run rfl h) ?_
  · exact places
  · ev []
  · intro k h a
    ev [get_ints h]
  · have : ints (c.map (- ·)) = .list (c.map fun l => Value.int (-l)).toArray := by simp [ints, List.map_map]
    rw [this]; rfl

/-! `fixedCount` -/

theorem allFixed_run {r : List Bool} {c : List Int} {V : Nat} (hr : r.length = n + 1) (hc : Scope n c) :
    tables.allFixed.call [ints c, .int V, rowValue r] = some (.bool (c.all fun l => V.testBit l.natAbs && lit (ofRow r) l)) := by
  refine (all_loop c (fun l => V.testBit l.natAbs && lit (ofRow r) l) (b := true) (E := fun a w => [ints c, .int V, rowValue r, a, w])
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run rfl h) rfl
  · exact places
  · ev []
  · intro k h b
    have := hc _ (List.getElem_mem h)
    ev [get_ints h, show tables.allFixed.calls[components.fixes.pos]? = some components.fixes.call from rfl, fixes_run hr this.2]

/-- The clauses in `K` are true because of variables in `V`, and the literals of `A` are true, with their variables in `V`. -/
def fixedB (cs : List (List Int)) (V K : Nat) (A : List Int) (σ : Assignment) : Bool :=
  settledB cs V K σ && A.all fun l => V.testBit l.natAbs && lit σ l

theorem fixedB_iff {cs : List (List Int)} {V K : Nat} {A : List Int} {σ : Assignment} (hc : InScope n cs) (hA : Scope n A) :
    fixedB cs V K A σ = true ↔ Settled cs n V K σ ∧ ∀ l ∈ A, In n V l.natAbs ∧ lit σ l = true := by
  simp only [fixedB, Bool.and_eq_true, settledB_iff hc, List.all_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun l hl => ⟨⟨by have := (hA l hl).1; omega, (hA l hl).2, (h2 l hl).1⟩, (h2 l hl).2⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun l hl => ⟨(h2 l hl).1.2.2, (h2 l hl).2⟩⟩

def wayAB (cs : List (List Int)) (n V W K : Nat) (A : List Int) (b : List Bool) : Bool :=
  (table n).any fun r => fixedB cs V K A (ofRow r) && decide (cut n W (ofRow r) = b)

theorem fixedWay_run {b : List Bool} {cs : List (List Int)} {V W K : Nat} {A : List Int} (hc : InScope n cs) (hA : Scope n A) :
    tables.fixedWay.call [cnfValue n cs, .int V, .int W, .int K, ints A, rowsValue (table n), rowValue b] = some (.bool (wayAB cs n V W K A b)) := by
  refine (any_loop (table n) (fun r => fixedB cs V K A (ofRow r) && decide (cut n W (ofRow r) = b))
    (E := fun a w => [cnfValue n cs, .int V, .int W, .int K, ints A, rowsValue (table n), rowValue b, a, w])
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run rfl h) rfl
  · exact places
  · ev []
  · intro k h a
    have hm := List.getElem_mem h
    ev [get_rows h, show tables.fixedWay.calls[components.settled.pos]? = some components.settled.call from rfl, settled_run (table_length hm) hc,
      show tables.fixedWay.calls[tables.allFixed.pos]? = some tables.allFixed.call from rfl, allFixed_run (table_length hm) hA,
      show tables.fixedWay.calls[components.restrict.pos]? = some components.restrict.call from rfl, restrict_run hm, row_inj, fixedB]

theorem fixedCount_run {cs : List (List Int)} {V W K : Nat} {A : List Int} (hc : InScope n cs) (hA : Scope n A) :
    tables.fixedCount.call [cnfValue n cs, .int V, .int W, .int K, ints A] = some (.int ((table n).countP (wayAB cs n V W K A))) := by
  refine (count_loop (table n) (wayAB cs n V W K A)
    (E := fun a w => [cnfValue n cs, .int V, .int W, .int K, ints A, rowsValue (table n), a, w])
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run (e := [cnfValue n cs, .int V, .int W, .int K, ints A, rowsValue (table n), .int 0, .int 0]) ?_ (seq_run rfl h)) rfl
  · exact places
  · ev []
  · intro k h a
    ev [get_rows h, show tables.fixedCount.calls[tables.fixedWay.pos]? = some tables.fixedWay.call from rfl, fixedWay_run hc hA]
  · rw [exec_put]; ev [tables.fixedCount, List.replicate, show tables.fixedCount.calls[cnf.assignments.pos]? = some cnf.assignments.call from rfl, assignments_run]

/-- As `lower_of`, with literals. -/
theorem lowerA_of {cs n O V K A k} {p : List Bool → Bool}
    (hp : ∀ b ∈ table n, p b = true → ∃ r ∈ table n, (Settled cs n V K (ofRow r) ∧ ∀ l ∈ A, In n V l.natAbs ∧ lit (ofRow r) l = true) ∧
      cut n (V &&& O) (ofRow r) = b)
    (h : k ≤ (table n).countP p) : Lower cs n O V K A k := by
  classical
  rw [List.countP_eq_length_filter] at h
  have sub {r} (hr : r ∈ ((table n).filter p).take k) := List.mem_filter.mp (List.mem_of_mem_take hr)
  let g (b : List Bool) : Assignment :=
    if h : ∃ r ∈ table n, (Settled cs n V K (ofRow r) ∧ ∀ l ∈ A, In n V l.natAbs ∧ lit (ofRow r) l = true) ∧ cut n (V &&& O) (ofRow r) = b
    then ofRow h.choose else fun _ => false
  have hg {b} (hb : b ∈ ((table n).filter p).take k) :
      (Settled cs n V K (g b) ∧ ∀ l ∈ A, In n V l.natAbs ∧ lit (g b) l = true) ∧ cut n (V &&& O) (g b) = b := by
    have := hp b (sub hb).1 (sub hb).2
    simp only [g, this, ↓reduceDIte]
    exact this.choose_spec.2
  refine ⟨(((table n).filter p).take k).map g, by simp; omega, ?_, ?_⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (((table_nodup n).filter p).sublist (List.take_sublist _ _))
    intro r s hr hs hne ha
    have := cut_agree ha
    rw [(hg hr).2, (hg hs).2] at this
    exact hne this
  · intro τ hτ
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hτ
    exact (hg hb).1

/-- As `of_lower`, with literals. -/
theorem of_lowerA {cs n O V K A k} {p : List Bool → Bool}
    (hp : ∀ r ∈ table n, Settled cs n V K (ofRow r) → (∀ l ∈ A, In n V l.natAbs ∧ lit (ofRow r) l = true) → p (cut n (V &&& O) (ofRow r)) = true)
    (h : Lower cs n O V K A k) : k ≤ (table n).countP p := by
  obtain ⟨L, rfl, hd, h⟩ := h
  refine distinct_rows hd fun τ hτ => ?_
  obtain ⟨r, hr, e⟩ := table_all n τ
  rw [show cut n (V &&& O) τ = cut n (V &&& O) (ofRow r) from cut_agree fun v hv => (e v hv.1 hv.2.1).symm]
  refine hp r hr ((h τ hτ).1.keep fun v hv => ⟨hv, e v hv.1 hv.2.1⟩) fun l hl => ?_
  obtain ⟨h1, h2⟩ := (h τ hτ).2 l hl
  exact ⟨h1, by rw [lit_agree (e _ h1.1 h1.2.1), h2]⟩

theorem lowerA_iff {n O V K k : Nat} {cs : List (List Int)} {A : List Int} (hc : InScope n cs) (hA : Scope n A) :
    k ≤ (table n).countP (wayAB cs n V (V &&& O) K A) ↔ Lower cs n O V K A k := by
  have way {b : List Bool} : wayAB cs n V (V &&& O) K A b = true ↔
      ∃ r ∈ table n, (Settled cs n V K (ofRow r) ∧ ∀ l ∈ A, In n V l.natAbs ∧ lit (ofRow r) l = true) ∧ cut n (V &&& O) (ofRow r) = b := by
    simp [wayAB, fixedB_iff hc hA]
  exact ⟨lowerA_of fun b _ h => way.mp h, of_lowerA fun r hr h h' => way.mpr ⟨r, hr, ⟨h, h'⟩, rfl⟩⟩

/-! The entries -/

theorem scope_pat {n U} (hU : Asc n U) (j : Nat) : Scope n (pat U j) := fun l hl => by
  have := pat_in hU hl
  exact ⟨by have := this.1; omega, this.2.1⟩

theorem scope_neg {n : Nat} {A : List Int} (h : Scope n A) : Scope n (A.map (- ·)) := fun l hl => by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
  have := h m hm
  exact ⟨by omega, by rw [Int.natAbs_neg]; exact this.2⟩

theorem clause_neg {n : Nat} {A : List Int} (h : Scope n A) (σ : Assignment) :
    clause σ (A.map (- ·)) = false ↔ ∀ l ∈ A, lit σ l = true := by
  simp only [clause, List.any_eq_false, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h' l hl
    have := h' l hl
    rw [lit_neg (h l hl).1] at this
    simpa using this
  · intro h' l hl
    rw [lit_neg (h l hl).1, h' l hl]
    simp

/-- The check of one entry, as it is computed. -/
def entryB (cs : List (List Int)) (n S O V : Nat) (U : List Int) (K j : Nat) (m : Int) : Bool :=
  (!decide (m < ((table n).countP (extB cs n (V &&& S) ((pat U j).map (- ·))) : Nat))) &&
    !decide (((table n).countP (wayAB cs n V (V &&& O) K (pat U j)) : Nat) < m)

theorem entryHolds_run {cs : List (List Int)} {S O V K j : Nat} {U : List Int} {m : Int} (hc : InScope n cs) (hU : Asc n U) :
    tables.entryHolds.call [cnfValue n cs, .int S, .int O, .int V, ints U, .int K, .int j, .int m] =
      some (.bool (entryB cs n S O V U K j m)) := by
  have cExtendableCount : tables.entryHolds.calls[components.extendableCount.pos]? = some components.extendableCount.call := rfl
  have cPattern : tables.entryHolds.calls[tables.pattern.pos]? = some tables.pattern.call := rfl
  have cNegated : tables.entryHolds.calls[tables.negated.pos]? = some tables.negated.call := rfl
  have cFixedCount : tables.entryHolds.calls[tables.fixedCount.pos]? = some tables.fixedCount.call := rfl
  have hA := scope_pat hU j
  unfold tables.entryHolds.call Fn.run tables.entryHolds
  ev [Stmt.exec, List.replicate, update, Value.put, cExtendableCount, cPattern, cNegated, cFixedCount, pattern_run, negated_run, extendableCount_run hc (scope_neg hA),
    fixedCount_run hc hA, entryB]

theorem entry_iff {cs : List (List Int)} {n S O V K j m : Nat} {U : List Int} (hc : InScope n cs) (hU : Asc n U) :
    entryB cs n S O V U K j m = true ↔
      Upper n (V &&& S) (fun σ => cnf σ cs = true ∧ Holds U j σ) m ∧ Lower cs n O V K (pat U j) m := by
  have hA := scope_pat hU j
  have e1 : Upper n (V &&& S) (fun σ => cnf σ cs = true ∧ Holds U j σ) m ↔
      Upper n (V &&& S) (fun σ => cnf σ cs = true ∧ clause σ ((pat U j).map (- ·)) = false) m :=
    ⟨fun h => h.weaken fun σ hσ => ⟨hσ.1, (clause_neg hA σ).mp hσ.2⟩, fun h => h.weaken fun σ hσ => ⟨hσ.1, (clause_neg hA σ).mpr hσ.2⟩⟩
  rw [e1, ← upper_iff hc (scope_neg hA), ← lowerA_iff hc hA]
  simp only [entryB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Int.not_lt, Int.ofNat_le]

/-- The check of all entries. -/
def entriesB (cs : List (List Int)) (n S O V : Nat) (U : List Int) (K : Nat) (ms : List Int) : Bool :=
  (List.range ms.length).all fun j => entryB cs n S O V U K j (ms.getD j 0)

theorem entriesHold_run {cs : List (List Int)} {S O V K : Nat} {U : List Int} {ms : List Int} (hc : InScope n cs) (hU : Asc n U) :
    tables.entriesHold.call [cnfValue n cs, .int S, .int O, .int V, ints U, .int K, ints ms] = some (.bool (entriesB cs n S O V U K ms)) := by
  refine (all_loop (List.range ms.length) (fun j => entryB cs n S O V U K j (ms.getD j 0)) (b := true)
    (E := fun a w => [cnfValue n cs, .int S, .int O, .int V, ints U, .int K, ints ms, a, w])
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run rfl h) rfl
  · exact places
  · ev []
  · intro k h b
    have h : k < ms.length := by simpa using h
    ev [get_ints h, show tables.entriesHold.calls[tables.entryHolds.pos]? = some tables.entryHolds.call from rfl, entryHolds_run hc hU,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- All entries are right, for numbers that are not negative. -/
theorem entries_iff {cs : List (List Int)} {n S O V K : Nat} {U : List Int} {ns : List Nat} (hc : InScope n cs) (hU : Asc n U)
    (hs : ns.length = 2 ^ U.length) : entriesB cs n S O V U K (ns.map Int.ofNat) = true ↔ TableOk cs n S O V U K ns := by
  simp only [entriesB, List.all_eq_true, List.mem_range, List.length_map]
  constructor
  · intro h
    refine ⟨hs, fun j hj => ?_, fun j hj => ?_⟩
    · have := h j hj
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj] at this
      exact ((entry_iff hc hU).mp this).1
    · have := h j hj
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj] at this
      exact ((entry_iff hc hU).mp this).2
  · intro h j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
    exact (entry_iff hc hU).mpr ⟨h.upper j hj, h.lower j hj⟩

/-- Numbers that pass the check are not negative. -/
theorem entries_nat {cs : List (List Int)} {n S O V K : Nat} {U : List Int} {ms : List Int} (h : entriesB cs n S O V U K ms = true) :
    ∃ ns : List Nat, ms = ns.map Int.ofNat := by
  have pos : ∀ m ∈ ms, 0 ≤ m := by
    intro m hm
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    have := List.all_eq_true.mp h j (List.mem_range.mpr hj)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at this
    simp only [entryB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Int.not_lt] at this
    omega
  refine ⟨ms.map Int.toNat, ?_⟩
  rw [List.map_map]
  exact (List.map_id ms).symm.trans (List.map_congr_left fun m hm => (Int.toNat_of_nonneg (pos m hm)).symm)

/-! `ascending` -/

def ascB (n : Int) (vs : List Int) : Bool :=
  (List.range vs.length).all fun k => decide ((if k = 0 then 0 else vs.getD (k - 1) 0) < vs.getD k 0) && !decide (n < vs.getD k 0)

theorem ascending_run (n : Int) (vs : List Int) : tables.ascending.call [.int n, ints vs] = some (.bool (ascB n vs)) := by
  refine (all_loop (List.range vs.length) (fun k => decide ((if k = 0 then 0 else vs.getD (k - 1) 0) < vs.getD k 0) && !decide (n < vs.getD k 0))
    (b := true) (E := fun a w => [.int n, ints vs, a, w])
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run rfl h) rfl
  · exact places
  · ev []
  · intro k h b
    have h : k < vs.length := by simpa using h
    ev [get_ints h, show tables.ascending.calls[tables.before.pos]? = some tables.before.call from rfl, before_run h,
      List.getD_eq_getElem?_getD (l := vs) (i := k), List.getElem?_eq_getElem h]

theorem ascB_iff {n : Nat} {vs : List Int} : ascB n vs = true ↔ Asc n vs := by
  simp only [ascB, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    Int.not_lt, Asc]
  constructor
  · intro h k hk
    have := h k hk
    rwa [List.getD_eq_getElem?_getD (l := vs) (i := k), List.getElem?_eq_getElem hk, Option.getD_some] at this
  · intro h k hk
    rw [List.getD_eq_getElem?_getD (l := vs) (i := k), List.getElem?_eq_getElem hk, Option.getD_some]
    exact h k hk

end Cert.Tables
