import Horn.Proof.Meaning
/-
What `horned` computes, the loop of the invariant of `Horn` over all assignments, and what the checks of the data say.
-/
namespace Cert.Horn
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Diagrams

set_option linter.unusedSimpArgs false

variable {C : Calls}

/-! Numbers below 0 where the checks want none -/

theorem gatesOk_neg (n : Nat) (lit : List Int) {G : Int} (hG : G < 0) :
    horn.gatesOk.call [.int n, ints lit, .int G] = some (.bool false) := by
  refine call_run (seq_run (e := [.int n, ints lit, .int G, .bool false, .int 0]) ?_ (ite_no rfl rfl)) rfl
  rw [exec_put]; ev [horn.gatesOk, List.replicate, hG, bit_succ]

theorem gateShaped_neg (n : Int) (lit fix : List Int) {out K : Int} (func up : List Int) (size : Int) (ps : List RPart)
    (hneg : out < 0 ∨ K < 0) :
    horn.gateShaped.call [.int n, ints lit, ints fix, .int out, .int K, ints func, ints up, .int size, partsV ps] = some (.bool false) := by
  refine call_run (seq_run (e := [.int n, ints lit, ints fix, .int out, .int K, ints func, ints up, .int size, partsV ps, .bool false,
    .int 0, .int 0, .int 0]) ?_ (ite_no rfl rfl)) rfl
  rw [exec_put]
  rcases hneg with h | h <;> ev [horn.gateShaped, List.replicate, h]

/-! What the checks of the data say -/

theorem all_range {p : Nat → Bool} {n : Nat} (h : (List.range n).all p = true) {i : Nat} (hi : i < n) : p i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

theorem gatesOkB_facts {n : Nat} {lit : List Int} {G : Nat} (h : gatesOkB n lit G = true) :
    lit.length = n + 1 ∧ iget lit 0 = 0 ∧
      ∀ v ≤ n, (iget lit v = 0 ∨ iget lit v = v ∨ iget lit v = -(v : Int)) ∧ (G.testBit v = !decide (iget lit v = 0)) := by
  simp only [gatesOkB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hl, -⟩, h0⟩, ha⟩ := h
  have hl' : lit.length = n + 1 := by omega
  refine ⟨hl', h0, fun v hv => ?_⟩
  have := all_range ha (i := v) (by omega)
  simp only [gateB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
  exact ⟨by rcases this.1 with (h | h) | h <;> simp [h], this.2⟩

/-- The gates are variables 1 to n, so the mask of the variables keeps them all. -/
theorem gates_full {n : Nat} {lit : List Int} {G : Nat} (h : gatesOkB n lit G = true) : G &&& full n = G := by
  have hG : G < 2 ^ (n + 1) := by
    simp only [gatesOkB, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.2
  obtain ⟨-, h0, ha⟩ := gatesOkB_facts h
  apply Nat.eq_of_testBit_eq; intro v
  rw [Nat.testBit_and, full_bit]
  by_cases hv : v = 0
  · subst hv; rw [(ha 0 (by omega)).2, h0]; simp
  · by_cases hn : v ≤ n
    · simp [show 1 ≤ v by omega, hn]
    · have : G.testBit v = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hG (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [this]

theorem iget_abs {n : Nat} {lit : List Int} {G : Nat} (h : gatesOkB n lit G = true) (v : Nat) : (iget lit v).natAbs ≤ n := by
  obtain ⟨hl, -, hv⟩ := gatesOkB_facts h
  by_cases hvn : v ≤ n
  · rcases (hv v hvn).1 with e | e | e <;> rw [e] <;> omega
  · have : iget lit v = 0 := by simp [iget, List.getD_eq_getElem?_getD, List.getElem?_eq_none (show lit.length ≤ v by omega)]
    rw [this]; omega

theorem forcingOkB_facts {n : Nat} {cs : List (List Int)} {lit : List Int} {forcing : List (List Int)} {order place : List Int}
    (h : forcingOkB n cs lit forcing order place = true) :
    forcing.length = n + 1 ∧ place.length = n + 1 ∧ (∀ k < order.length, 0 < iget order k ∧ iget order k ≤ n) ∧
      ∀ v ≤ n, ∀ j ∈ lget forcing v, 0 ≤ j ∧ j < cs.length := by
  simp only [forcingOkB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨-, hf⟩, hp⟩, ho⟩, hb⟩ := h
  refine ⟨by omega, by omega, fun k hk => ?_, fun v hv j hj => ?_⟩
  · have := all_range ho hk
    unfold orderB at this
    split at this
    · assumption
    · cases this
  · have := all_range hb (i := v) (by omega)
    unfold forcedByB at this
    have hne : 0 < (lget forcing v).length := List.length_pos_of_mem hj
    rw [ite_eq_left hne, Bool.and_eq_true, List.all_eq_true] at this
    have := this.2 j hj
    unfold clauseOkB at this
    split at this
    · assumption
    · cases this

theorem gateShapedB_facts {n : Nat} {lit fix : List Int} {out : Nat} {func up : List Int} {size : Nat} {ps : List RPart}
    (h : gateShapedB n lit fix out func up size ps = true) :
    lit.length = n + 1 ∧ fix.length = n + 1 ∧ func.length = n + 1 ∧ up.length = n + 1 ∧ 2 ≤ size ∧ out < size ∧
      (∀ v ≤ n, 0 ≤ iget func v ∧ iget func v < size ∧ 0 ≤ iget up v ∧ iget up v < size ∧
        (iget fix v = 0 ∨ (iget fix v = v ∨ iget fix v = -(v : Int)) ∧ iget lit v = 0)) ∧
      ∀ p < ps.length, 0 ≤ (pget ps p).vars ∧ 0 ≤ (pget ps p).clauseSet ∧ 0 ≤ (pget ps p).bad ∧ (pget ps p).bad < size := by
  simp only [gateShapedB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hf⟩, hp⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, fun v hv => ?_, fun p hp' => ?_⟩
  · have := all_range hf (i := v) (by omega)
    simp only [funcB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at this
    omega
  · have := all_range hp hp'
    simp only [partB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at this
    omega

/-- The nodes of a Horn form a diagram. -/
theorem nodesOkB_shaped {n : Nat} {lit : List Int} {ds : List Raw} (h : nodesOkB n lit ds 0 = true) (h2 : 2 ≤ ds.length) :
    shapedB n ds = true := by
  refine (Bool.and_eq_true _ _).mpr ⟨by simpa using h2, List.all_eq_true.mpr fun i hi => ?_⟩
  have hi : i < ds.length := by simpa using hi
  have := all_range h (i := i) (by omega)
  simp only [Nat.zero_add] at this
  have e : ds.getD i (0, 0, 0) = rget ds i := rfl
  rw [e]
  unfold nodeOkB at this
  unfold nodeB
  split
  · simpa [*] using this
  · rename_i h2'
    rw [ite_eq_right h2'] at this
    split at this
    · rename_i hc; simp [hc]
    · cases this

/-- The nodes test no gate. -/
theorem nodesOkB_free {n : Nat} {lit : List Int} {ds : List Raw} (h : nodesOkB n lit ds 0 = true) {i : Nat} (hi : i < ds.length)
    (h2 : 2 ≤ i) : iget lit (rget ds i).1.toNat = 0 := by
  have := all_range h (i := i) (by omega)
  simp only [Nat.zero_add] at this
  unfold nodeOkB at this
  rw [ite_eq_right (by omega)] at this
  split at this
  · simpa using this
  · cases this

/-! The row lemmas -/

theorem get_vals_int {ns : List Nd} (σ : Assignment) {x : Int} (h0 : 0 ≤ x) (h : x < ns.length) :
    Op2.eval .get (rowValue (vals ns σ)) (.int x) = some (.bool (ev ns σ x.toNat)) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  exact value_get σ (by omega)

def definedB (lit : List Int) (K : Nat) (func : List Int) (ns : List Nd) (σ τ : Assignment) : Bool :=
  (List.range lit.length).all fun v => if K.testBit v then decide (ev ns σ (iget func v).toNat = Cnf.lit τ (iget lit v)) else decide (iget func v = 0)

theorem defined_run {n : Nat} {lit : List Int} {K : Nat} {func : List Int} {ns : List Nd} (σ : Assignment) {b : List Bool}
    (hb : b.length = n + 1) (hl : ∀ v < lit.length, (iget lit v).natAbs ≤ n ∧ v < func.length ∧ 0 ≤ iget func v ∧ iget func v < ns.length) :
    horn.defined.call [ints lit, .int K, ints func, rowValue (vals ns σ), rowValue b] =
      some (.bool (definedB lit K func ns σ (ofRow b))) := by
  have cHas : horn.defined.calls[components.has.pos]? = some components.has.call := rfl
  have cLitHolds : horn.defined.calls[cnf.litHolds.pos]? = some cnf.litHolds.call := rfl
  obtain ⟨env, h1, hp⟩ := loop_acc (C := horn.defined.calls) (n := lit.length) (s := 6) (bound := .op1 .len (.var 0))
    (body := (horn.defined.body.nth 1).round)
    (env := [ints lit, .int K, ints func, rowValue (vals ns σ), rowValue b, .bool true, .int 0])
    (fun v a => a && if K.testBit v then decide (ev ns σ (iget func v).toNat = Cnf.lit (ofRow b) (iget lit v)) else decide (iget func v = 0))
    (fun a e => ∃ w, e = [ints lit, .int K, ints func, rowValue (vals ns σ), rowValue b, .bool a, w]) _
    (by ev []) ⟨_, rfl⟩ (by
      rintro v a e hv ⟨w, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := hl v hv
      refine ⟨_, ?_, .int v, rfl⟩
      cases hk : K.testBit v
      · ev [horn.defined, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, noPath, update, Value.put, cHas, has_run, hk, get_ints' hv,
          get_ints' h2]
      · ev [horn.defined, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, noPath, update, Value.put, cHas, has_run, hk, get_ints' hv,
          get_ints' h2, get_vals_int σ h3 h4, cLitHolds, litHolds_run hb h1])
  obtain ⟨w, rfl⟩ := hp
  refine call_run (seq_run rfl h1) ?_
  rw [fold_and]; ev [horn.defined, definedB]

def fixedB (fix : List Int) (σ : Assignment) : Bool :=
  (List.range fix.length).all fun v => decide (iget fix v = 0) || Cnf.lit σ (iget fix v)

theorem fixed_run {n : Nat} {fix : List Int} {a : List Bool} (ha : a.length = n + 1) (hf : ∀ v < fix.length, (iget fix v).natAbs ≤ n) :
    horn.fixed.call [ints fix, rowValue a] = some (.bool (fixedB fix (ofRow a))) := by
  have cLitHolds : horn.fixed.calls[cnf.litHolds.pos]? = some cnf.litHolds.call := rfl
  obtain ⟨env, h1, hp⟩ := loop_acc (C := horn.fixed.calls) (n := fix.length) (s := 3) (bound := .op1 .len (.var 0))
    (body := (horn.fixed.body.nth 1).round)
    (env := [ints fix, rowValue a, .bool true, .int 0])
    (fun v b => b && (decide (iget fix v = 0) || Cnf.lit (ofRow a) (iget fix v)))
    (fun b e => ∃ w, e = [ints fix, rowValue a, .bool b, w]) _
    (by ev []) ⟨_, rfl⟩ (by
      rintro v b e hv ⟨w, rfl⟩
      refine ⟨_, ?_, .int v, rfl⟩
      by_cases h0 : iget fix v = 0
      · ev [horn.fixed, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, noPath, update, Value.put, get_ints' hv, h0]
      · ev [horn.fixed, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, noPath, update, Value.put, get_ints' hv, h0, cLitHolds,
          litHolds_run ha (hf v hv)])
  obtain ⟨w, rfl⟩ := hp
  refine call_run (seq_run rfl h1) ?_
  rw [fold_and]; ev [horn.fixed, fixedB]

def boundedB (lit up : List Int) (ns : List Nd) (σ : Assignment) : Bool :=
  (List.range lit.length).all fun v => decide (iget lit v = 0) || (!Cnf.lit σ (iget lit v) || ev ns σ (iget up v).toNat)

theorem bounded_run {n : Nat} {lit up : List Int} {ns : List Nd} {a : List Bool} (ha : a.length = n + 1)
    (hl : ∀ v < lit.length, (iget lit v).natAbs ≤ n ∧ v < up.length ∧ 0 ≤ iget up v ∧ iget up v < ns.length) :
    horn.bounded.call [ints lit, ints up, rowValue (vals ns (ofRow a)), rowValue a] = some (.bool (boundedB lit up ns (ofRow a))) := by
  have cLitHolds : horn.bounded.calls[cnf.litHolds.pos]? = some cnf.litHolds.call := rfl
  obtain ⟨env, h1, hp⟩ := loop_acc (C := horn.bounded.calls) (n := lit.length) (s := 5) (bound := .op1 .len (.var 0))
    (body := (horn.bounded.body.nth 1).round)
    (env := [ints lit, ints up, rowValue (vals ns (ofRow a)), rowValue a, .bool true, .int 0])
    (fun v b => b && (decide (iget lit v = 0) || (!Cnf.lit (ofRow a) (iget lit v) || ev ns (ofRow a) (iget up v).toNat)))
    (fun b e => ∃ w, e = [ints lit, ints up, rowValue (vals ns (ofRow a)), rowValue a, .bool b, w]) _
    (by ev []) ⟨_, rfl⟩ (by
      rintro v b e hv ⟨w, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := hl v hv
      refine ⟨_, ?_, .int v, rfl⟩
      by_cases h0 : iget lit v = 0
      · ev [horn.bounded, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, noPath, update, Value.put, get_ints' hv, h0]
      · ev [horn.bounded, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, noPath, update, Value.put, get_ints' hv, h0, cLitHolds,
          litHolds_run ha h1, get_ints' h2, get_vals_int _ h3 h4])
  obtain ⟨w, rfl⟩ := hp
  refine call_run (seq_run rfl h1) ?_
  rw [fold_and]; ev [horn.bounded, boundedB]

def partsHoldB (cs : List (List Int)) (ps : List RPart) (ns : List Nd) (σ τ : Assignment) (model gone : Bool) : Bool :=
  (List.range ps.length).all fun p =>
    (!model || !ev ns σ (pget ps p).bad.toNat) && (ev ns σ (pget ps p).bad.toNat || gone || settledB cs (pget ps p).vars.toNat (pget ps p).clauseSet.toNat τ)

theorem partsHold_run {n : Nat} {cs : List (List Int)} (hc : InScope n cs) {ps : List RPart} {ns : List Nd} (σ : Assignment) {b : List Bool}
    (hb : b.length = n + 1) (model gone : Bool)
    (hp : ∀ p < ps.length, 0 ≤ (pget ps p).vars ∧ 0 ≤ (pget ps p).clauseSet ∧ 0 ≤ (pget ps p).bad ∧ (pget ps p).bad < ns.length) :
    horn.partsHold.call [cnfValue n cs, partsV ps, rowValue (vals ns σ), rowValue b, .bool model, .bool gone] =
      some (.bool (partsHoldB cs ps ns σ (ofRow b) model gone)) := by
  have cSettled : horn.partsHold.calls[components.settled.pos]? = some components.settled.call := rfl
  obtain ⟨env, h1, hq⟩ := loop_acc (C := horn.partsHold.calls) (n := ps.length) (s := 7) (bound := .op1 .len (.var 1))
    (body := (horn.partsHold.body.nth 1).round)
    (env := [cnfValue n cs, partsV ps, rowValue (vals ns σ), rowValue b, .bool model, .bool gone, .bool true, .int 0, .int 0])
    (fun p a => a && ((!model || !ev ns σ (pget ps p).bad.toNat) &&
      (ev ns σ (pget ps p).bad.toNat || gone || settledB cs (pget ps p).vars.toNat (pget ps p).clauseSet.toNat (ofRow b))))
    (fun a e => ∃ w x, e = [cnfValue n cs, partsV ps, rowValue (vals ns σ), rowValue b, .bool model, .bool gone, .bool a, w, x]) _
    (by ev [len_parts]) ⟨_, _, rfl⟩ (by
      rintro p a e hp' ⟨w, x, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := hp p hp'
      obtain ⟨V, hV⟩ := Int.eq_ofNat_of_zero_le h1
      obtain ⟨K, hK⟩ := Int.eq_ofNat_of_zero_le h2
      refine ⟨_, ?_, .int p, partV (pget ps p), rfl⟩
      have hs := settled_run (V := V) (K := K) hb hc
      ev [horn.partsHold, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, noPath, update, Value.put, get_parts hp', part0, part1, part2,
        get_vals_int σ h3 h4, cSettled, hV, hK, hs]
      simp [Bool.and_assoc])
  obtain ⟨w, x, rfl⟩ := hq
  refine call_run (seq_run rfl h1) ?_
  rw [fold_and]; ev [horn.partsHold, partsHoldB]

/-- What `horned` checks for one assignment. -/
def rowB (cs : List (List Int)) (G : Gates) (lit fix func up : List Int) (out K : Nat) (ns : List Nd) (ps : List RPart) (σ : Assignment) : Bool :=
  (!cnf σ cs || (!ev ns σ out && boundedB lit up ns σ)) && (ev ns σ out || (fixedB fix σ && definedB lit K func ns σ (G.least σ))) &&
    partsHoldB cs ps ns σ (G.least σ) (cnf σ cs) (ev ns σ out)

def hornedB (n : Nat) (cs : List (List Int)) (lit : List Int) (forcing : List (List Int)) (order place fix : List Int) (out K : Nat)
    (func up : List Int) (ds : List Raw) (ps : List RPart) : Bool :=
  (table n).all fun r => rowB cs (toGates cs lit forcing order place) lit fix func up out K (nds ds) ps (ofRow r)

theorem horned_run {n : Nat} {cs : List (List Int)} {lit : List Int} {G : Nat} {forcing : List (List Int)} {order place fix : List Int}
    {out K : Nat} {func up : List Int} {ds : List Raw} {ps : List RPart} (hc : InScope n cs) (hg : gatesOkB n lit G = true)
    (hf : forcingOkB n cs lit forcing order place = true) (hs : shapedB n ds = true)
    (hsh : gateShapedB n lit fix out func up ds.length ps = true) :
    horn.horned.call [cnfValue n cs, ints lit, cls forcing, ints order, ints fix, .int out, .int K, ints func, ints up, nodesV ds, partsV ps] =
      some (.bool (hornedB n cs lit forcing order place fix out K func up ds ps)) := by
  have cAssignments : horn.horned.calls[cnf.assignments.pos]? = some cnf.assignments.call := rfl
  have cValues : horn.horned.calls[diagrams.values.pos]? = some diagrams.values.call := rfl
  have cHolds : horn.horned.calls[cnf.holds.pos]? = some cnf.holds.call := rfl
  have cLeast : horn.horned.calls[horn.least.pos]? = some horn.least.call := rfl
  have cBounded : horn.horned.calls[horn.bounded.pos]? = some horn.bounded.call := rfl
  have cFixed : horn.horned.calls[horn.fixed.pos]? = some horn.fixed.call := rfl
  have cDefined : horn.horned.calls[horn.defined.pos]? = some horn.defined.call := rfl
  have cPartsHold : horn.horned.calls[horn.partsHold.pos]? = some horn.partsHold.call := rfl
  obtain ⟨hl, -, hlv⟩ := gatesOkB_facts hg
  obtain ⟨hfl, -, ho, hcl⟩ := forcingOkB_facts hf
  obtain ⟨-, hfx, hfn, hup, -, hout, hv, hp⟩ := gateShapedB_facts hsh
  let Gt := toGates cs lit forcing order place
  let F := fun r : List Bool => rowB cs Gt lit fix func up out K (nds ds) ps (ofRow r)
  let E (a b c d e f g h : Value) : Env :=
    [cnfValue n cs, ints lit, cls forcing, ints order, ints fix, .int out, .int K, ints func, ints up, nodesV ds, partsV ps,
      rowsValue (table n), a, b, c, d, e, f, g]
  obtain ⟨env, h1, hq⟩ := loop_total (C := horn.horned.calls) (n := (table n).length) (s := 13) (bound := .op1 .len (.var 11))
    (body := (horn.horned.body.nth 2).round)
    (env := E (.bool true) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0))
    (fun k e => ∃ b c d f g h, e = E (.bool (((table n).take k).all F)) b c d f g h (.int 0))
    (by ev [E]) ⟨_, _, _, _, _, _, rfl⟩ (by
      rintro k e hk ⟨b, c, d, f, g, h, rfl⟩
      have hm := List.getElem_mem hk
      have hr := table_length hm
      generalize hrk : (table n)[k] = r at hm hr
      obtain ⟨bl, hbl, hbl', hbe⟩ := least_run (place := place) hc hl hfl ho hcl hr
      have hvo := value_get (ns := nds ds) (ofRow r) (i := out) (by simpa using hout)
      refine ⟨E (.bool (((table n).take (k + 1)).all F)) (.int k) (rowValue r) (rowValue (vals (nds ds) (ofRow r)))
        (.bool (cnf (ofRow r) cs)) (.bool (ev (nds ds) (ofRow r) out)) (rowValue bl) (.int 0), ?_, _, _, _, _, _, _, rfl⟩
      rw [all_snoc F hk, hrk]
      have hdef := defined_run (lit := lit) (K := K) (func := func) (ns := nds ds) (ofRow r) hbl' (fun v hv' => by
        obtain ⟨a1, a2, a3, a4, -⟩ := hv v (by omega)
        exact ⟨iget_abs hg v, by omega, a1, by simpa using a2⟩)
      have hbnd := bounded_run (lit := lit) (up := up) (ns := nds ds) hr (fun v hv' => by
        obtain ⟨-, -, a3, a4, -⟩ := hv v (by omega)
        exact ⟨iget_abs hg v, by omega, a3, by simpa using a4⟩)
      have hfix := fixed_run (fix := fix) hr (fun v hv' => by
        obtain ⟨-, -, -, -, a5⟩ := hv v (by omega)
        rcases a5 with e | ⟨e | e, -⟩ <;> rw [e] <;> omega)
      have hph := partsHold_run hc (ps := ps) (ns := nds ds) (ofRow r) hbl' (cnf (ofRow r) cs) (ev (nds ds) (ofRow r) out) (fun p hp' => by
        obtain ⟨a1, a2, a3, a4⟩ := hp p hp'
        exact ⟨a1, a2, a3, by simpa using a4⟩)
      rw [hbe] at hdef hph
      ev [E, horn.horned, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, noPath, update, Value.put, get_rows hk, hrk, cValues, values_run hs hr,
        cHolds, holds_run hr hc, hvo, cLeast, hbl, cBounded, hbnd, cFixed, hfix, cDefined, hdef, cPartsHold, hph, F, rowB, Gt, Bool.and_assoc])
  obtain ⟨b, c, d, f, g, h, rfl⟩ := hq
  rw [List.take_length] at h1
  refine call_run (seq_run (e := E (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0)) ?_
    (seq_run (e := E (.bool true) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0)) ?_ h1)) ?_
  · rw [exec_put]; ev [E, horn.horned, List.replicate, cAssignments, assignments_run]
  · rw [exec_put]; ev [E]
  · ev [E, horn.horned, hornedB]
    rfl

end Cert.Horn
