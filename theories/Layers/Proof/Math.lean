import Diagrams.Proof.Rel
import Components.Proof.Rows
/-
The step of `layers.lib`, as mathematics. A state is a list of nodes, and it is alive under an assignment if none of them is true.
`sweepStep` sets the variable of the layer in each node: node 0 leaves the state, and with node 1 the state is dead.
-/
namespace Cert.Layers
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Diagrams

/-- None of the nodes of the state is true. -/
def Alive (ns : List Nd) (σ : Assignment) (t : List Nat) : Prop := ∀ a ∈ t, ev ns σ a = false

/-- The state once `x` has the value `b`, as `sweepStep` makes it. -/
def next (ns : List Nd) (t : List Nat) (x : Nat) (b : Bool) : List Nat := (t.map fun a => below ns a x b).filter (1 < ·)

/-- One of the nodes is node 1 once `x` has the value `b`. -/
def Dead (ns : List Nd) (t : List Nat) (x : Nat) (b : Bool) : Prop := ∃ a ∈ t, below ns a x b = 1

/-- A state is alive exactly if its next state, for the value that the variable has, is not dead and alive. -/
theorem alive_step {ns : List Nd} (hs : Shaped ns) (σ : Assignment) {t : List Nat} (ht : ∀ a ∈ t, a < ns.length) {x : Nat}
    (hx : x ≠ 0) : Alive ns σ t ↔ ¬ Dead ns t x (σ x) ∧ Alive ns σ (next ns t x (σ x)) := by
  constructor
  · intro h
    refine ⟨?_, fun b hb => ?_⟩
    · rintro ⟨a, ha, e⟩
      have := ev_below hs σ (ht a ha) hx
      rw [e, ev_one hs, h a ha] at this
      cases this
    · obtain ⟨hb, -⟩ := List.mem_filter.mp hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      rw [ev_below hs σ (ht a ha) hx]
      exact h a ha
  · rintro ⟨hd, h⟩ a ha
    rw [← ev_below hs σ (ht a ha) hx]
    by_cases h1 : 1 < below ns a x (σ x)
    · exact h _ (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨a, ha, rfl⟩, by simpa using h1⟩)
    · by_cases h0 : below ns a x (σ x) = 0
      · rw [h0, ev_zero hs]
      · exact absurd ⟨a, ha, by omega⟩ hd


/-! The ways from a state -/

/-- The assignment that `ways` starts from. -/
def base : Assignment := fun _ => false

/-- The state is alive, as `allFalse` computes it. -/
def aliveB (ns : List Nd) (σ : Assignment) (t : List Nat) : Bool := t.all fun a => !ev ns σ a

theorem aliveB_iff {ns : List Nd} {σ : Assignment} {t : List Nat} : aliveB ns σ t = true ↔ Alive ns σ t := by
  simp [aliveB, Alive]

/-- In how many ways the variables `ord[L], ord[L+1], ...` can be set so that the state is alive. -/
def waysN (ns : List Nd) (ord : List Nat) (L : Nat) (t : List Nat) : Nat :=
  (ways (ord.drop L) base).countP fun σ => aliveB ns σ t

/-- The nodes test the variables of `ord`, each after those that its nodes above test. `ρ v` is the place of `v` in `ord`. -/
structure Ranked (ns : List Nd) (ord : List Nat) (ρ : Nat → Int) : Prop where
  shaped : Shaped ns
  rank : ∀ i (h : i < ord.length), ρ ord[i] = i
  pos : ∀ v ∈ ord, v ≠ 0
  tests : ∀ i (h : i < ns.length), 2 ≤ i → ns[i].1 ∈ ord
  order : ∀ i (h : i < ns.length), 2 ≤ i → (ns[i].2.1 < 2 ∨ ρ ns[i].1 < ρ (ns.getD ns[i].2.1 (0, 0, 0)).1) ∧
    (ns[i].2.2 < 2 ∨ ρ ns[i].1 < ρ (ns.getD ns[i].2.2 (0, 0, 0)).1)

/-- Node `a` is there and tests no variable before `ord[L]`. -/
def At (ns : List Nd) (ρ : Nat → Int) (L a : Nat) : Prop := a < ns.length ∧ (a < 2 ∨ (L : Int) ≤ ρ (ns.getD a (0, 0, 0)).1)

theorem getD_nd {ns : List Nd} {a : Nat} (h : a < ns.length) : ns.getD a (0, 0, 0) = ns[a] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

variable {ns : List Nd} {ord : List Nat} {ρ : Nat → Int}

theorem Ranked.nodup (R : Ranked ns ord ρ) : ord.Nodup := by
  unfold List.Nodup
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij e
  have a := R.rank i hi
  have b := R.rank j hj
  rw [e] at a
  omega

theorem Ranked.mem (R : Ranked ns ord ρ) {v : Nat} (hv : v ∈ ord) : ∃ i, ∃ h : i < ord.length, ord[i] = v ∧ ρ v = i := by
  obtain ⟨i, h, rfl⟩ := List.getElem_of_mem hv
  exact ⟨i, h, rfl, R.rank i h⟩

theorem Ranked.next_at (R : Ranked ns ord ρ) {L : Nat} (hL : L < ord.length) {t : List Nat} (ht : ∀ a ∈ t, At ns ρ L a) (b : Bool) :
    ∀ a ∈ next ns t ord[L] b, At ns ρ (L + 1) a := by
  intro a ha
  obtain ⟨ha, h1⟩ := List.mem_filter.mp ha
  simp only [decide_eq_true_eq] at h1
  obtain ⟨a0, h0, rfl⟩ := List.mem_map.mp ha
  obtain ⟨l0, r0⟩ := ht a0 h0
  have hx := R.rank L hL
  have hs := R.shaped
  unfold below at h1 ⊢
  rw [getD_nd l0] at h1 ⊢
  by_cases e : ns[a0].1 = ord[L]
  · have h2 : 2 ≤ a0 := by
      apply Classical.byContradiction; intro h2
      exact R.pos _ (List.getElem_mem hL) (e.symm.trans ((hs.2 a0 l0).1 (by omega)))
    obtain ⟨-, hlo, hhi⟩ := (hs.2 a0 l0).2 h2
    obtain ⟨o1, o2⟩ := R.order a0 l0 h2
    rw [e, hx] at o1 o2
    rw [ifp e] at h1 ⊢
    cases b
    · simp only [Bool.false_eq_true, ite_false] at h1 ⊢
      refine ⟨by omega, .inr ?_⟩
      have := o1.resolve_left (by omega)
      push_cast; omega
    · simp only [ite_true] at h1 ⊢
      refine ⟨by omega, .inr ?_⟩
      have := o2.resolve_left (by omega)
      push_cast; omega
  · rw [ifn e] at h1 ⊢
    refine ⟨l0, .inr ?_⟩
    have r0 := r0.resolve_left (by omega)
    rw [getD_nd l0] at r0
    obtain ⟨i, hi, ei, ri⟩ := R.mem (R.tests a0 l0 (by omega))
    have : i ≠ L := fun h => e (by subst h; exact ei.symm)
    rw [getD_nd l0, ri]
    rw [ri] at r0
    push_cast; omega

instance (ns : List Nd) (t : List Nat) (x : Nat) (b : Bool) : Decidable (Dead ns t x b) :=
  inferInstanceAs (Decidable (∃ a ∈ t, below ns a x b = 1))

/-- A state splits into its two next states. -/
theorem Ranked.ways_split (R : Ranked ns ord ρ) {L : Nat} (hL : L < ord.length) {t : List Nat} (ht : ∀ a ∈ t, At ns ρ L a) :
    waysN ns ord L t = (if Dead ns t ord[L] false then 0 else waysN ns ord (L + 1) (next ns t ord[L] false)) +
      (if Dead ns t ord[L] true then 0 else waysN ns ord (L + 1) (next ns t ord[L] true)) := by
  classical
  have hd : (ord.drop L).Nodup := R.nodup.sublist (List.drop_sublist _ _)
  rw [List.drop_eq_getElem_cons hL] at hd
  obtain ⟨hx, -⟩ := List.nodup_cons.mp hd
  have hx0 : ord[L] ≠ 0 := R.pos _ (List.getElem_mem hL)
  have side (b : Bool) : (ways (ord.drop (L + 1)) (upd base ord[L] b)).countP (fun σ => aliveB ns σ t) =
      if Dead ns t ord[L] b then 0 else waysN ns ord (L + 1) (next ns t ord[L] b) := by
    rw [ways_upd base b hx, List.countP_map]
    have key (σ : Assignment) : aliveB ns (upd σ ord[L] b) t = (!decide (Dead ns t ord[L] b) && aliveB ns σ (next ns t ord[L] b)) := by
      apply Bool.eq_iff_iff.mpr
      have hσ : upd σ ord[L] b ord[L] = b := by simp [upd]
      have := alive_step R.shaped (upd σ ord[L] b) (t := t) (fun a ha => (ht a ha).1) hx0
      rw [hσ] at this
      rw [aliveB_iff, this, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, aliveB_iff]
      refine and_congr Iff.rfl ⟨fun h a ha => ?_, fun h a ha => ?_⟩
      all_goals
        obtain ⟨la, ra⟩ := R.next_at hL ht b a ha
        have e := ev_rank R.shaped R.order a la ord[L] (by
          rcases ra with ra | ra
          · exact .inl ra
          · right; rw [getD_nd la] at ra; rw [R.rank L hL]; omega) σ b
      · rw [← e]; exact h a ha
      · rw [e]; exact h a ha
    simp only [Function.comp_def, key]
    by_cases hD : Dead ns t ord[L] b
    · simp [hD]
    · simp [hD, waysN]
  rw [show waysN ns ord L t = (ways (ord.drop L) base).countP (fun σ => aliveB ns σ t) from rfl, List.drop_eq_getElem_cons hL, ways,
    List.countP_append, side, side]

/-- At the end, a state is alive in one way if all its nodes are node 0, and else in none. -/
theorem Ranked.ways_end (R : Ranked ns ord ρ) {t : List Nat} (ht : ∀ a ∈ t, At ns ρ ord.length a) :
    waysN ns ord ord.length t = if t.all (· == 0) then 1 else 0 := by
  have h01 : ∀ a ∈ t, a = 0 ∨ a = 1 := by
    intro a ha
    obtain ⟨la, ra⟩ := ht a ha
    rcases ra with ra | ra
    · omega
    · apply Classical.byContradiction; intro h
      rw [getD_nd la] at ra
      obtain ⟨i, hi, -, ri⟩ := R.mem (R.tests a la (by omega))
      omega
  have e : aliveB ns base t = t.all (· == 0) := by
    unfold aliveB
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, Bool.not_eq_true', beq_iff_eq]
    refine ⟨fun h a ha => ?_, fun h a ha => ?_⟩
    · rcases h01 a ha with rfl | rfl
      · rfl
      · have := h 1 ha; rw [ev_one R.shaped] at this; cases this
    · rw [h a ha, ev_zero R.shaped]
  unfold waysN
  rw [List.drop_length, ways, List.countP_singleton, e]

/-- `waysFrom` counts rows: the same number. -/
theorem waysN_table {n : Nat} (R : Ranked ns ord ρ) (hn : ∀ v ∈ ord, v ≤ n) {late L : Nat}
    (hl : ∀ v, late.testBit v = true ↔ v ∈ ord.drop L) (p : Assignment → Bool) :
    (table n).countP (fun r => decide (cut n late (ofRow r) = r) && p (ofRow r)) = (ways (ord.drop L) base).countP p := by
  classical
  have hd : (ord.drop L).Nodup := R.nodup.sublist (List.drop_sublist _ _)
  have hin : ∀ v ∈ ord.drop L, 1 ≤ v ∧ v ≤ n := fun v hv => by
    have hv' := List.mem_of_mem_drop hv
    exact ⟨Nat.pos_of_ne_zero (R.pos v hv'), hn v hv'⟩
  -- on the ways, the row of an assignment gives it back
  have back : ∀ σ ∈ ways (ord.drop L) base, ofRow (cut n late σ) = σ := by
    intro σ hσ
    funext v
    by_cases hv : v ∈ ord.drop L
    · exact cut_in ⟨(hin v hv).1, (hin v hv).2, (hl v).mpr hv⟩
    · rw [ways_out hσ v hv]
      by_cases hvn : v ≤ n
      · rw [cut_get hvn, ways_out hσ v hv]; simp [base]
      · simp [ofRow, cut, List.getD_eq_getElem?_getD, List.getElem?_eq_none (show (List.range (n + 1)).length ≤ v by simp; omega), base]
  have perm : List.Perm ((table n).filter (fun r => decide (cut n late (ofRow r) = r))) ((ways (ord.drop L) base).map (cut n late)) := by
    apply (List.perm_ext_iff_of_nodup ((table_nodup n).filter _) _).mpr
    · intro r
      simp only [List.mem_filter, decide_eq_true_eq, List.mem_map]
      constructor
      · rintro ⟨hr, e⟩
        refine ⟨ofRow r, ways_all fun v hv => ?_, e⟩
        rw [← e]
        by_cases hvn : v ≤ n
        · rw [cut_get hvn]
          have : late.testBit v = false := by
            cases h : late.testBit v
            · rfl
            · exact absurd ((hl v).mp h) hv
          simp [this, base]
        · simp [ofRow, cut, List.getD_eq_getElem?_getD, List.getElem?_eq_none (show (List.range (n + 1)).length ≤ v by simp; omega), base]
      · rintro ⟨σ, hσ, rfl⟩
        exact ⟨cut_mem n late σ, by rw [back σ hσ]⟩
    · unfold List.Nodup
      rw [List.pairwise_map]
      refine (ways_distinct base hd).imp_of_mem fun {a b} ha hb ⟨x, _, h⟩ e => h ?_
      rw [← back a ha, ← back b hb, e]
  have e : (table n).countP (fun r => decide (cut n late (ofRow r) = r) && p (ofRow r)) =
      ((table n).filter fun r => decide (cut n late (ofRow r) = r)).countP (fun r => p (ofRow r)) := by
    rw [List.countP_filter]; exact List.countP_congr fun r _ => by simp [Bool.and_comm]
  rw [e, perm.countP_eq, List.countP_map]
  exact List.countP_congr fun σ hσ => by simp [Function.comp_def, back σ hσ]

/-- info: 'Cert.Layers.alive_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms alive_step

end Cert.Layers
