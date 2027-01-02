import Cnf.Proof.Math
/-
The least assignment of `horn.lib`, as mathematics. This is the part of the proof that does not depend on how the library is
written: what `least` computes, and why it is below every model. What is missing is in `docs/ganak-emission-horn.md`.
-/
namespace Cert.Horn
open Cert Cert.Cnf

/-- What `hornStart` is given. `forced v` is the forced literal of the gate `v`, 0 if `v` is no gate. `forcing v` has the numbers
of the clauses that force `v`, `order` the gates with such clauses, and `place v` is where `v` is in `order`. -/
structure Gates where
  cs : List (List Int)
  forced : Nat → Int
  forcing : Nat → List Nat
  order : List Nat
  place : Nat → Nat

variable (G : Gates)

/-- Clause `j`. -/
def Gates.cl (j : Nat) : List Int := G.cs.getD j []

/-- Where `least` starts: each forced literal is false. -/
def Gates.base (σ : Assignment) : Assignment := fun v => if 0 < G.forced v then false else if G.forced v < 0 then true else σ v

/-- All literals of the clause but the forced one of `y` are false. -/
def Gates.fire (τ : Assignment) (y : Nat) (c : List Int) : Bool := c.all fun l => decide (l = G.forced y) || !lit τ l

def Gates.stepClause (y : Nat) (τ : Assignment) (j : Nat) : Assignment :=
  if G.fire τ y (G.cl j) then upd τ y (decide (0 < G.forced y)) else τ

def Gates.stepGate (τ : Assignment) (y : Nat) : Assignment := (G.forcing y).foldl (G.stepClause y) τ

def Gates.run (ys : List Nat) (τ : Assignment) : Assignment := ys.foldl G.stepGate τ

/-- The least assignment, as `least` of the library computes it. -/
def Gates.least (σ : Assignment) : Assignment := G.run G.order (G.base σ)

/-- What `gatesOk` and `forcingOk` check. -/
structure Gates.Ok : Prop where
  zero : G.forced 0 = 0
  form : ∀ v, G.forced v = 0 ∨ G.forced v = v ∨ G.forced v = -(v : Int)
  ordered : ∀ k (h : k < G.order.length), G.forced G.order[k] ≠ 0 ∧ G.place G.order[k] = k
  placed : ∀ v, G.forcing v ≠ [] → ∃ h : G.place v < G.order.length, G.order[G.place v] = v
  reads : ∀ v, ∀ j ∈ G.forcing v, G.forced v ∈ G.cl j ∧ ∀ l ∈ G.cl j, l ≠ G.forced v →
    G.forced l.natAbs ≠ l ∧ (G.forced l.natAbs ≠ 0 → G.forcing l.natAbs ≠ [] → G.place l.natAbs < G.place v)

theorem upd_idem (τ : Assignment) (y : Nat) (b : Bool) : upd (upd τ y b) y b = upd τ y b := by
  funext w
  unfold upd
  by_cases h : w = y <;> simp [h]

/-- The clauses of a gate, one after the other: the gate is set if one of them fires at the start. -/
theorem fold_clauses (y : Nat) : ∀ (js : List Nat) (τ : Assignment), js.foldl (G.stepClause y) τ =
    if js.any (fun j => G.fire τ y (G.cl j)) then upd τ y (decide (0 < G.forced y)) else τ := by
  intro js
  induction js with
  | nil => intro τ; simp
  | cons j js ih =>
    intro τ
    rw [List.foldl_cons, ih]
    by_cases hf : G.fire τ y (G.cl j) = true
    · simp [Gates.stepClause, hf, upd_idem]
    · simp [Gates.stepClause, hf]

theorem stepGate_eq (τ : Assignment) (y : Nat) : G.stepGate τ y =
    if (G.forcing y).any (fun j => G.fire τ y (G.cl j)) then upd τ y (decide (0 < G.forced y)) else τ :=
  fold_clauses G y _ τ

theorem stepGate_other (τ : Assignment) {y w : Nat} (h : w ≠ y) : G.stepGate τ y w = τ w := by
  rw [stepGate_eq G]
  split <;> simp [upd, h]

theorem stepGate_none (τ : Assignment) {y : Nat} (h : G.forcing y = []) : G.stepGate τ y = τ := by
  simp [Gates.stepGate, h]

/-- A variable keeps its value if no gate of the list with forcing clauses is this variable. -/
theorem run_keep : ∀ (ys : List Nat) (τ : Assignment) (w : Nat), (∀ y ∈ ys, y = w → G.forcing y = []) → G.run ys τ w = τ w := by
  intro ys
  induction ys with
  | nil => intros; rfl
  | cons y ys ih =>
    intro τ w h
    show G.run ys (G.stepGate τ y) w = τ w
    rw [ih _ w (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    by_cases e : w = y
    · rw [stepGate_none G τ (h y (by simp) e.symm)]
    · exact stepGate_other G τ e

theorem fire_congr {τ τ' : Assignment} {y : Nat} {c : List Int} (h : ∀ l ∈ c, l ≠ G.forced y → τ l.natAbs = τ' l.natAbs) :
    G.fire τ y c = G.fire τ' y c := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    have ih := ih (fun l hl => h l (List.mem_cons_of_mem _ hl))
    unfold Gates.fire at ih ⊢
    rw [List.all_cons, List.all_cons, ih]
    by_cases e : a = G.forced y
    · simp [e]
    · rw [lit_agree (h a (by simp) e)]

theorem fire_iff {τ : Assignment} {y : Nat} {c : List Int} :
    G.fire τ y c = true ↔ ∀ l ∈ c, l ≠ G.forced y → lit τ l = false := by
  unfold Gates.fire
  rw [List.all_eq_true]
  constructor
  · intro H l hl hne
    have := H l hl
    simpa [hne] using this
  · intro H l hl
    by_cases e : l = G.forced y
    · simp [e]
    · simp [e, H l hl e]

variable {G}

/-- A gate with forcing clauses is in `order`, at its place. -/
theorem Gates.Ok.gate (ok : G.Ok) {y : Nat} (h : G.forcing y ≠ []) :
    G.forced y ≠ 0 ∧ ∃ hk : G.place y < G.order.length, G.order[G.place y] = y := by
  obtain ⟨hk, e⟩ := ok.placed y h
  refine ⟨?_, hk, e⟩
  have := (ok.ordered _ hk).1
  rwa [e] at this

/-- The other literals of a clause that forces `y` are of other variables. -/
theorem Gates.Ok.other (ok : G.Ok) {y j : Nat} (hj : j ∈ G.forcing y) {l : Int} (hl : l ∈ G.cl j) (hne : l ≠ G.forced y) :
    l.natAbs ≠ y := by
  intro e
  have hf : G.forcing y ≠ [] := fun h => by rw [h] at hj; cases hj
  have := ((ok.reads y j hj).2 l hl hne).2
  rw [e] at this
  exact Nat.lt_irrefl _ (this (ok.gate hf).1 hf)

theorem lit_nat (τ : Assignment) (y : Nat) : lit τ (y : Int) = τ y := by
  unfold lit
  rw [ite_eq_right (by omega)]
  simp

theorem lit_negnat (τ : Assignment) {y : Nat} (h : y ≠ 0) : lit τ (-(y : Int)) = !τ y := by
  unfold lit
  rw [ite_eq_left (by omega)]
  simp

/-- The forced literal is false where the gate has its first value. -/
theorem base_false (ok : G.Ok) (σ : Assignment) {τ : Assignment} {y : Nat} (hy : G.forced y ≠ 0) (h : τ y = G.base σ y) :
    lit τ (G.forced y) = false := by
  have h0 : y ≠ 0 := fun e => hy (e ▸ ok.zero)
  rcases ok.form y with e | e | e
  · exact absurd e hy
  · have hb : G.base σ y = false := by unfold Gates.base; rw [e, ite_eq_left (by omega)]
    rw [e, lit_nat, h, hb]
  · have hb : G.base σ y = true := by unfold Gates.base; rw [e, ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [e, lit_negnat _ h0, h, hb]
    rfl

/-- The forced literal is true once the gate is set. -/
theorem set_true (ok : G.Ok) {τ : Assignment} {y : Nat} (hy : G.forced y ≠ 0) (h : τ y = decide (0 < G.forced y)) :
    lit τ (G.forced y) = true := by
  have h0 : y ≠ 0 := fun e => hy (e ▸ ok.zero)
  rcases ok.form y with e | e | e
  · exact absurd e hy
  · rw [e] at h
    rw [e, lit_nat, h]
    exact decide_eq_true (by omega)
  · rw [e] at h
    have hd : decide ((0 : Int) < -(y : Int)) = false := decide_eq_false (by omega)
    rw [e, lit_negnat _ h0, h, hd]
    rfl

theorem mem_take {xs : List Nat} {k z : Nat} (h : z ∈ xs.take k) : ∃ p, ∃ hp : p < xs.length, p < k ∧ xs[p] = z := by
  obtain ⟨p, hp, e⟩ := List.mem_iff_getElem.mp h
  rw [List.length_take] at hp
  rw [List.getElem_take] at e
  exact ⟨p, by omega, by omega, e⟩

theorem mem_drop {xs : List Nat} {k z : Nat} (h : z ∈ xs.drop k) : ∃ p, ∃ hp : p < xs.length, k ≤ p ∧ xs[p] = z := by
  obtain ⟨p, hp, e⟩ := List.mem_iff_getElem.mp h
  rw [List.length_drop] at hp
  rw [List.getElem_drop] at e
  exact ⟨k + p, by omega, by omega, e⟩

/-- A variable that is no gate is as it was given. -/
theorem least_free (ok : G.Ok) (σ : Assignment) {v : Nat} (h : G.forced v = 0) : G.least σ v = σ v := by
  unfold Gates.least
  rw [run_keep G _ _ v (fun y _ e => Classical.byContradiction fun hf => (ok.gate hf).1 (e ▸ h))]
  simp [Gates.base, h]

/-- A gate without forcing clauses keeps its first value. -/
theorem least_idle (σ : Assignment) {y : Nat} (h : G.forcing y = []) : G.least σ y = G.base σ y := by
  unfold Gates.least
  exact run_keep G _ _ y (fun z _ e => e ▸ h)

/-- A gate with forcing clauses: how its value in the least assignment comes about. -/
theorem least_at (ok : G.Ok) (σ : Assignment) {y : Nat} (h : G.forcing y ≠ []) :
    G.least σ y = if (G.forcing y).any (fun j => G.fire (G.least σ) y (G.cl j)) then decide (0 < G.forced y) else G.base σ y := by
  obtain ⟨hy, hk, ek⟩ := ok.gate h
  have split : G.order = G.order.take (G.place y) ++ y :: G.order.drop (G.place y + 1) := by
    have s0 : G.order = G.order.take (G.place y) ++ G.order[G.place y] :: G.order.drop (G.place y + 1) := by
      rw [List.getElem_cons_drop, List.take_append_drop]
    rwa [ek] at s0
  let τk := G.run (G.order.take (G.place y)) (G.base σ)
  have eleast : G.least σ = G.run (G.order.drop (G.place y + 1)) (G.stepGate τk y) := by
    unfold Gates.least Gates.run
    conv => lhs; rw [split]
    rw [List.foldl_append, List.foldl_cons]
    rfl
  -- the gates after y do not change y
  have after (w : Nat) (hw : w = y ∨ (G.forced w ≠ 0 → G.forcing w ≠ [] → G.place w < G.place y)) :
      G.least σ w = G.stepGate τk y w := by
    rw [eleast]
    refine run_keep G _ _ w (fun z hz e => ?_)
    obtain ⟨p, hp, hkp, ep⟩ := mem_drop hz
    have hz' := ok.ordered p hp
    rw [ep] at hz'
    apply Classical.byContradiction
    intro hne
    rcases hw with hw | hw
    · have : G.place y = p := by rw [← hw, ← e]; exact hz'.2
      omega
    · have := hw (e ▸ hz'.1) (e ▸ hne)
      rw [← e, hz'.2] at this
      omega
  have before : τk y = G.base σ y := by
    refine run_keep G _ _ y (fun z hz e => ?_)
    obtain ⟨p, hp, hkp, ep⟩ := mem_take hz
    have hz' := ok.ordered p hp
    rw [ep, e] at hz'
    omega
  have same (j : Nat) (hj : j ∈ G.forcing y) : G.fire τk y (G.cl j) = G.fire (G.least σ) y (G.cl j) := by
    refine fire_congr G (fun l hl hne => ?_)
    have hu := ok.other hj hl hne
    rw [after _ (Or.inr ((ok.reads y j hj).2 l hl hne).2), stepGate_other G τk hu]
  have hany : (G.forcing y).any (fun j => G.fire τk y (G.cl j)) = (G.forcing y).any (fun j => G.fire (G.least σ) y (G.cl j)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    exact ⟨fun ⟨j, hj, e⟩ => ⟨j, hj, same j hj ▸ e⟩, fun ⟨j, hj, e⟩ => ⟨j, hj, (same j hj).symm ▸ e⟩⟩
  rw [after y (Or.inl rfl), stepGate_eq G, hany]
  split
  · simp [upd]
  · exact before

/-- The forced literal of a gate is true in the least assignment exactly if one of its clauses has all other literals false. -/
theorem least_gate (ok : G.Ok) (σ : Assignment) {y : Nat} (hy : G.forced y ≠ 0) :
    lit (G.least σ) (G.forced y) = true ↔ ∃ j ∈ G.forcing y, G.fire (G.least σ) y (G.cl j) = true := by
  by_cases h : G.forcing y = []
  · rw [base_false ok σ hy (least_idle σ h), h]
    simp
  · have e := least_at ok σ h
    by_cases ha : (G.forcing y).any (fun j => G.fire (G.least σ) y (G.cl j)) = true
    · rw [ite_eq_left ha] at e
      rw [set_true ok hy e]
      simpa [List.any_eq_true] using ha
    · rw [ite_eq_right ha] at e
      rw [base_false ok σ hy e]
      constructor
      · intro x; cases x
      · rintro ⟨j, hj, hf⟩
        exact absurd (List.any_eq_true.mpr ⟨j, hj, hf⟩) ha

/-- The clauses that force a gate are true in the least assignment. This is `hornForcing`. -/
theorem forcing_true (ok : G.Ok) (σ : Assignment) {y j : Nat} (hj : j ∈ G.forcing y) : clause (G.least σ) (G.cl j) = true := by
  have hf : G.forcing y ≠ [] := fun h => by rw [h] at hj; cases hj
  unfold clause
  rw [List.any_eq_true]
  by_cases hfire : G.fire (G.least σ) y (G.cl j) = true
  · exact ⟨_, (ok.reads y j hj).1, (least_gate ok σ (ok.gate hf).1).mpr ⟨j, hj, hfire⟩⟩
  · apply Classical.byContradiction
    intro hno
    refine hfire ((fire_iff G).mpr fun l hl _ => ?_)
    cases e : lit (G.least σ) l
    · rfl
    · exact absurd ⟨l, hl, e⟩ hno

/-- A clause with the other literal of a gate, where each clause that forces the gate has the negation of one of its literals, is
true in the least assignment. This is `hornCovered`. -/
theorem covered_true (ok : G.Ok) (σ : Assignment) {y : Nat} (hy : G.forced y ≠ 0) {c : List Int} (hl : -G.forced y ∈ c)
    (hits : ∀ j ∈ G.forcing y, ∃ m ∈ G.cl j, m ≠ G.forced y ∧ m ≠ 0 ∧ -m ∈ c) : clause (G.least σ) c = true := by
  unfold clause
  rw [List.any_eq_true]
  cases e : lit (G.least σ) (G.forced y)
  · exact ⟨_, hl, by rw [lit_neg hy, e]; rfl⟩
  · obtain ⟨j, hj, hfire⟩ := (least_gate ok σ hy).mp e
    obtain ⟨m, hm, hne, h0, hc⟩ := hits j hj
    exact ⟨_, hc, by rw [lit_neg h0, (fire_iff G).mp hfire m hm hne]; rfl⟩

/-- The least assignment is below every model: a forced literal that is true in it is true in each assignment that is the same on
the variables that are no gates and makes the forcing clauses true. -/
theorem least_below (ok : G.Ok) (σ τ : Assignment) (hfree : ∀ v, G.forced v = 0 → τ v = σ v)
    (hmodel : ∀ y, ∀ j ∈ G.forcing y, clause τ (G.cl j) = true) :
    ∀ y, G.forced y ≠ 0 → lit (G.least σ) (G.forced y) = true → lit τ (G.forced y) = true := by
  have key : ∀ n y, G.place y = n → G.forced y ≠ 0 → lit (G.least σ) (G.forced y) = true → lit τ (G.forced y) = true := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro y hn hy ht
      obtain ⟨j, hj, hfire⟩ := (least_gate ok σ hy).mp ht
      have hf : G.forcing y ≠ [] := fun h => by rw [h] at hj; cases hj
      obtain ⟨l, hl, hlt⟩ := List.any_eq_true.mp (hmodel y j hj)
      by_cases e : l = G.forced y
      · exact e ▸ hlt
      · -- another literal of the clause: it is false in the least assignment, so it is false here
        exfalso
        have hfalse := (fire_iff G).mp hfire l hl e
        obtain ⟨hne, hbefore⟩ := (ok.reads y j hj).2 l hl e
        by_cases hg : G.forced l.natAbs = 0
        · rw [lit_agree (hfree _ hg), ← lit_agree (least_free ok σ hg), hfalse] at hlt
          cases hlt
        · have hl0 : l ≠ 0 := fun e0 => hne (by rw [e0]; exact ok.zero)
          have hneg : G.forced l.natAbs = -l := by
            rcases ok.form l.natAbs with e1 | e1 | e1
            · exact absurd e1 hg
            · rw [e1] at hne ⊢; omega
            · rw [e1] at hne ⊢; omega
          have htrue : lit (G.least σ) (G.forced l.natAbs) = true := by rw [hneg, lit_neg hl0, hfalse]; rfl
          have hu : G.forcing l.natAbs ≠ [] := fun h0 => by
            rw [base_false ok σ hg (least_idle σ h0)] at htrue; cases htrue
          have := ih _ (hn ▸ hbefore hg hu) l.natAbs rfl hg htrue
          rw [hneg, lit_neg hl0, hlt] at this
          cases this
  exact fun y => key _ y rfl

/-- info: 'Cert.Horn.least_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms least_below

/-- info: 'Cert.Horn.forcing_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms forcing_true

/-- info: 'Cert.Horn.covered_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms covered_true

end Cert.Horn
