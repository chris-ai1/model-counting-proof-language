import Tables.Proof.Math
/-
What a table promises, and why each way to make one keeps it. One theorem for each function of `tables.lib`.
-/
namespace Cert.Tables
open Cert Cert.Cnf Cert.Components

/-- `S`, `O`, `V`, `K`: as for a component. `U`: the scope. `ns`: the numbers of the entries. -/
structure TableOk (cs : List (List Int)) (n S O V : Nat) (U : List Int) (K : Nat) (ns : List Nat) : Prop where
  size : ns.length = 2 ^ U.length
  upper : ∀ j (h : j < ns.length), Upper n (V &&& S) (fun σ => cnf σ cs = true ∧ Holds U j σ) ns[j]
  lower : ∀ j (h : j < ns.length), Lower cs n O V K (pat U j) ns[j]

theorem TableOk.of {cs n S O V U K} (f : Nat → Nat)
    (h : ∀ j, j < 2 ^ U.length → Upper n (V &&& S) (fun σ => cnf σ cs = true ∧ Holds U j σ) (f j) ∧ Lower cs n O V K (pat U j) (f j)) :
    TableOk cs n S O V U K ((List.range (2 ^ U.length)).map f) := by
  refine ⟨by simp, fun j hj => ?_, fun j hj => ?_⟩
  · have hj' : j < 2 ^ U.length := by simpa using hj
    simpa using (h j hj').1
  · have hj' : j < 2 ^ U.length := by simpa using hj
    simpa using (h j hj').2

theorem getD_get {xs : List Nat} {j : Nat} (h : j < xs.length) : xs.getD j 0 = xs[j] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-! `leaf` -/

/-- Is the clause true in entry `j`? The variable of `c[t]` is at place `ps[t]` of the scope. -/
def trueAt (c : List Int) (ps : List Nat) (j : Nat) : Bool :=
  (List.range c.length).any fun t => decide (j.testBit (ps.getD t 0) = decide (0 < c.getD t 0))

theorem leaf_ok {cs n S O i c U ps} (hi : cs[i]? = some c) (hs : Scope n c) (hU : Asc n U)
    (hat : ∀ t (h : t < c.length), U[ps.getD t 0]? = some (c[t].natAbs : Int)) :
    TableOk cs n S O (setN U) U (2 ^ i) ((List.range (2 ^ U.length)).map fun j => if trueAt c ps j then 1 else 0) := by
  refine TableOk.of _ fun j _ => ?_
  have key : ∀ t (h : t < c.length), (if j.testBit (ps.getD t 0) = decide (0 < c[t]) then c[t] else -c[t]) ∈ pat U j := by
    intro t h
    obtain ⟨hk, e⟩ := List.getElem?_eq_some_iff.mp (hat t h)
    refine mem_pat.mpr ⟨_, hk, ?_⟩
    have h0 := (hs _ (List.getElem_mem h)).1
    rw [e]
    cases j.testBit (ps.getD t 0) <;> by_cases hp : 0 < c[t] <;> simp [hp] <;> omega
  by_cases ht : trueAt c ps j = true
  · rw [ifp ht]
    obtain ⟨t, ht1, ht2⟩ := List.any_eq_true.mp ht
    have ht1 := List.mem_range.mp ht1
    rw [List.getD_eq_getElem?_getD (l := c), List.getElem?_eq_getElem ht1, Option.getD_some] at ht2
    have hm : c[t] ∈ pat U j := by
      have := key t ht1
      rwa [ifp (by simpa using ht2)] at this
    refine ⟨Upper.one fun σ τ hσ hτ v hv => hσ.2.agree hτ.2 hU (in_and.mp hv).1.2.2,
      ⟨[way U j], rfl, List.pairwise_singleton _ _, fun τ hτ => ?_⟩⟩
    rw [List.mem_singleton.mp hτ]
    refine ⟨fun i' c' hc' hK => ?_, fun l hl => ⟨pat_in hU hl, way_holds hU j l hl⟩⟩
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hK
    subst hK
    cases hi.symm.trans hc'
    exact ⟨c[t], List.getElem_mem ht1, pat_in hU hm, way_holds hU j _ hm⟩
  · rw [ifn ht]
    refine ⟨Upper.never fun σ hσ => ?_, lower_zero _ _ _ _ _ _⟩
    have hc : clause σ c = true := List.all_eq_true.mp hσ.1 c (List.mem_of_getElem? hi)
    obtain ⟨l, hl, hlit⟩ := List.any_eq_true.mp hc
    obtain ⟨t, ht1, rfl⟩ := List.getElem_of_mem hl
    have h0 := (hs _ (List.getElem_mem ht1)).1
    have hne : ¬ j.testBit (ps.getD t 0) = decide (0 < c[t]) := fun e => ht (List.any_eq_true.mpr ⟨t, List.mem_range.mpr ht1, by
      rw [List.getD_eq_getElem?_getD (l := c), List.getElem?_eq_getElem ht1, Option.getD_some]; simpa using e⟩)
    have := hσ.2 _ (key t ht1)
    rw [ifn hne, lit_neg h0, hlit] at this
    cases this

/-! `join` -/

/-- The literals of the smaller entry are among those of the larger one. -/
theorem pat_pick {U Ux : List Int} {px : List Nat} (j : Nat) (hlx : px.length = Ux.length)
    (hax : ∀ p (h : p < Ux.length), U[px.getD p 0]? = some Ux[p]) : ∀ l ∈ pat Ux (pickN j px), l ∈ pat U j := by
  intro l hl
  obtain ⟨p, hp, rfl⟩ := mem_pat.mp hl
  obtain ⟨hk, e⟩ := List.getElem?_eq_some_iff.mp (hax p hp)
  have e' : px.getD p 0 = px[p]'(by omega) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [pickN_testBit j px (by omega), ← e', ← e]
  exact mem_pat.mpr ⟨_, hk, rfl⟩

/-- The value of a variable of the smaller scope, in the larger entry. -/
theorem pick_bit {n : Nat} {U Ux : List Int} {px : List Nat} (j : Nat) (hU : Asc n U) (hlx : px.length = Ux.length)
    (hax : ∀ p (h : p < Ux.length), U[px.getD p 0]? = some Ux[p]) {p r : Nat} (hp : p < Ux.length) (hr : r < U.length) (e : Ux[p] = U[r]) :
    (pickN j px).testBit p = j.testBit r := by
  obtain ⟨hk, e1⟩ := List.getElem?_eq_some_iff.mp (hax p hp)
  have e' : px.getD p 0 = px[p]'(by omega) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [pickN_testBit j px (by omega), ← e', hU.inj hk hr (e1.trans e)]

theorem join_ok {cs n S O V W Ux Uy U K K' xs ys px py} (hx : TableOk cs n S O V Ux K xs) (hy : TableOk cs n S O W Uy K' ys)
    (hUx : Asc n Ux) (hUy : Asc n Uy) (hU : Asc n U) (hset : setN U = setN Ux ||| setN Uy)
    (hcom : V &&& W &&& (setN Ux &&& setN Uy) = V &&& W)
    (hlx : px.length = Ux.length) (hax : ∀ p (h : p < Ux.length), U[px.getD p 0]? = some Ux[p])
    (hly : py.length = Uy.length) (hay : ∀ p (h : p < Uy.length), U[py.getD p 0]? = some Uy[p]) :
    TableOk cs n S O (V ||| W) U (K ||| K') ((List.range (2 ^ U.length)).map fun j => xs.getD (pickN j px) 0 * ys.getD (pickN j py) 0) := by
  refine TableOk.of _ fun j _ => ?_
  have hjx : pickN j px < xs.length := by rw [hx.size, ← hlx]; exact pickN_lt j px
  have hjy : pickN j py < ys.length := by rw [hy.size, ← hly]; exact pickN_lt j py
  rw [getD_get hjx, getD_get hjy]
  have subx := pat_pick j hlx hax
  have suby := pat_pick j hly hay
  refine ⟨((hx.upper _ hjx).join (hy.upper _ hjy)).weaken fun σ hσ =>
    ⟨⟨hσ.1, fun l hl => hσ.2 l (subx l hl)⟩, hσ.1, fun l hl => hσ.2 l (suby l hl)⟩, ?_⟩
  refine ((hx.lower _ hjx).join (hy.lower _ hjy) ?_).fewer ?_
  · intro σ τ hσ hτ v hV hW
    have hb : (V &&& W).testBit v = true := by rw [Nat.testBit_and, hV.2.2, hW.2.2]; rfl
    rw [← hcom] at hb
    simp only [Nat.testBit_and, Bool.and_eq_true] at hb
    obtain ⟨p, hp, ep⟩ := (mem_setN hUx).mp hb.2.1
    obtain ⟨q, hq, eq⟩ := (mem_setN hUy).mp hb.2.2
    obtain ⟨hk, e1⟩ := List.getElem?_eq_some_iff.mp (hax p hp)
    have h1 := Holds.value (j := pickN j px) hσ hUx hp
    have h2 := Holds.value (j := pickN j py) hτ hUy hq
    rw [ep, Int.natAbs_natCast] at h1
    rw [eq, Int.natAbs_natCast] at h2
    rw [h1, h2, pick_bit j hU hlx hax hp hk e1.symm, pick_bit j hU hly hay hq hk (eq.trans (ep.symm.trans e1.symm))]
  · intro l hl
    obtain ⟨r, hr, rfl⟩ := mem_pat.mp hl
    have hp := hU.pos r hr
    have hb : (setN U).testBit U[r].natAbs = true := (mem_setN hU).mpr ⟨r, hr, by omega⟩
    rw [hset, Nat.testBit_or, Bool.or_eq_true] at hb
    rcases hb with hb | hb
    · obtain ⟨p, hp', e⟩ := (mem_setN hUx).mp hb
      have e : Ux[p] = U[r] := by omega
      refine List.mem_append_left _ (mem_pat.mpr ⟨p, hp', ?_⟩)
      rw [pick_bit j hU hlx hax hp' hr e, e]
    · obtain ⟨p, hp', e⟩ := (mem_setN hUy).mp hb
      have e : Uy[p] = U[r] := by omega
      refine List.mem_append_right _ (mem_pat.mpr ⟨p, hp', ?_⟩)
      rw [pick_bit j hU hly hay hp' hr e, e]

/-! A variable leaves the scope -/

theorem erase_length {U : List Int} {k : Nat} (hk : k < U.length) : (U.eraseIdx k).length + 1 = U.length := by
  rw [List.length_eraseIdx, ifp hk]; omega

theorem pat_ins_sub {U : List Int} {k : Nat} (hk : k < U.length) (j : Nat) (b : Bool) :
    ∀ l ∈ pat (U.eraseIdx k) j, l ∈ pat U (ins j k b) := by
  intro l hl
  obtain ⟨p, hp, rfl⟩ := mem_pat.mp hl
  have hl := erase_length hk
  rw [List.getElem_eraseIdx]
  by_cases h : p < k
  · exact mem_pat.mpr ⟨p, by omega, by rw [ins_testBit, ifp h]; simp [h]⟩
  · exact mem_pat.mpr ⟨p + 1, by omega, by rw [ins_testBit, ifn (show ¬ p + 1 < k by omega), ifn (show ¬ p + 1 = k by omega)]; simp [h]⟩

theorem pat_ins_mem {U : List Int} {k : Nat} (hk : k < U.length) (j : Nat) (b : Bool) :
    (if b = true then U[k] else -U[k]) ∈ pat U (ins j k b) :=
  mem_pat.mpr ⟨k, hk, by rw [ins_testBit, ifn (Nat.lt_irrefl k), ifp rfl]⟩

theorem pat_ins_cases {U : List Int} {k : Nat} (hk : k < U.length) (j : Nat) (b : Bool) :
    ∀ l ∈ pat U (ins j k b), l ∈ pat (U.eraseIdx k) j ∨ l = if b = true then U[k] else -U[k] := by
  intro l hl
  obtain ⟨q, hq, rfl⟩ := mem_pat.mp hl
  have hl := erase_length hk
  rw [ins_testBit]
  by_cases h : q < k
  · exact .inl (mem_pat.mpr ⟨q, by omega, by rw [List.getElem_eraseIdx, ifp h]; simp [h]⟩)
  · by_cases e : q = k
    · subst e; exact .inr (by rw [ifn h, ifp rfl])
    · obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
      refine .inl (mem_pat.mpr ⟨m, by omega, ?_⟩)
      rw [ifn h, ifn e, List.getElem_eraseIdx]
      simp [show ¬ m < k by omega]

/-- A model of the smaller entry is one of one of the two larger ones. -/
theorem holds_cases {n : Nat} {U : List Int} {k : Nat} (hU : Asc n U) (hk : k < U.length) {j : Nat} {σ : Assignment}
    (h : Holds (U.eraseIdx k) j σ) : Holds U (ins j k false) σ ∨ Holds U (ins j k true) σ := by
  have h0 : U[k] ≠ 0 := by have := hU.pos k hk; omega
  cases e : lit σ U[k]
  · refine .inl fun l hl => (pat_ins_cases hk j false l hl).elim (h l) fun e' => ?_
    rw [e', ifn (by simp), lit_neg h0, e]; rfl
  · refine .inr fun l hl => (pat_ins_cases hk j true l hl).elim (h l) fun e' => ?_
    rw [e', ifp rfl, e]

theorem ins_inside {U : List Int} {k : Nat} (hk : k < U.length) {xs : List Nat} (hs : xs.length = 2 ^ U.length) {j : Nat}
    (hj : j < 2 ^ (U.eraseIdx k).length) (b : Bool) : ins j k b < xs.length := by
  have := erase_length hk
  rw [hs, ← this]
  exact ins_lt b hj (by omega)

theorem sum_ok {cs n S O V U K xs k} (hx : TableOk cs n S O V U K xs) (hU : Asc n U) (hk : k < U.length)
    (hO : O.testBit U[k].natAbs = true) :
    TableOk cs n S O V (U.eraseIdx k) K
      ((List.range (2 ^ (U.eraseIdx k).length)).map fun j => xs.getD (ins j k false) 0 + xs.getD (ins j k true) 0) := by
  refine TableOk.of _ fun j hj => ?_
  have h0 := ins_inside hk hx.size hj false
  have h1 := ins_inside hk hx.size hj true
  have hz : U[k] ≠ 0 := by have := hU.pos k hk; omega
  rw [getD_get h0, getD_get h1]
  refine ⟨(hx.upper _ h0).split (hx.upper _ h1) fun σ hσ => (holds_cases hU hk hσ.2).imp (⟨hσ.1, ·⟩) (⟨hσ.1, ·⟩), ?_⟩
  have := (hx.lower _ h0).sum (hx.lower _ h1) (l := -U[k]) (D := pat (U.eraseIdx k) j) (by omega)
    (by simpa using pat_ins_mem hk j false) (by simpa using pat_ins_mem hk j true) (by rwa [Int.natAbs_neg])
    (fun m hm => ⟨pat_ins_sub hk j false m hm, pat_ins_sub hk j true m hm⟩)
  rwa [Nat.and_self] at this

theorem any_ok {cs n S O V U K xs k} (hx : TableOk cs n S O V U K xs) (hU : Asc n U) (hk : k < U.length)
    (hS : S.testBit U[k].natAbs = false) (hin : V &&& S &&& setN U = V &&& S) :
    TableOk cs n S O V (U.eraseIdx k) K
      ((List.range (2 ^ (U.eraseIdx k).length)).map fun j => if 0 < xs.getD (ins j k false) 0 + xs.getD (ins j k true) 0 then 1 else 0) := by
  refine TableOk.of _ fun j hj => ?_
  have h0 := ins_inside hk hx.size hj false
  have h1 := ins_inside hk hx.size hj true
  have hl := erase_length hk
  rw [getD_get h0, getD_get h1]
  have up := (hx.upper _ h0).split (hx.upper _ h1) fun σ (hσ : cnf σ cs = true ∧ Holds (U.eraseIdx k) j σ) =>
    (holds_cases hU hk hσ.2).imp (⟨hσ.1, ·⟩) (⟨hσ.1, ·⟩)
  by_cases hpos : 0 < xs[ins j k false] + xs[ins j k true]
  · rw [ifp hpos]
    constructor
    · refine Upper.one fun σ τ hσ hτ v hv => hσ.2.agree hτ.2 (hU.erase k) ?_
      have hb : (V &&& S).testBit v = true := hv.2.2
      rw [← hin, Nat.testBit_and, Bool.and_eq_true] at hb
      obtain ⟨r, hr, e⟩ := (mem_setN hU).mp hb.2
      have hrk : r ≠ k := by
        rintro rfl
        rw [e, Int.natAbs_natCast, (in_and.mp hv).2] at hS
        cases hS
      by_cases h : r < k
      · exact (mem_setN (hU.erase k)).mpr ⟨r, by omega, by rw [List.getElem_eraseIdx]; simp [h, e]⟩
      · obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
        exact (mem_setN (hU.erase k)).mpr ⟨m, by omega, by rw [List.getElem_eraseIdx]; simp [show ¬ m < k by omega, e]⟩
    · by_cases ha : 0 < xs[ins j k false]
      · obtain ⟨a, ea⟩ : ∃ a, xs[ins j k false] = a + 1 := ⟨xs[ins j k false] - 1, by omega⟩
        have := hx.lower _ h0
        rw [ea] at this
        exact this.first.fewer (pat_ins_sub hk j false)
      · obtain ⟨a, ea⟩ : ∃ a, xs[ins j k true] = a + 1 := ⟨xs[ins j k true] - 1, by omega⟩
        have := hx.lower _ h1
        rw [ea] at this
        exact this.first.fewer (pat_ins_sub hk j true)
  · rw [ifn hpos]
    have e : xs[ins j k false] + xs[ins j k true] = 0 := by omega
    rw [e] at up
    exact ⟨up, lower_zero _ _ _ _ _ _⟩

/-! `close` -/

theorem close_ok {cs n S O V K xs} (hx : TableOk cs n S O V [] K xs) : ∃ k, xs = [k] ∧ ComponentOk cs n S O V [] K k := by
  have hs := hx.size
  match xs, hs with
  | [k], _ =>
    refine ⟨k, rfl, ⟨(hx.upper 0 (by simp)).weaken fun σ hσ => ⟨hσ.1, fun l hl => ?_⟩, hx.lower 0 (by simp)⟩⟩
    simp [pat] at hl

end Cert.Tables
