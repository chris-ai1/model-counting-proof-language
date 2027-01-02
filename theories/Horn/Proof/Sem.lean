import Horn.Proof.Ok
/-
What the facts say, as mathematics, and `look`.
-/
namespace Cert.Horn
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Diagrams

set_option linter.unusedSimpArgs false

/-! The facts -/

/-- A fact as `Facts.lean` has it. -/
def toFt (n : Nat) (s : RFact) : Ft := ⟨s.both, s.a.toNat, s.b.toNat, varN n s.v, s.r.toNat, s.lo.toNat, s.hi.toNat⟩

theorem fget_eq {fs : List RFact} {k : Nat} (h : k < fs.length) : fget fs k = fs[k] := getD_eq h

theorem factOkB_ok {n : Nat} {ds : List Raw} {fs : List RFact} (hs : shapedB n ds = true) {k : Nat} (hk : k < fs.length)
    (h : factOkB ds fs k = true) :
    0 ≤ (fget fs k).a ∧ 0 ≤ (fget fs k).b ∧ 0 ≤ (fget fs k).r ∧
      FactOk (nds ds) (fs.map (toFt n)) k (toFt n (fget fs k)) := by
  unfold factOkB at h
  simp only at h
  generalize fget fs k = s at h ⊢
  obtain ⟨both, a, b, v, r, lo, hi⟩ := s
  simp only at h ⊢
  split at h
  · rename_i hr
    obtain ⟨A, rfl⟩ := Int.eq_ofNat_of_zero_le hr.1
    obtain ⟨B, rfl⟩ := Int.eq_ofNat_of_zero_le hr.2.2.1
    obtain ⟨R, rfl⟩ := Int.eq_ofNat_of_zero_le hr.2.2.2.2.1
    refine ⟨by omega, by omega, by omega, ?_⟩
    simp only [FactOk, toFt, Int.toNat_natCast, nds_length]
    refine ⟨by omega, by omega, by omega, ?_⟩
    split at h
    · rename_i hv
      subst hv
      simp only [varN, ite_true]
      simp only [plainB] at h
      cases both <;> simp at h ⊢ <;> omega
    · rename_i hv
      have hv' : varN n v ≠ 0 := fun e => hv (varN_zero.mp e)
      simp only [hv', ite_false]
      split at h
      · rename_i hl
        obtain ⟨L, rfl⟩ := Int.eq_ofNat_of_zero_le hl.1
        obtain ⟨H, rfl⟩ := Int.eq_ofNat_of_zero_le hl.2.2.1
        rw [Bool.and_eq_true] at h
        intro t
        have hA : A < ds.length := by omega
        have hB : B < ds.length := by omega
        have hR : R < ds.length := by omega
        have side : ∀ (j : Nat) (hj : j < k), sideB ds ⟨both, A, B, v, R, L, H⟩ (fget fs j) t = true →
            ∃ (j' : Nat) (hj' : j' < (fs.map (toFt n)).length), j' < k ∧ (fs.map (toFt n))[j'].both = both ∧
              ((fs.map (toFt n))[j'].a = below (nds ds) A (varN n v) t ∧ (fs.map (toFt n))[j'].b = below (nds ds) B (varN n v) t ∨
                (fs.map (toFt n))[j'].a = below (nds ds) B (varN n v) t ∧ (fs.map (toFt n))[j'].b = below (nds ds) A (varN n v) t) ∧
              (fs.map (toFt n))[j'].r = below (nds ds) R (varN n v) t := by
          intro j hj hsd
          refine ⟨j, by simp; omega, hj, ?_⟩
          simp only [List.getElem_map, toFt]
          rw [← fget_eq (by omega)]
          simp only [sideB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hsd
          simp only [Int.toNat_natCast] at hsd
          rw [belowI_eq t hs hA hv, belowI_eq t hs hB hv, belowI_eq t hs hR hv] at hsd
          obtain ⟨⟨h1, h2⟩, h3⟩ := hsd
          refine ⟨h1, ?_, by rw [h3]; simp⟩
          rcases h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · left; rw [e1, e2]; simp
          · right; rw [e1, e2]; simp
        cases t
        · exact side L (by omega) (by simpa using h.1)
        · exact side H (by omega) (by simpa using h.2)
      · cases h
  · cases h

/-- What a good list of facts says. -/
structure FactsGood (n : Nat) (ds : List Raw) (fs : List RFact) : Prop where
  shaped : shapedB n ds = true
  ok : factsOkB ds fs 0 = true

/-- Node `r` is the `and` (`both`) or the `or` of the nodes `a` and `b`. -/
def Is (ds : List Raw) (both : Bool) (a b r : Int) : Prop :=
  0 ≤ a ∧ a < ds.length ∧ 0 ≤ b ∧ b < ds.length ∧ 0 ≤ r ∧ r < ds.length ∧
    ∀ σ, ev (nds ds) σ r.toNat = op both (ev (nds ds) σ a.toNat) (ev (nds ds) σ b.toNat)

theorem FactsGood.fact {n : Nat} {ds : List Raw} {fs : List RFact} (g : FactsGood n ds fs) {k : Nat} (hk : k < fs.length) :
    Is ds (fget fs k).both (fget fs k).a (fget fs k).b (fget fs k).r := by
  have all : ∀ j (hj : j < fs.length), factOkB ds fs j = true := fun j hj => by
    have := all_range g.ok (i := j) (by omega)
    simpa using this
  have hok : ∀ j (hj : j < (fs.map (toFt n)).length), FactOk (nds ds) (fs.map (toFt n)) j (fs.map (toFt n))[j] := by
    intro j hj
    have hj' : j < fs.length := by simpa using hj
    have := (factOkB_ok g.shaped hj' (all j hj')).2.2.2
    rw [fget_eq hj'] at this
    simpa using this
  obtain ⟨h0a, h0b, h0r, hf⟩ := factOkB_ok g.shaped hk (all k hk)
  obtain ⟨ha, hb, hr, -⟩ := hf
  simp only [toFt, nds_length] at ha hb hr
  refine ⟨h0a, by omega, h0b, by omega, h0r, by omega, fun σ => ?_⟩
  have := facts_sound (shapedB_in g.shaped).1 hok σ k (by simpa using hk)
  simp only [List.getElem_map, toFt] at this
  rw [← fget_eq hk] at this
  exact this

/-! `look` -/

theorem look_some {fp : Pieces RFact} (hf : fp.fit = true) {w a b : Int} {both : Bool} {x : Value}
    (h : horn.look.call [piecesV factV fp, .int w, .bool both, .int a, .int b] = some x) :
    ∃ k : Nat, w = k ∧ k < fp.all.length ∧ (fget fp.all k).both = both ∧
      ((fget fp.all k).a = a ∧ (fget fp.all k).b = b ∨ (fget fp.all k).a = b ∧ (fget fp.all k).b = a) ∧ x = .int (fget fp.all k).r := by
  have cFactAt : horn.look.calls[horn.factAt.pos]? = some horn.factAt.call := rfl
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨y, hy, rfl⟩ := set_some h1
  rw [eval_call cFactAt (vs := [piecesV factV fp, .int w]) (by ev [horn.look, List.replicate])] at hy
  obtain ⟨m, rfl, hl, rfl⟩ := factAt_some hf hy
  obtain ⟨hq, rfl⟩ := require_some h
  refine ⟨m, rfl, hl, ?_⟩
  generalize fget fp.all m = s at hq hr ⊢
  obtain ⟨both', a', b', v', r', lo', hi'⟩ := s
  ev_at hq [factV, horn.look, List.replicate]
  ev_at hr [factV, horn.look, List.replicate]
  refine ⟨?_, ?_, hr.symm⟩
  · simpa using hq.1
  · simpa using hq.2

variable {C : Calls}

/-- A call of `look` in the body of a function, with a good list of facts. -/
theorem look_eval (hC : C[horn.look.pos]? = some horn.look.call) {n : Nat} {ds : List Raw} {fp : Pieces RFact} (g : FactsGood n ds fp.all)
    (hf : fp.fit = true) {args : Expr} {env : Env} {w a b : Int} {both : Bool} {x : Value}
    (h : (Expr.call horn.look.pos args).eval C env = some x)
    (ha : args.eval C env = some (.list ⟨[piecesV factV fp, .int w, .bool both, .int a, .int b]⟩)) :
    ∃ r : Int, x = .int r ∧ Is ds both a b r := by
  rw [eval_call hC ha] at h
  obtain ⟨k, rfl, hk, eb, eab, rfl⟩ := look_some hf h
  refine ⟨_, rfl, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, he⟩ := g.fact hk
  rw [eb] at he
  rcases eab with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1] at h1 h2; rw [e2] at h3 h4; rw [e1, e2] at he
    exact ⟨h1, h2, h3, h4, h5, h6, he⟩
  · rw [e1] at h1 h2; rw [e2] at h3 h4; rw [e1, e2] at he
    exact ⟨h3, h4, h1, h2, h5, h6, fun σ => by rw [he, op_comm]⟩

/-- A call of `nodeAt` in the body of a function, with the nodes of a Horn. -/
theorem node_eval (hC : C[horn.nodeAt.pos]? = some horn.nodeAt.call) {np : Pieces Raw} (hf : np.fit = true) {args : Expr} {env : Env} {x : Int}
    {y : Value} (h : (Expr.call horn.nodeAt.pos args).eval C env = some y) (ha : args.eval C env = some (.list ⟨[piecesV nodeV np, .int x]⟩)) :
    ∃ X : Nat, x = X ∧ X < np.all.length ∧ y = nodeV (rget np.all X) := by
  rw [eval_call hC ha] at h
  exact nodeAt_some hf h

/-! The gates are good -/

theorem lget_ne {xs : List (List Int)} {v : Nat} (h : lget xs v ≠ []) : v < xs.length := by
  apply Classical.byContradiction; intro hv
  exact h (by simp [lget, List.getD_eq_getElem?_getD, List.getElem?_eq_none (show xs.length ≤ v by omega)])

theorem toGates_ok {n : Nat} {cs : List (List Int)} {lit : List Int} {G : Nat} {forcing : List (List Int)} {order place : List Int}
    (hg : gatesOkB n lit G = true) (hf : forcingOkB n cs lit forcing order place = true) :
    (toGates cs lit forcing order place).Ok := by
  obtain ⟨hl, h0, hv⟩ := gatesOkB_facts hg
  have hf' := hf
  simp only [forcingOkB, Bool.and_eq_true, decide_eq_true_eq] at hf'
  obtain ⟨⟨⟨⟨-, hfl⟩, hpl⟩, ho⟩, hb⟩ := hf'
  have hby : ∀ v, lget forcing v ≠ [] → placedB order place v = true ∧ (lget forcing v).all (clauseOkB cs lit forcing place v) = true := by
    intro v hne
    have := all_range hb (lget_ne hne)
    unfold forcedByB at this
    rw [ite_eq_left (List.length_pos_iff.mpr hne), Bool.and_eq_true] at this
    exact this
  have hpos : ∀ v, lget forcing v ≠ [] → 0 ≤ iget place v ∧ iget place v < order.length ∧ iget order (iget place v).toNat = v := by
    intro v hne
    have := (hby v hne).1
    unfold placedB at this
    split at this
    · rename_i h; exact ⟨h.1, h.2, by simpa using this⟩
    · cases this
  refine ⟨h0, fun v => ?_, fun k hk => ?_, fun v hne => ?_, fun v j hj => ?_⟩
  · show iget lit v = 0 ∨ iget lit v = v ∨ iget lit v = -(v : Int)
    by_cases hvn : v ≤ n
    · exact (hv v hvn).1
    · left; simp [iget, List.getD_eq_getElem?_getD, List.getElem?_eq_none (show lit.length ≤ v by omega)]
  · simp only [toGates, List.length_map] at hk ⊢
    have := all_range ho hk
    unfold orderB at this
    split at this
    · rename_i hr
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at this
      simp only [List.getElem_map, ← iget_eq hk]
      exact ⟨this.2, by rw [this.1]; simp⟩
    · cases this
  · simp only [toGates, ne_eq, List.map_eq_nil_iff] at hne ⊢
    obtain ⟨p0, p1, p2⟩ := hpos v hne
    refine ⟨by simp; omega, ?_⟩
    simp only [List.getElem_map]
    rw [← iget_eq (by omega), p2]; simp
  · simp only [toGates, List.mem_map] at hj
    obtain ⟨j0, hj0, rfl⟩ := hj
    have hne : lget forcing v ≠ [] := List.ne_nil_of_mem hj0
    have := List.all_eq_true.mp (hby v hne).2 j0 hj0
    unfold clauseOkB at this
    split at this
    · rename_i hr
      simp only [forcesB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq, Bool.or_eq_true] at this
      have ecl : (toGates cs lit forcing order place).cl j0.toNat = lget cs j0.toNat := rfl
      simp only [ecl, toGates]
      obtain ⟨hall, l0, hl0, el0⟩ := this
      refine ⟨el0 ▸ hl0, fun l hl hne' => ?_⟩
      have := (hall l hl).resolve_left hne'
      unfold otherB at this
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
      refine ⟨this.1, fun hnz hfn => ?_⟩
      have hfn' : lget forcing l.natAbs ≠ [] := by simpa [List.map_eq_nil_iff] using hfn
      have hc := this.2
      rw [ite_eq_left (by simp [hnz, List.length_pos_iff.mpr hfn'])] at hc
      have a := hpos l.natAbs hfn'
      have b := hpos v hne
      simp only [decide_eq_true_eq] at hc
      omega
    · cases this

/-! What `horned` says for one assignment -/

/-- What `rowB` says, as a proposition. `L` is the list of forced literals. -/
structure RowP (cs : List (List Int)) (G : Gates) (L fix func up : List Int) (out K : Nat) (ns : List Nd) (ps : List RPart)
    (σ : Assignment) : Prop where
  model_out : cnf σ cs = true → ev ns σ out = false
  model_up : cnf σ cs = true → ∀ v < L.length, iget L v ≠ 0 → lit σ (iget L v) = true → ev ns σ (iget up v).toNat = true
  fixed : ev ns σ out = false → ∀ v < fix.length, iget fix v ≠ 0 → lit σ (iget fix v) = true
  defined : ev ns σ out = false → ∀ v < L.length,
    if K.testBit v then ev ns σ (iget func v).toNat = lit (G.least σ) (iget L v) else iget func v = 0
  model_bad : cnf σ cs = true → ∀ p < ps.length, ev ns σ (pget ps p).bad.toNat = false
  settled : ∀ p < ps.length, ev ns σ (pget ps p).bad.toNat = false → ev ns σ out = false →
    settledB cs (pget ps p).vars.toNat (pget ps p).clauseSet.toNat (G.least σ) = true

theorem rowB_iff {cs : List (List Int)} {G : Gates} {L fix func up : List Int} {out K : Nat} {ns : List Nd} {ps : List RPart}
    {σ : Assignment} : rowB cs G L fix func up out K ns ps σ = true ↔ RowP cs G L fix func up out K ns ps σ := by
  simp only [rowB, boundedB, fixedB, definedB, partsHoldB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun hm => ?_, fun hm v hv h0 hl => ?_, fun ho v hv h0 => ?_, fun ho v hv => ?_, fun hm p hp => ?_, fun p hp hb ho => ?_⟩
    · rcases h1 with h | h
      · rw [hm] at h; cases h
      · exact h.1
    · rcases h1 with h | h
      · rw [hm] at h; cases h
      · rcases h.2 v hv with h' | h' | h'
        · exact absurd h' h0
        · rw [hl] at h'; cases h'
        · exact h'
    · rcases h2 with h | h
      · rw [ho] at h; cases h
      · rcases h.1 v hv with h' | h'
        · exact absurd h' h0
        · exact h'
    · rcases h2 with h | h
      · rw [ho] at h; cases h
      · have := h.2 v hv
        by_cases hk : K.testBit v = true
        · simpa [hk] using this
        · simpa [hk] using this
    · rcases (h3 p hp).1 with h | h
      · rw [hm] at h; cases h
      · exact h
    · rcases (h3 p hp).2 with (h | h) | h
      · rw [hb] at h; cases h
      · rw [ho] at h; cases h
      · exact h
  · intro h
    refine ⟨⟨?_, ?_⟩, fun p hp => ⟨?_, ?_⟩⟩
    · cases hm : cnf σ cs
      · exact .inl rfl
      · refine .inr ⟨h.model_out hm, fun v hv => ?_⟩
        by_cases h0 : iget L v = 0
        · exact .inl h0
        · cases hl : lit σ (iget L v)
          · exact .inr (.inl rfl)
          · exact .inr (.inr (h.model_up hm v hv h0 hl))
    · cases ho : ev ns σ out
      · refine .inr ⟨fun v hv => ?_, fun v hv => ?_⟩
        · by_cases h0 : iget fix v = 0
          · exact .inl h0
          · exact .inr (h.fixed ho v hv h0)
        · have := h.defined ho v hv
          by_cases hk : K.testBit v = true
          · simpa [hk] using this
          · simpa [hk] using this
      · exact .inl rfl
    · cases hm : cnf σ cs
      · exact .inl rfl
      · exact .inr (h.model_bad hm p hp)
    · cases hb : ev ns σ (pget ps p).bad.toNat
      · cases ho : ev ns σ out
        · exact .inr (h.settled p hp hb ho)
        · exact .inl (.inr rfl)
      · exact .inl (.inl rfl)

theorem hornedB_iff {n : Nat} {cs : List (List Int)} {L : List Int} {forcing : List (List Int)} {order place fix : List Int}
    {out K : Nat} {func up : List Int} {ds : List Raw} {ps : List RPart} :
    hornedB n cs L forcing order place fix out K func up ds ps = true ↔
      ∀ r ∈ table n, RowP cs (toGates cs L forcing order place) L fix func up out K (nds ds) ps (ofRow r) := by
  simp only [hornedB, List.all_eq_true, rowB_iff]

/-! Nodes -/

/-- A node of the variable of `l`, with nodes 0 and 1 below it: it is true where `l` is false. -/
theorem ev_litnode {n : Nat} {ds : List Raw} (hs : shapedB n ds = true) {x : Nat} (hx : x < ds.length) {l : Int}
    (hv : (rget ds x).1 = (l.natAbs : Int)) (h0 : l ≠ 0)
    (hlh : (l < 0 ∧ (rget ds x).2.1 = 0 ∧ (rget ds x).2.2 = 1) ∨ (0 < l ∧ (rget ds x).2.1 = 1 ∧ (rget ds x).2.2 = 0))
    (σ : Assignment) : ev (nds ds) σ x = !lit σ l := by
  have hS := (shapedB_in hs).1
  have hr : rget ds x = ds[x] := getD_eq hx
  rw [hr] at hv hlh
  have h2 : 2 ≤ x := by
    apply Classical.byContradiction; intro h2
    have := shapedB_node hs hx
    simp only [nodeB, show x < 2 by omega, ite_true, decide_eq_true_eq] at this
    omega
  rw [ev_node hS σ (by simpa using hx) h2, nds_get hx]
  simp only
  unfold lit
  rcases hlh with ⟨hl, e1, e2⟩ | ⟨hl, e1, e2⟩
  · rw [e1, e2, hv]
    simp only [Int.toNat_natCast, Int.toNat_zero, Int.toNat_one, ev_zero hS, ev_one hS, hl, ite_true]
    cases σ l.natAbs <;> rfl
  · rw [e1, e2, hv]
    simp only [Int.toNat_natCast, Int.toNat_zero, Int.toNat_one, ev_zero hS, ev_one hS, show ¬ l < 0 by omega, ite_false]
    cases σ l.natAbs <;> rfl

/-- The value of a node depends only on the variables 1 .. n. -/
theorem ev_agree {n : Nat} {ds : List Raw} (hs : shapedB n ds = true) {σ τ : Assignment}
    (h : ∀ v, 1 ≤ v → v ≤ n → σ v = τ v) : ∀ i, ev (nds ds) σ i = ev (nds ds) τ i := by
  have hS := shapedB_in hs
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    by_cases hi : i < ds.length
    · by_cases h2 : 2 ≤ i
      · have hi' : i < (nds ds).length := by simpa using hi
        rw [ev_node hS.1 σ hi' h2, ev_node hS.1 τ hi' h2]
        obtain ⟨h0, hlo, hhi⟩ := (hS.1.2 i hi').2 h2
        rw [h _ (by omega) (hS.2 i hi'), ih _ hlo, ih _ hhi]
      · have hi' : i < (nds ds).length := by simpa using hi
        rw [ev_same σ hi', ev_same τ hi', ifp (by omega), ifp (by omega)]
    · have e : ∀ ρ, ev (nds ds) ρ i = false := fun ρ => by
        have hl : (vals (nds ds) ρ).length = ds.length := by simp [vals, foldl_length]
        simp [ev, List.getD_eq_getElem?_getD, List.getElem?_eq_none (show (vals (nds ds) ρ).length ≤ i by omega)]
      rw [e, e]

end Cert.Horn
