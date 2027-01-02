import Layers.Proof.Ok
/-
`sweepStart` and `sweepCount`: how a sweep starts from a Horn, and the count at its end.
-/
namespace Cert.Layers
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Diagrams Cert.Horn

set_option linter.unusedSimpArgs false


/-- `count_ok` of `Rel.lean`, for any property of the assignments in place of a node. -/
theorem count_okP {cs : List (List Int)} {n S O V K H : Nat} {p : Assignment → Bool} {xs : List Nat}
    (hm : ∀ σ, cnf σ cs = true → p σ = true)
    (hw : ∀ σ, p σ = true → ∃ τ, Settled cs n V K τ ∧ ∀ v, 1 ≤ v → v ≤ n → H.testBit v = false → τ v = σ v)
    (hon : ∀ σ τ : Assignment, (∀ v ∈ xs, σ v = τ v) → p σ = p τ)
    (hSO : S &&& O = S) (hH : H &&& (V &&& S) = 0) (hxs : ∀ v, v ∈ xs ↔ In n (V &&& S) v) (hd : xs.Nodup) :
    ComponentOk cs n S O V [] K ((ways xs base).countP p) := by
  classical
  rw [List.countP_eq_length_filter]
  refine ⟨⟨_, rfl, fun σ hσ => ?_⟩, ?_⟩
  · refine ⟨fun v => if v ∈ xs then σ v else false, List.mem_filter.mpr ⟨ways_all fun v hv => by simp [hv, base], ?_⟩, fun v hv => ?_⟩
    · rw [hon _ σ (fun v hv => by simp [hv])]
      exact hm σ hσ.1
    · simp [(hxs v).mpr hv]
  · let g (a : Assignment) : Assignment :=
      if h : p a = true then (hw a h).choose else a
    have hg {a} (h : a ∈ (ways xs base).filter p) :
        Settled cs n V K (g a) ∧ ∀ v, 1 ≤ v → v ≤ n → H.testBit v = false → g a v = a v := by
      have h := (List.mem_filter.mp h).2
      simp only [g, dite_eq_left h]
      exact (hw a h).choose_spec
    refine ⟨((ways xs base).filter p).map g, by simp, ?_, fun τ hτ => ?_⟩
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ ((ways_distinct _ hd).sublist List.filter_sublist)
      rintro a b ha hb ⟨x, hx', ne⟩ agree
      have hin := (hxs x).mp hx'
      have hH' : H.testBit x = false := by
        cases e : H.testBit x
        · rfl
        · exact (apart_bit hH e hin.2.2).elim
      have hO : In n (V &&& O) x := by
        obtain ⟨h1, h2⟩ := in_and.mp hin
        refine in_and.mpr ⟨h1, ?_⟩
        have := congrArg (·.testBit x) hSO
        simp only [Nat.testBit_and, h2, Bool.true_and] at this
        exact this
      have := agree x hO
      rw [(hg ha).2 x hin.1 hin.2.1 hH', (hg hb).2 x hin.1 hin.2.1 hH'] at this
      exact ne this
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hτ
      exact ⟨(hg ha).1, by simp⟩

/-- A node that `sweepStart` puts in its state: `out`, or the bad node of a part. -/
def Root (H : HornD) (a : Int) : Prop := a = H.out ∨ ∃ p < H.ps.length, a = (pget H.ps p).bad

variable {C : Calls}

theorem sweepCount_keeps (hS : C[layers.Sweep.invariant.pos]? = some layers.Sweep.invariant.call) (hCo : C[components.Component.invariant.pos]? = some components.Component.invariant.call) :
    Keeps C layers.sweepCount layers.sweepCount.call := by
  intro args v ha h
  refine (component_iff hCo).mpr ?_
  obtain ⟨x, rfl, hx⟩ := promised1 ha
  obtain ⟨⟨n, cs, S, O, V, K, ds, order, rank, ch, done⟩, ok, rfl⟩ := (sweep_iff hS).mp hx
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨hq, rfl⟩ := require_some h
  have hch : ch = [] := by
    ev_at hq [sweepV, len_chunks, layers.sweepCount, List.replicate, Horn.get8]
    exact hq
  subst hch
  obtain ⟨hc, hSO, -, -, hlo, hhi⟩ := ok
  simp only [pendT, List.map_nil, List.sum_nil, Int.add_zero] at hlo hhi
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_trans (Int.natCast_nonneg _) hlo)
  have ho : Scope n ([] : List Int) := by simp [Scope]
  refine ⟨n, cs, S, O, V, [], K, k, hc, ho, hSO, ⟨(upper_iff hc ho).mp (Int.ofNat_le.mp hlo), (lower_iff hc).mp (Int.ofNat_le.mp hhi)⟩, ?_⟩
  refine Option.some.inj (hr.symm.trans ?_)
  ev [sweepV, layers.sweepCount, List.replicate, componentValue, cnfValue, get0, get1, get2, get3, get4, Horn.get9]
  rfl

theorem Root.range {H : HornD} (ok : H.Ok) {a : Int} (h : Root H a) : 0 ≤ a ∧ a < H.ds.length := by
  rcases h with rfl | ⟨p, hp, rfl⟩
  · have := (gateShapedB_facts ok.shape).2.2.2.2.2.1
    omega
  · have := ok.partB hp
    omega

theorem RankedF.mem_iff {n S : Nat} {ds : List Raw} {order rank : List Int} (R : RankedF n S ds order rank) (v : Nat) :
    v ∈ ordN order ↔ In n S v := by
  constructor
  · intro hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    obtain ⟨a, b, c, -⟩ := R.ord i hi
    exact ⟨by omega, by omega, c⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨r0, r1, r2⟩ := R.inv v h2 h3
    obtain ⟨r, er⟩ := Int.eq_ofNat_of_zero_le r0
    have hr : r < order.length := by omega
    rw [er, iget, Int.toNat_natCast, getD_eq hr] at r2
    exact List.mem_map.mpr ⟨order[r], List.getElem_mem hr, by rw [r2]; rfl⟩

/-- What `sweepStart` makes is a sweep. -/
theorem sweepStart_ok {H : HornD} (ok : H.Ok) {X B : Nat} {rs order rank : List Int} (hroot : ∀ a ∈ rs, Root H a)
    (hset : ∀ r ∈ table H.n, (∀ a ∈ rs, ev (nds H.ds) (ofRow r) a.toNat = false) → settledB H.cs X B (H.gates.least (ofRow r)) = true)
    (hG : H.G &&& (X &&& H.S) = 0)
    (hR : layers.ranked.call [.int H.n, .int (X &&& H.S : Nat), nodesV H.ds, ints order, ints rank] = some (.bool true)) :
    SweepD.Ok ⟨H.n, H.cs, H.S, H.O, X, B, H.ds, order, rank, [⟨0, [rs], [1]⟩], 0⟩ := by
  obtain ⟨S', eS, RF⟩ := ranked_facts hR
  obtain rfl : S' = X &&& H.S := by exact_mod_cast eS.symm
  have R := RF.ranked
  have hin := fun a ha => (hroot a ha).range ok
  let ns := nds H.ds
  let p : Assignment → Bool := fun σ => aliveB ns σ (rs.map Int.toNat)
  have agree : ∀ σ, ∃ r ∈ table H.n, (∀ i, ev ns (ofRow r) i = ev ns σ i) ∧ cnf (ofRow r) H.cs = cnf σ H.cs ∧
      ∀ v, 1 ≤ v → v ≤ H.n → ofRow r v = σ v := by
    intro σ
    obtain ⟨r, hr, a⟩ := table_all H.n σ
    exact ⟨r, hr, Horn.ev_agree ok.shaped a, cnf_agree ok.scope a, a⟩
  have co : ComponentOk H.cs H.n H.S H.O X [] B ((ways (ordN order) base).countP p) := by
    refine count_okP (H := H.G) (fun σ hσ => ?_) (fun σ hσ => ?_) (fun σ τ hστ => ?_) ok.so hG RF.mem_iff R.nodup
    · obtain ⟨r, hr, e, ec, -⟩ := agree σ
      have row := hornedB_iff.mp ok.horned r hr
      rw [← ec] at hσ
      refine aliveB_iff.mpr fun a ha => ?_
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      rw [← e]
      rcases hroot b hb with rfl | ⟨q, hq, rfl⟩
      · simpa using row.model_out hσ
      · exact row.model_bad hσ q hq
    · obtain ⟨r, hr, e, -, a⟩ := agree σ
      have hs := hset r hr fun b hb => by
        rw [e]; exact aliveB_iff.mp hσ _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
      refine ⟨_, (settledB_iff ok.scope).mp hs, fun v h1 h2 hv => ?_⟩
      have hg := ((gatesOkB_facts ok.gates).2.2 v h2).2
      rw [hv] at hg
      have h0 : iget H.lit v = 0 := by
        apply Classical.byContradiction; intro h0; simp [h0] at hg
      rw [HornD.gates, least_free (ok := toGates_ok ok.gates ok.forcing) (σ := ofRow r) h0, a v h1 h2]
    · have e : ∀ a, a < ns.length → ev ns σ a = ev ns τ a :=
        ev_on R.shaped (fun i hi h2 => hστ _ (R.tests i hi h2))
      apply Bool.eq_iff_iff.mpr
      simp only [p, aliveB_iff]
      constructor
      · intro h a ha
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        have := hin b hb
        rw [← e _ (by simp [ns]; omega)]; exact h _ ha
      · intro h a ha
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        have := hin b hb
        rw [e _ (by simp [ns]; omega)]; exact h _ ha
  have ho : Scope H.n ([] : List Int) := by simp [Scope]
  have hu := (upper_iff ok.scope ho).mpr co.upper
  have hl := (lower_iff ok.scope).mpr co.lower
  have hp : pendT H.n H.ds order [⟨0, [rs], [1]⟩] = ((ways (ordN order) base).countP p : Nat) := by
    simp only [pendT, chunkT, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_singleton, List.range_one,
      iget, lget, List.getD_cons_zero, Int.toNat_zero, Int.one_mul, Int.add_zero, RF.waysT_eq, waysN, List.drop_zero]
    rfl
  refine ⟨ok.scope, ok.so, hR, ?_, ?_, ?_⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, chunkOkB, atB]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      List.length_singleton, List.mem_singleton, forall_eq]
    refine ⟨⟨⟨by omega, by omega⟩, trivial⟩, fun a ha => ?_⟩
    simp only [atB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Bool.or_eq_true]
    refine ⟨⟨by have := hin a ha; omega, (hin a ha).2⟩, ?_⟩
    by_cases h2 : a < 2
    · exact .inl h2
    · right
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (hin a ha).1
      have hm : m < H.ds.length := by have := (hin _ ha).2; omega
      rw [Int.toNat_natCast, rget, getD_eq hm]
      obtain ⟨hb, -⟩ := RF.nodes m hm (by omega)
      obtain ⟨v0, v1⟩ := shapedB_var RF.shaped hm
      have := (RF.inv _ (by omega) hb).1
      omega
  · rw [hp]; simp only [Int.zero_add]; exact_mod_cast hu
  · rw [hp]; simp only [Int.zero_add]; exact_mod_cast hl

theorem sweepStart_keeps (hH : C[horn.Horn.invariant.pos]? = some horn.Horn.invariant.call) (hS : C[layers.Sweep.invariant.pos]? = some layers.Sweep.invariant.call) :
    Keeps C layers.sweepStart layers.sweepStart.call := by
  intro args v ha h
  refine (sweep_iff hS).mpr ?_
  obtain ⟨x, y, z, t, u, rfl, hx, hps, hvs, hord, hrk⟩ := promised5 ha
  obtain ⟨H, ok, rfl⟩ := (horn_iff hH).mp hx
  obtain ⟨pl, rfl⟩ := (ints_ok _).mp hps
  obtain ⟨vs, rfl⟩ := (ints_ok _).mp hvs
  obtain ⟨order, rfl⟩ := (ints_ok _).mp hord
  obtain ⟨rank, rfl⟩ := (ints_ok _).mp hrk
  have cSetOf : layers.sweepStart.calls[components.setOf.pos]? = some components.setOf.call := rfl
  have cRanked : layers.sweepStart.calls[layers.ranked.pos]? = some layers.ranked.call := rfl
  have cNodeList : layers.sweepStart.calls[horn.nodeList.pos]? = some horn.nodeList.call := rfl
  let E (a5 a6 a7 a8 a9 : Value) : Env := [hornV H, ints pl, ints vs, ints order, ints rank, a5, a6, a7, a8, a9, .int 0]
  obtain ⟨env, h, hr⟩ := call_some h
  have eE : [hornV H, ints pl, ints vs, ints order, ints rank] ++ List.replicate layers.sweepStart.locals (Value.int 0) =
      E (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) := by simp [E, layers.sweepStart, List.replicate]
  rw [eE] at h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  have hx' : components.setOf.call [.int H.n, ints vs] = some x := by
    ev_at hx [E, hornV, cnfValue, cSetOf, get0]; exact hx
  obtain ⟨hV, rfl⟩ := setOf_some hx'
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  obtain rfl : x = .int ((0 : Nat) : Int) := Option.some.inj (hx.symm.trans (by ev [E]))
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  obtain rfl : x = ints [(H.out : Int)] := Option.some.inj (hx.symm.trans (by ev [E, hornV, Horn.get9, op_push]; rfl))
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨X, B, rs, w8, w9, rfl, hout, hroot, hset⟩ := loop_inv (n := pl.length)
    (fun j e => ∃ (X B : Nat) (rs : List Int) (w8 w9 : Value), e = E (.int X) (.int B) (ints rs) w8 w9 ∧ (H.out : Int) ∈ rs ∧
      (∀ a ∈ rs, Root H a) ∧ ∀ r ∈ table H.n, (∀ a ∈ rs, ev (nds H.ds) (ofRow r) a.toNat = false) →
        settledB H.cs X B (H.gates.least (ofRow r)) = true) h1 (by ev [E])
    ⟨setN vs, 0, [(H.out : Int)], .int 0, .int 0, by simp [E], by simp, by simp [Root], fun r _ _ => (settledB_iff ok.scope).mpr fun i c _ hi => by simp at hi⟩ (by
      rintro j e e' hj ⟨X, B, rs, w8, w9, rfl, hout, hroot, hset⟩ h
      rw [show (E (.int X) (.int B) (ints rs) w8 w9).set 8 (.int j) = E (.int X) (.int B) (ints rs) (.int j) w9 by simp [E]] at h
      have gj := get_ints hj
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨x, hx, rfl⟩ := set_some h1
      have hP : 0 ≤ pl[j] ∧ pl[j] < H.ps.length := by
        apply Classical.byContradiction; intro hP
        ev_at hx [E, hornV, Horn.get15, gj, get_parts_none hP]
      obtain ⟨P, eP⟩ := Int.eq_ofNat_of_zero_le hP.1
      have hP' : P < H.ps.length := by omega
      obtain rfl : x = partV (pget H.ps P) := Option.some.inj (hx.symm.trans (by ev [E, hornV, Horn.get15, gj, eP, get_parts hP']))
      obtain ⟨hp0, hp1, hp2, hp3⟩ := ok.partB hP'
      obtain ⟨VP, eVP⟩ := Int.eq_ofNat_of_zero_le hp0
      obtain ⟨KP, eKP⟩ := Int.eq_ofNat_of_zero_le hp1
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨x, hx, rfl⟩ := set_some h1
      obtain rfl : x = .int (X ||| VP : Nat) := Option.some.inj (hx.symm.trans (by ev [E, partV, eVP, op_join]))
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨x, hx, rfl⟩ := set_some h1
      obtain rfl : x = .int (B ||| KP : Nat) := Option.some.inj (hx.symm.trans (by ev [E, partV, eKP, op_join]))
      obtain ⟨x, hx, rfl⟩ := set_some h
      obtain rfl : x = ints (rs ++ [(pget H.ps P).bad]) := Option.some.inj (hx.symm.trans (by ev [E, partV, push_ints]))
      refine ⟨X ||| VP, B ||| KP, rs ++ [(pget H.ps P).bad], .int j, partV (pget H.ps P), by simp [E],
        List.mem_append_left _ hout, fun a ha => ?_, fun r hr ha => ?_⟩
      · rcases List.mem_append.mp ha with ha | ha
        · exact hroot a ha
        · obtain rfl := List.mem_singleton.mp ha
          exact .inr ⟨P, hP', rfl⟩
      · have row := hornedB_iff.mp ok.horned r hr
        have h1 := hset r hr fun a h => ha a (List.mem_append_left _ h)
        have h2 := row.settled P hP' (ha _ (List.mem_append_right _ (List.mem_singleton_self _))) (by
          have := ha _ (List.mem_append_left _ hout); simpa using this)
        rw [eVP, eKP, Int.toNat_natCast, Int.toNat_natCast] at h2
        exact settledB_or ok.scope h1 h2)
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  have hG : H.G &&& (X &&& H.S) = 0 := by
    ev_at hq [E, hornV, get4, get1, op_meet]
    exact_mod_cast hq
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  obtain rfl : x = nodesV H.ds := Option.some.inj (hx.symm.trans (by ev [E, hornV, Horn.get13, cNodeList, nodeList_run, ok.nall]))
  obtain ⟨hq, rfl⟩ := require_some h
  have hR : layers.ranked.call [.int H.n, .int (X &&& H.S : Nat), nodesV H.ds, ints order, ints rank] = some (.bool true) := by
    ev_at hq [E, hornV, cnfValue, cRanked, op_meet, get0, get1]
    exact hq
  obtain rfl : v = sweepV ⟨H.n, H.cs, H.S, H.O, X, B, H.ds, order, rank, [⟨0, [rs], [1]⟩], 0⟩ :=
    Option.some.inj (hr.symm.trans (by
      ev [E, layers.sweepStart, hornV, sweepV, cnfValue, chunksV, chunkV, get0, get1, get2]
      exact ⟨rfl, rfl⟩))
  exact ⟨_, sweepStart_ok ok hroot hset hG hR, rfl⟩

/-- info: 'Cert.Layers.sweepStart_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sweepStart_keeps

/-- info: 'Cert.Layers.sweepCount_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sweepCount_keeps

end Cert.Layers
