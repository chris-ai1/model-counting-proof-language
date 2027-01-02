import Horn.Proof.Keeps
/-
A clause joins a part: `hornForcing`, `hornCovered`, `hornTrue`.
-/
namespace Cert.Horn
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Diagrams

set_option linter.unusedSimpArgs false

/-! `varsOf` -/

theorem setN_take_succ {c : List Int} {k : Nat} (h : k < c.length) : setN (c.take (k + 1)) = setN (c.take k) ||| 2 ^ c[k].natAbs := by
  unfold setN
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, List.foldl_append]
  rfl

theorem varsOf_run (c : List Int) : horn.varsOf.call [ints c] = some (.int (setN c)) := by
  obtain ⟨env, h1, w, rfl⟩ := loop_total (C := horn.varsOf.calls) (n := c.length) (s := 2) (bound := .op1 .len (.var 0))
    (body := (horn.varsOf.body.nth 1).round)
    (env := [ints c, .int 0, .int 0])
    (fun k e => ∃ w, e = [ints c, .int (setN (c.take k) : Nat), w]) (by ev []) ⟨.int 0, by simp [setN]⟩ (by
      rintro k e hk ⟨w, rfl⟩
      refine ⟨_, ?_, .int k, rfl⟩
      rw [setN_take_succ hk]
      have g := get_ints hk
      generalize c[k] = x at g ⊢
      by_cases h0 : x < 0
      · have e : -x = ((x.natAbs : Nat) : Int) := by omega
        ev [horn.varsOf, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, noPath, update, Value.put, g, h0, e, join_pow]
      · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x by omega)
        ev [horn.varsOf, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, noPath, update, Value.put, g, nn, join_pow])
  refine call_run (seq_run rfl h1) ?_
  ev [horn.varsOf]

/-! A clause that is true joins a part -/

theorem settledB_add {n : Nat} {cs : List (List Int)} (hc : InScope n cs) {V K i : Nat} {c : List Int} {τ : Assignment}
    (hi : cs[i]? = some c) (h : settledB cs V K τ = true) (ht : clause τ c = true) :
    settledB cs (V ||| setN c) (K ||| 2 ^ i) τ = true := by
  rw [settledB_iff hc] at h ⊢
  refine (h.keep fun v hv => ⟨in_or.mpr (.inl hv), rfl⟩).or fun j d hd hj => ?_
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hj
  subst hj
  cases hi.symm.trans hd
  obtain ⟨l, hl, e⟩ := List.any_eq_true.mp ht
  have hs := hc c (List.mem_of_getElem? hi) l hl
  refine ⟨l, hl, in_or.mpr (.inr ⟨by omega, hs.2, setN_bit.mpr ⟨l, hl, rfl⟩⟩), e⟩

theorem lget_get {xs : List (List Int)} {i : Nat} (h : i < xs.length) : xs[i]? = some (lget xs i) := by
  rw [lget_eq h]; simp [h]

/-- A clause that is true in the least assignment where the part is not bad joins the part. -/
theorem HornD.Ok.add {H : HornD} (ok : H.Ok) {P I : Nat} (hP : P < H.ps.length) (hI : I < H.cs.length) {bad : Int}
    (hb0 : 0 ≤ bad) (hb1 : bad < H.ds.length)
    (hm : ∀ r ∈ table H.n, cnf (ofRow r) H.cs = true → ev (nds H.ds) (ofRow r) bad.toNat = false)
    (ht : ∀ r ∈ table H.n, ev (nds H.ds) (ofRow r) bad.toNat = false → ev (nds H.ds) (ofRow r) H.out = false →
      ev (nds H.ds) (ofRow r) (pget H.ps P).bad.toNat = false ∧
      clause ((toGates H.cs H.lit H.forcing H.order H.place).least (ofRow r)) (lget H.cs I) = true) :
    ∃ VP KP : Nat, (pget H.ps P).vars = VP ∧ (pget H.ps P).clauseSet = KP ∧
      ({ H with ps := H.ps.set P ⟨(VP ||| setN (lget H.cs I) : Nat), (KP ||| 2 ^ I : Nat), bad⟩ } : HornD).Ok := by
  obtain ⟨hp0, hp1, -, -⟩ := ok.partB hP
  obtain ⟨VP, eVP⟩ := Int.eq_ofNat_of_zero_le hp0
  obtain ⟨KP, eKP⟩ := Int.eq_ofNat_of_zero_le hp1
  refine ⟨VP, KP, eVP, eKP, ok.scope, ok.so, ok.gates, ok.forcing, ok.nodes, ok.facts, ?_, ?_⟩
  · refine gateShapedB_parts ok.shape fun j hj => ?_
    rw [pget_set hP]
    split
    · simp only [Horn.partB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]; omega
    · exact gateShapedB_part ok.shape (by simpa using hj)
  · refine hornedB_iff.mpr fun r hr => ?_
    have row := hornedB_iff.mp ok.horned r hr
    refine row.parts fun j hj => ?_
    rw [pget_set hP]
    split
    · refine ⟨hm r hr, fun hb ho => ?_⟩
      obtain ⟨hb', hcl⟩ := ht r hr hb ho
      have s := (row.part hP).settled hb' ho
      rw [eVP, eKP, Int.toNat_natCast, Int.toNat_natCast] at s
      simp only [Int.toNat_natCast]
      exact settledB_add ok.scope (lget_get hI) s hcl
    · exact row.part (by simpa using hj)

theorem iget_mem {xs : List Int} {i : Nat} (h : i < xs.length) : iget xs i ∈ xs := by
  rw [iget_eq h]; exact List.getElem_mem h

theorem get_ints_none {xs : List Int} {i : Int} (h : ¬ (0 ≤ i ∧ i < xs.length)) : Op2.eval .get (ints xs) (.int i) = none := by
  by_cases h0 : i < 0
  · simp [op_get, ints, Value.get, h0]
  · have : ¬ i.toNat < xs.length := by omega
    simp [op_get, ints, Value.get, h0, this]

theorem get_cls_none {xs : List (List Int)} {i : Int} (h : ¬ (0 ≤ i ∧ i < xs.length)) : Op2.eval .get (cls xs) (.int i) = none := by
  by_cases h0 : i < 0
  · simp [op_get, cls, Value.get, h0]
  · have : ¬ i.toNat < xs.length := by omega
    simp [op_get, cls, Value.get, h0, this]

theorem get_parts_none {xs : List RPart} {i : Int} (h : ¬ (0 ≤ i ∧ i < xs.length)) : Op2.eval .get (partsV xs) (.int i) = none := by
  by_cases h0 : i < 0
  · simp [op_get, partsV, Value.get, h0]
  · have : ¬ i.toNat < xs.length := by omega
    simp [op_get, partsV, Value.get, h0, this]

theorem get_nodes_none {xs : List Raw} {i : Int} (h : ¬ (0 ≤ i ∧ i < xs.length)) : Op2.eval .get (nodesV xs) (.int i) = none := by
  by_cases h0 : i < 0
  · simp [op_get, nodesV, Value.get, h0]
  · have : ¬ i.toNat < xs.length := by omega
    simp [op_get, nodesV, Value.get, h0, this]

theorem get_int_parts {ps : List RPart} {j : Int} (h0 : 0 ≤ j) (h : j < ps.length) :
    Op2.eval .get (partsV ps) (.int j) = some (partV (pget ps j.toNat)) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  exact get_parts (by omega)

theorem get_int_nodes {ds : List Raw} {j : Int} (h0 : 0 ≤ j) (h : j < ds.length) :
    Op2.eval .get (nodesV ds) (.int j) = some (nodeV (rget ds j.toNat)) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  exact get_nodes' (by omega)

/-- `v := l; if l < 0: v := 0 - l` -/
theorem abs_at {C : Calls} {env env' : Env} {src dst : Nat} {l : Int} (hsd : src ≠ dst) (h0 : env[src]? = some (.int l))
    (hd : dst < env.length)
    (h : (Stmt.ite (.op2 .lt (.var src) (.const (.int 0)))
      (.set dst noPath (.op2 .add (.const (.int 0)) (.op2 .mul (.const (.int (-1))) (.var src)))) .skip).exec C
        (env.set dst (.int l)) = some env') : env' = env.set dst (.int l.natAbs) := by
  have hne : dst ≠ src := fun e => hsd e.symm
  rcases ite_some h with ⟨hc, h⟩ | ⟨hc, h⟩
  · obtain ⟨y, hy, rfl⟩ := set_some h
    have : l < 0 := by
      simp [Expr.eval, List.getElem?_set, h0, hsd, hne, op_lt] at hc; exact hc
    simp [Expr.eval, List.getElem?_set, h0, hsd, hne, op_add, op_mul] at hy
    rw [← hy]
    simp only [List.set_set]
    congr 2; omega
  · simp only [Stmt.exec, Option.some.injEq] at h
    have : ¬ l < 0 := by
      simp [Expr.eval, List.getElem?_set, h0, hsd, hne, op_lt] at hc; omega
    rw [← h]
    congr 2; omega

variable {C : Calls} (hH : C[79]? = some horn.Horn.invariant.call)

theorem HornD.cl_eq (H : HornD) (I : Nat) : (toGates H.cs H.lit H.forcing H.order H.place).cl I = lget H.cs I := rfl

include hH in
theorem hornForcing_keeps : Keeps C horn.hornForcing horn.hornForcing.call := by
  intro args v ha h
  obtain ⟨x, y, z, u, rfl, hx, ⟨y, rfl⟩, ⟨j, rfl⟩, ⟨p, rfl⟩⟩ := promised4 ha
  obtain ⟨H, ok, rfl⟩ := (horn_iff hH).mp hx
  have c87 : horn.hornForcing.calls[87]? = some horn.varsOf.call := rfl
  obtain ⟨hfl, -, -, hcl⟩ := forcingOkB_facts ok.forcing
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  have hy : 0 ≤ y ∧ y < H.forcing.length := by
    apply Classical.byContradiction; intro hy
    by_cases h0 : y < 0
    · ev_at hx [horn.hornForcing, hornV, Value.get, h0, cls, List.replicate]
    · have : ¬ y.toNat < H.forcing.length := by omega
      ev_at hx [horn.hornForcing, hornV, Value.get, h0, cls, this, List.replicate]
  obtain ⟨Y, rfl⟩ := Int.eq_ofNat_of_zero_le hy.1
  have hY : Y < H.forcing.length := by omega
  have hj : 0 ≤ j ∧ j < (lget H.forcing Y).length := by
    apply Classical.byContradiction; intro hj
    by_cases h0 : j < 0
    · ev_at hx [horn.hornForcing, hornV, get5, get_cls' hY, Value.get, h0, ints, List.replicate]
    · have : ¬ j.toNat < (lget H.forcing Y).length := by omega
      ev_at hx [horn.hornForcing, hornV, get5, get_cls' hY, Value.get, h0, ints, this, List.replicate]
  obtain ⟨J, rfl⟩ := Int.eq_ofNat_of_zero_le hj.1
  have hJ : J < (lget H.forcing Y).length := by omega
  obtain rfl : x = .int (iget (lget H.forcing Y) J) := Option.some.inj (hx.symm.trans (by
    ev [horn.hornForcing, hornV, get5, get_cls' hY, get_ints' hJ, List.replicate]))
  have hmem : iget (lget H.forcing Y) J ∈ lget H.forcing Y := by rw [iget_eq hJ]; exact List.getElem_mem hJ
  obtain ⟨hi0, hi1⟩ := hcl Y (by omega) _ hmem
  obtain ⟨I, eI⟩ := Int.eq_ofNat_of_zero_le hi0
  have hI : I < H.cs.length := by omega
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  obtain rfl : x = partsV H.ps := Option.some.inj (hx.symm.trans (by ev [horn.hornForcing, hornV, get15, List.replicate]))
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  have hp : 0 ≤ p ∧ p < H.ps.length := by
    apply Classical.byContradiction; intro hp
    by_cases h0 : p < 0
    · ev_at hx [horn.hornForcing, Value.get, h0, partsV, List.replicate]
    · have : ¬ p.toNat < H.ps.length := by omega
      ev_at hx [horn.hornForcing, Value.get, h0, partsV, this, List.replicate]
  obtain ⟨P, rfl⟩ := Int.eq_ofNat_of_zero_le hp.1
  have hP : P < H.ps.length := by omega
  obtain rfl : x = partV (pget H.ps P) := Option.some.inj (hx.symm.trans (by
    ev [horn.hornForcing, get_parts hP, List.replicate]))
  obtain ⟨-, -, hb0, hb1⟩ := ok.partB hP
  obtain ⟨VP, KP, eVP, eKP, ok'⟩ := ok.add hP hI hb0 hb1 (fun r hr hm => (hornedB_iff.mp ok.horned r hr |>.part hP).model hm)
    (fun r hr hb _ => ⟨hb, by
      rw [← HornD.cl_eq]
      exact forcing_true (ok := toGates_ok ok.gates ok.forcing) (σ := ofRow r) (y := Y) (List.mem_map.mpr ⟨_, hmem, by rw [eI]; simp⟩)⟩)
  have := put_step h (old := partsV H.ps) (i := P) (x := partV ⟨(VP ||| setN (lget H.cs I) : Nat), (KP ||| 2 ^ I : Nat), (pget H.ps P).bad⟩)
    (by simp [horn.hornForcing, List.replicate]) (by ev [horn.hornForcing, List.replicate])
    (by ev [horn.hornForcing, List.replicate, partV, eVP, eKP, eI, hornV, cnfValue, get_cls' hI, c87, varsOf_run, op_join, join_pow])
    (parts_put hP _)
  subst this
  refine (horn_iff hH).mpr ⟨_, ok', ?_⟩
  refine Option.some.inj (hr.symm.trans ?_)
  ev [horn.hornForcing, List.replicate, hornV, get5, get6, get7, get8, get9, get10, get11, get12, get13, get14, get15]

include hH in
theorem hornCovered_keeps : Keeps C horn.hornCovered horn.hornCovered.call := by
  intro args v ha h
  obtain ⟨x, y, z, u, w, rfl, hx, ⟨i, rfl⟩, ⟨t, rfl⟩, hhits, ⟨p, rfl⟩⟩ := promised5 ha
  obtain ⟨H, ok, rfl⟩ := (horn_iff hH).mp hx
  obtain ⟨hits, rfl⟩ := (ints_ok _).mp hhits
  have c87 : horn.hornCovered.calls[87]? = some horn.varsOf.call := rfl
  obtain ⟨hl, -, hlv⟩ := gatesOkB_facts ok.gates
  obtain ⟨hfl, -, -, hcl⟩ := forcingOkB_facts ok.forcing
  obtain ⟨env, h, hr⟩ := call_some h
  -- c := F.clauses[i]
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  have hi : 0 ≤ i ∧ i < H.cs.length := by
    apply Classical.byContradiction; intro hi
    ev_at hx [horn.hornCovered, hornV, cnfValue, get_cls_none hi, List.replicate]
  obtain ⟨I, rfl⟩ := Int.eq_ofNat_of_zero_le hi.1
  have hI : I < H.cs.length := by omega
  obtain rfl : x = ints (lget H.cs I) := Option.some.inj (hx.symm.trans (by
    ev [horn.hornCovered, hornV, cnfValue, get_cls' hI, List.replicate]))
  have hsc := ok.scope _ (List.mem_of_getElem? (lget_get hI))
  -- l := c[t]
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  have ht : 0 ≤ t ∧ t < (lget H.cs I).length := by
    apply Classical.byContradiction; intro ht
    ev_at hx [horn.hornCovered, get_ints_none ht, List.replicate]
  obtain ⟨T, rfl⟩ := Int.eq_ofNat_of_zero_le ht.1
  have hT : T < (lget H.cs I).length := by omega
  obtain rfl : x = .int (iget (lget H.cs I) T) := Option.some.inj (hx.symm.trans (by
    ev [horn.hornCovered, get_ints' hT, List.replicate]))
  generalize hl0 : iget (lget H.cs I) T = l at *
  have hlc : l ∈ lget H.cs I := by rw [← hl0, iget_eq hT]; exact List.getElem_mem hT
  obtain ⟨hl0', hln⟩ := hsc l hlc
  -- y := |l|
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  obtain rfl : x = .int l := Option.some.inj (hx.symm.trans (by ev [horn.hornCovered, List.replicate]))
  obtain ⟨e1, h1, h⟩ := seq_some h
  have := abs_at (src := 6) (dst := 7) (l := l) (by omega) (by simp [horn.hornCovered, List.replicate])
    (by simp [horn.hornCovered, List.replicate]) h1
  subst this
  let E (a b c d e f : Value) : Env := [hornV H, .int I, .int T, ints hits, .int p, ints (lget H.cs I), .int l, .int l.natAbs, a, b, c,
    d, e, f]
  have eE : ((([hornV H, .int I, .int T, ints hits, .int p] ++ List.replicate horn.hornCovered.locals (Value.int 0)).set 5
      (ints (lget H.cs I))).set 6 (.int l)).set 7 (.int l.natAbs) = E (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) := by
    simp [E, horn.hornCovered, List.replicate]
  rw [eE] at h
  have hY : l.natAbs < H.lit.length := by omega
  -- require l ≠ 0 and lit[y] == -l
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  have hly : iget H.lit l.natAbs = -l := by
    ev_at hq [E, hornV, get_ints' hY]; omega
  -- cls := forcing[y]
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  have hYf : l.natAbs < H.forcing.length := by omega
  obtain rfl : x = ints (lget H.forcing l.natAbs) := Option.some.inj (hx.symm.trans (by ev [E, hornV, get5, get_cls' hYf]))
  generalize hcls : lget H.forcing l.natAbs = cl at *
  have hJ : ∀ k < cl.length, 0 ≤ iget cl k ∧ iget cl k < H.cs.length := fun k hk =>
    hcl _ (by omega) _ (by rw [hcls, iget_eq hk]; exact List.getElem_mem hk)
  -- the loop
  obtain ⟨e1, h1, h⟩ := seq_some h
  let P (k : Nat) : Prop := ∃ m ∈ lget H.cs (iget cl k).toNat, m ≠ iget H.lit l.natAbs ∧ -m ∈ lget H.cs I
  obtain ⟨⟨a9, a10, a11, rfl⟩, hall⟩ := loop_inv (n := cl.length)
    (fun k e => (∃ a b c, e = E (ints cl) a b c (.int 0) (.int 0)) ∧ ∀ j < k, P j)
    h1 (by ev [E]) ⟨⟨_, _, _, rfl⟩, fun j h => absurd h (Nat.not_lt_zero j)⟩ (by
      rintro k e e' hk ⟨⟨a, b, c, rfl⟩, ih⟩ h
      suffices hgoal : (∃ a b c, e' = E (ints cl) a b c (.int 0) (.int 0)) ∧ P k by
        refine ⟨hgoal.1, fun j hj => ?_⟩
        by_cases e : j = k
        · subst e; exact hgoal.2
        · exact ih j (by omega)
      obtain ⟨j0, j1⟩ := hJ k hk
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨x, hx, rfl⟩ := set_some h1
      obtain rfl : x = ints (lget H.cs (iget cl k).toNat) := Option.some.inj (hx.symm.trans (by
        ev [E, hornV, cnfValue, get_ints' hk, get_int_cls j0 j1]))
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨x, hx, rfl⟩ := set_some h1
      have h2k : 0 ≤ 2 * (k : Int) ∧ 2 * (k : Int) < hits.length := by
        apply Classical.byContradiction; intro h2k
        ev_at hx [E, get_ints_none h2k]
      have hm : 0 ≤ iget hits (2 * (k : Int)).toNat ∧ iget hits (2 * (k : Int)).toNat < (lget H.cs (iget cl k).toNat).length := by
        apply Classical.byContradiction; intro hm
        ev_at hx [E, get_int_ints h2k.1 h2k.2, get_ints_none hm]
      obtain rfl : x = .int (iget (lget H.cs (iget cl k).toNat) (iget hits (2 * (k : Int)).toNat).toNat) := Option.some.inj (hx.symm.trans (by
        ev [E, get_int_ints h2k.1 h2k.2, get_int_ints hm.1 hm.2]))
      obtain ⟨hq, rfl⟩ := require_some h
      have h2k1 : 0 ≤ 2 * (k : Int) + 1 ∧ 2 * (k : Int) + 1 < hits.length := by
        apply Classical.byContradiction; intro h2k1
        ev_at hq [E, get_ints_none h2k1]
      have hc1 : 0 ≤ iget hits (2 * (k : Int) + 1).toNat ∧ iget hits (2 * (k : Int) + 1).toNat < (lget H.cs I).length := by
        apply Classical.byContradiction; intro hc1
        ev_at hq [E, get_int_ints h2k1.1 h2k1.2, get_ints_none hc1]
      ev_at hq [E, hornV, get_int_ints h2k1.1 h2k1.2, get_int_ints hc1.1 hc1.2, get_ints' hY]
      refine ⟨⟨_, _, _, rfl⟩, _, ?_, hq.2, ?_⟩
      · exact iget_mem (by omega)
      · rw [hq.1, Int.neg_neg]; exact iget_mem (by omega))
  -- parts
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  obtain rfl : x = partsV H.ps := Option.some.inj (hx.symm.trans (by ev [E, hornV, get15]))
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  have hp : 0 ≤ p ∧ p < H.ps.length := by
    apply Classical.byContradiction; intro hp
    ev_at hx [E, get_parts_none hp]
  obtain ⟨P', rfl⟩ := Int.eq_ofNat_of_zero_le hp.1
  have hP : P' < H.ps.length := by omega
  obtain rfl : x = partV (pget H.ps P') := Option.some.inj (hx.symm.trans (by ev [E, get_parts hP]))
  obtain ⟨-, -, hb0, hb1⟩ := ok.partB hP
  have Gok := toGates_ok ok.gates ok.forcing
  obtain ⟨VP, KP, eVP, eKP, ok'⟩ := ok.add hP hI hb0 hb1 (fun r hr hm => (hornedB_iff.mp ok.horned r hr |>.part hP).model hm)
    (fun r hr hb _ => ⟨hb, by
      refine covered_true (ok := Gok) (σ := ofRow r) (y := l.natAbs) (by show iget H.lit l.natAbs ≠ 0; omega)
        (by show -iget H.lit l.natAbs ∈ _; rw [hly, Int.neg_neg]; exact hlc) fun j hj => ?_
      simp only [toGates, hcls, List.mem_map] at hj
      obtain ⟨j0, hj0, rfl⟩ := hj
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj0
      obtain ⟨m, hm, hne, hneg⟩ := hall k hk
      rw [iget_eq hk] at hm
      have hsd := ok.scope _ (List.mem_of_getElem? (lget_get (show cl[k].toNat < H.cs.length by
        have := hJ k hk; rw [iget_eq hk] at this; omega)))
      exact ⟨m, hm, hne, (hsd m hm).1, hneg⟩⟩)
  have := put_step h (old := partsV H.ps) (i := P') (x := partV ⟨(VP ||| setN (lget H.cs I) : Nat), (KP ||| 2 ^ I : Nat), (pget H.ps P').bad⟩)
    (by simp [E]) (by ev [E]) (by ev [E, partV, eVP, eKP, c87, varsOf_run, op_join, join_pow]) (parts_put hP _)
  subst this
  refine (horn_iff hH).mpr ⟨_, ok', ?_⟩
  refine Option.some.inj (hr.symm.trans ?_)
  ev [E, horn.hornCovered, hornV, get5, get6, get7, get8, get9, get10, get11, get12, get13, get14, get15]

/-! `hornTrue` -/

theorem HornD.Ok.free {H : HornD} (ok : H.Ok) (σ : Assignment) {l : Int} (h : iget H.lit l.natAbs = 0) :
    Cnf.lit ((toGates H.cs H.lit H.forcing H.order H.place).least σ) l = Cnf.lit σ l :=
  lit_agree (least_free (ok := toGates_ok ok.gates ok.forcing) (σ := σ) (v := l.natAbs) h)

theorem clause_of {τ : Assignment} {c : List Int} {l : Int} (hl : l ∈ c) (h : lit τ l = true) : clause τ c = true :=
  List.any_eq_true.mpr ⟨l, hl, h⟩

include hH in
theorem hornTrue_keeps : Keeps C horn.hornTrue horn.hornTrue.call := by
  intro args v ha h
  obtain ⟨x, y, z, u, a, b, rfl, hx, ⟨i, rfl⟩, ⟨t, rfl⟩, ⟨p, rfl⟩, ⟨X, rfl⟩, ⟨w, rfl⟩⟩ := promised6 ha
  obtain ⟨H, ok, rfl⟩ := (horn_iff hH).mp hx
  have c9 : horn.hornTrue.calls[9]? = some components.has.call := rfl
  have c84 : horn.hornTrue.calls[84]? = some horn.look.call := rfl
  have c87 : horn.hornTrue.calls[87]? = some horn.varsOf.call := rfl
  obtain ⟨hl, -, hlv⟩ := gatesOkB_facts ok.gates
  obtain ⟨-, hfx, hfn, hup, h2, hout, hv, -⟩ := gateShapedB_facts ok.shape
  obtain ⟨env, h, hr⟩ := call_some h
  -- c := F.clauses[i]
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  have hi : 0 ≤ i ∧ i < H.cs.length := by
    apply Classical.byContradiction; intro hi
    ev_at hx [horn.hornTrue, hornV, cnfValue, get_cls_none hi, List.replicate]
  obtain ⟨I, rfl⟩ := Int.eq_ofNat_of_zero_le hi.1
  have hI : I < H.cs.length := by omega
  obtain rfl : x = ints (lget H.cs I) := Option.some.inj (hx.symm.trans (by
    ev [horn.hornTrue, hornV, cnfValue, get_cls' hI, List.replicate]))
  have hsc := ok.scope _ (List.mem_of_getElem? (lget_get hI))
  -- l := c[t]
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  have ht : 0 ≤ t ∧ t < (lget H.cs I).length := by
    apply Classical.byContradiction; intro ht
    ev_at hx [horn.hornTrue, get_ints_none ht, List.replicate]
  obtain ⟨T, rfl⟩ := Int.eq_ofNat_of_zero_le ht.1
  have hT : T < (lget H.cs I).length := by omega
  obtain rfl : x = .int (iget (lget H.cs I) T) := Option.some.inj (hx.symm.trans (by
    ev [horn.hornTrue, get_ints' hT, List.replicate]))
  generalize hl0 : iget (lget H.cs I) T = l at *
  have hlc : l ∈ lget H.cs I := by rw [← hl0]; exact iget_mem hT
  obtain ⟨hl0', hln⟩ := hsc l hlc
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  obtain rfl : x = .int l := Option.some.inj (hx.symm.trans (by ev [horn.hornTrue, List.replicate]))
  obtain ⟨e1, h1, h⟩ := seq_some h
  have := abs_at (src := 7) (dst := 8) (l := l) (by omega) (by simp [horn.hornTrue, List.replicate])
    (by simp [horn.hornTrue, List.replicate]) h1
  subst this
  let E (a b c : Value) : Env := [hornV H, .int I, .int T, .int p, .int X, .int w, ints (lget H.cs I), .int l, .int l.natAbs, a, b, c]
  have eE : ((([hornV H, .int I, .int T, .int p, .int X, .int w] ++ List.replicate horn.hornTrue.locals (Value.int 0)).set 6
      (ints (lget H.cs I))).set 7 (.int l)).set 8 (.int l.natAbs) = E (.int 0) (.int 0) (.int 0) := by
    simp [E, horn.hornTrue, List.replicate]
  rw [eE] at h
  have hY : l.natAbs < H.lit.length := by omega
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨-, rfl⟩ := require_some h1
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  obtain rfl : x = partsV H.ps := Option.some.inj (hx.symm.trans (by ev [E, hornV, get15]))
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  have hp : 0 ≤ p ∧ p < H.ps.length := by
    apply Classical.byContradiction; intro hp
    ev_at hx [E, get_parts_none hp]
  obtain ⟨P', rfl⟩ := Int.eq_ofNat_of_zero_le hp.1
  have hP : P' < H.ps.length := by omega
  obtain rfl : x = partV (pget H.ps P') := Option.some.inj (hx.symm.trans (by ev [E, get_parts hP]))
  obtain ⟨-, -, hb0, hb1⟩ := ok.partB hP
  obtain ⟨e1, h1, h⟩ := seq_some h
  let G := toGates H.cs H.lit H.forcing H.order H.place
  have key : (∃ a, e1 = E (partsV H.ps) (partV (pget H.ps P')) a) ∧ ∀ r ∈ table H.n,
      ev (nds H.ds) (ofRow r) (pget H.ps P').bad.toNat = false → ev (nds H.ds) (ofRow r) H.out = false →
      lit (G.least (ofRow r)) l = true := by
    have hvl := hv l.natAbs (by omega)
    rcases ite_some h1 with ⟨hc, h1⟩ | ⟨hc, h1⟩
    · have hz : iget H.lit l.natAbs = 0 := by ev_at hc [E, hornV, get_ints' hY]; exact hc
      rcases ite_some h1 with ⟨hc2, h1⟩ | ⟨hc2, h1⟩
      · have hf : iget H.fix l.natAbs ≠ l := by ev_at hc2 [E, hornV, get8, get_ints' (show l.natAbs < H.fix.length by omega)]; exact hc2
        obtain ⟨e2, h3, h1⟩ := seq_some h1
        obtain ⟨x, hx, rfl⟩ := set_some h3
        have hX : 0 ≤ X ∧ X < H.ds.length := by
          apply Classical.byContradiction; intro hX
          ev_at hx [E, hornV, get13, get_nodes_none hX]
        obtain ⟨X, rfl⟩ := Int.eq_ofNat_of_zero_le hX.1
        have hX' : X < H.ds.length := by omega
        obtain rfl : x = nodeV (rget H.ds X) := Option.some.inj (hx.symm.trans (by ev [E, hornV, get13, get_nodes' hX']))
        obtain ⟨e2, h3, h1⟩ := seq_some h1
        obtain ⟨hq, rfl⟩ := require_some h3
        have hnode : (rget H.ds X).1 = (l.natAbs : Int) ∧ ((l < 0 ∧ (rget H.ds X).2.1 = 0 ∧ (rget H.ds X).2.2 = 1) ∨
            (0 < l ∧ (rget H.ds X).2.1 = 1 ∧ (rget H.ds X).2.2 = 0)) := by
          ev_at hq [E, nodeV]; simpa only [and_assoc] using hq
        obtain ⟨hq, rfl⟩ := require_some h1
        obtain ⟨z, hz1, hz2⟩ := eq_true hq
        obtain rfl : z = .int X := Option.some.inj (hz2.symm.trans (by ev [E]))
        obtain ⟨r', er, -, -, -, -, -, -, he⟩ := look_eval c84 ok.good (w := w) (both := true) (a := X) (b := (pget H.ps P').bad) hz1
          (by ev [E, hornV, get14, partV])
        cases er
        refine ⟨⟨_, rfl⟩, fun r hr hb ho => ?_⟩
        have e := he (ofRow r)
        simp only [Int.toNat_natCast, op, ite_true, hb, Bool.and_false] at e
        rw [ev_litnode ok.shaped hX' hnode.1 (by omega) hnode.2] at e
        rw [ok.free _ hz]
        cases hlσ : lit (ofRow r) l
        · rw [hlσ] at e; cases e
        · rfl
      · have hf : iget H.fix l.natAbs = l := by ev_at hc2 [E, hornV, get8, get_ints' (show l.natAbs < H.fix.length by omega)]; exact hc2
        simp only [Stmt.exec, Option.some.injEq] at h1
        subst h1
        refine ⟨⟨_, rfl⟩, fun r hr hb ho => ?_⟩
        have row := hornedB_iff.mp ok.horned r hr
        have := row.fixed ho l.natAbs (by omega) (by rw [hf]; exact hl0')
        rw [hf] at this
        rw [ok.free _ hz]; exact this
    · have hz : iget H.lit l.natAbs ≠ 0 := by ev_at hc [E, hornV, get_ints' hY]; exact hc
      obtain ⟨e2, h3, h1⟩ := seq_some h1
      obtain ⟨hq, rfl⟩ := require_some h3
      rw [eval_call c9 (vs := [.int H.K, .int l.natAbs]) (by ev [E, hornV, get10]), has_run] at hq
      have hk : H.K.testBit l.natAbs = true := Value.bool.inj (Option.some.inj hq)
      have hF := hv l.natAbs (by omega)
      have hfunc : ∀ r ∈ table H.n, ev (nds H.ds) (ofRow r) H.out = false →
          ev (nds H.ds) (ofRow r) (iget H.func l.natAbs).toNat = lit (G.least (ofRow r)) (iget H.lit l.natAbs) := by
        intro r hr ho
        have := (hornedB_iff.mp ok.horned r hr).defined ho l.natAbs hY
        rw [hk] at this; exact this
      have hfY : l.natAbs < H.func.length := by omega
      rcases ite_some h1 with ⟨hc2, h1⟩ | ⟨hc2, h1⟩
      · have he' : iget H.lit l.natAbs = l := by ev_at hc2 [E, hornV, get_ints' hY]; exact hc2
        obtain ⟨hq, rfl⟩ := require_some h1
        obtain ⟨z, hz1, hz2⟩ := eq_true hq
        obtain rfl : z = .int 1 := Option.some.inj (hz2.symm.trans (by ev [E]))
        obtain ⟨r', er, -, -, -, -, -, -, he⟩ := look_eval c84 ok.good (w := w) (both := false) (a := iget H.func l.natAbs)
          (b := (pget H.ps P').bad) hz1 (by ev [E, hornV, get11, get14, partV, get_ints' hfY])
        cases er
        refine ⟨⟨_, rfl⟩, fun r hr hb ho => ?_⟩
        have e := he (ofRow r)
        simp only [op, Bool.false_eq_true, ite_false, hb, Bool.or_false, Int.toNat_one, ok.ev_one] at e
        rw [← he', ← hfunc r hr ho, ← e]
      · have he' : iget H.lit l.natAbs ≠ l := by ev_at hc2 [E, hornV, get_ints' hY]; exact hc2
        have hneg : iget H.lit l.natAbs = -l := by
          rcases (hlv l.natAbs (by omega)).1 with e | e | e <;> omega
        obtain ⟨hq, rfl⟩ := require_some h1
        obtain ⟨z, hz1, hz2⟩ := eq_true hq
        obtain rfl : z = .int (iget H.func l.natAbs) := Option.some.inj (hz2.symm.trans (by ev [E, hornV, get11, get_ints' hfY]))
        obtain ⟨r', er, -, -, -, -, -, -, he⟩ := look_eval c84 ok.good (w := w) (both := true) (a := iget H.func l.natAbs)
          (b := (pget H.ps P').bad) hz1 (by ev [E, hornV, get11, get14, partV, get_ints' hfY])
        cases er
        refine ⟨⟨_, rfl⟩, fun r hr hb ho => ?_⟩
        have e := he (ofRow r)
        simp only [op, ite_true, hb, Bool.and_false] at e
        have f := hfunc r hr ho
        rw [e, hneg, lit_neg hl0'] at f
        cases hlσ : lit (G.least (ofRow r)) l
        · rw [hlσ] at f; cases f
        · rfl
  obtain ⟨⟨a11, rfl⟩, hkey⟩ := key
  obtain ⟨VP, KP, eVP, eKP, ok'⟩ := ok.add hP hI hb0 hb1 (fun r hr hm => (hornedB_iff.mp ok.horned r hr |>.part hP).model hm)
    (fun r hr hb ho => ⟨hb, clause_of hlc (hkey r hr hb ho)⟩)
  have := put_step h (old := partsV H.ps) (i := P') (x := partV ⟨(VP ||| setN (lget H.cs I) : Nat), (KP ||| 2 ^ I : Nat), (pget H.ps P').bad⟩)
    (by simp [E]) (by ev [E]) (by ev [E, partV, eVP, eKP, c87, varsOf_run, op_join, join_pow]) (parts_put hP _)
  subst this
  refine (horn_iff hH).mpr ⟨_, ok', ?_⟩
  refine Option.some.inj (hr.symm.trans ?_)
  ev [E, horn.hornTrue, hornV, get5, get6, get7, get8, get9, get10, get11, get12, get13, get14, get15]

end Cert.Horn
