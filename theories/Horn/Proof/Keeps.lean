import Horn.Proof.Sem
/-
The functions of `horn.lib` that change little: `hornGrow`, `hornFacts`, `hornPart`, `hornExclude`, `hornFix`, `hornWiden`, `hornJoin`.
-/
namespace Cert.Horn
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Diagrams

set_option linter.unusedSimpArgs false

theorem get5 (a : Array Value) : Value.get a 5 = a[5]? := rfl
theorem get6 (a : Array Value) : Value.get a 6 = a[6]? := rfl
theorem get7 (a : Array Value) : Value.get a 7 = a[7]? := rfl
theorem get8 (a : Array Value) : Value.get a 8 = a[8]? := rfl
theorem get9 (a : Array Value) : Value.get a 9 = a[9]? := rfl
theorem get10 (a : Array Value) : Value.get a 10 = a[10]? := rfl
theorem get11 (a : Array Value) : Value.get a 11 = a[11]? := rfl
theorem get12 (a : Array Value) : Value.get a 12 = a[12]? := rfl
theorem get13 (a : Array Value) : Value.get a 13 = a[13]? := rfl
theorem get14 (a : Array Value) : Value.get a 14 = a[14]? := rfl
theorem get15 (a : Array Value) : Value.get a 15 = a[15]? := rfl

theorem parts_push (ps : List RPart) (q : RPart) : Op2.eval .push (partsV ps) (partV q) = some (partsV (ps ++ [q])) := by
  simp [partsV, op_push]

theorem pget_append {ps : List RPart} {q : RPart} {p : Nat} :
    pget (ps ++ [q]) p = if p < ps.length then pget ps p else if p = ps.length then q else dpart := by
  unfold pget
  simp only [List.getD_eq_getElem?_getD]
  split
  · rw [List.getElem?_append_left (by omega)]
  · split
    · subst_vars; simp
    · rw [List.getElem?_eq_none (by simp; omega)]; rfl

theorem len_append_parts (ps : List RPart) (q : RPart) : (ps ++ [q]).length = ps.length + 1 := by simp

/-! Parts -/

/-- What a Horn says about one part, for one assignment. -/
structure PartP (cs : List (List Int)) (G : Gates) (ns : List Nd) (out : Nat) (q : RPart) (σ : Assignment) : Prop where
  model : cnf σ cs = true → ev ns σ q.bad.toNat = false
  settled : ev ns σ q.bad.toNat = false → ev ns σ out = false → settledB cs q.vars.toNat q.clauseSet.toNat (G.least σ) = true

theorem RowP.part {cs : List (List Int)} {G : Gates} {L fix func up : List Int} {out K : Nat} {ns : List Nd} {ps : List RPart}
    {σ : Assignment} (h : RowP cs G L fix func up out K ns ps σ) {p : Nat} (hp : p < ps.length) : PartP cs G ns out (pget ps p) σ :=
  ⟨fun hm => h.model_bad hm p hp, h.settled p hp⟩

theorem RowP.parts {cs : List (List Int)} {G : Gates} {L fix func up : List Int} {out K : Nat} {ns : List Nd} {ps ps' : List RPart}
    {σ : Assignment} (h : RowP cs G L fix func up out K ns ps σ) (h' : ∀ p < ps'.length, PartP cs G ns out (pget ps' p) σ) :
    RowP cs G L fix func up out K ns ps' σ :=
  ⟨h.model_out, h.model_up, h.fixed, h.defined, fun hm p hp => (h' p hp).model hm, fun p hp => (h' p hp).settled⟩

theorem gateShapedB_parts {n : Nat} {L fix : List Int} {out : Nat} {func up : List Int} {size : Nat} {ps ps' : List RPart}
    (h : gateShapedB n L fix out func up size ps = true) (h' : ∀ p < ps'.length, partB size (pget ps' p) = true) :
    gateShapedB n L fix out func up size ps' = true := by
  simp only [gateShapedB, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, List.all_eq_true.mpr fun p hp => h' p (by simpa using hp)⟩

theorem gateShapedB_part {n : Nat} {L fix : List Int} {out : Nat} {func up : List Int} {size : Nat} {ps : List RPart}
    (h : gateShapedB n L fix out func up size ps = true) {p : Nat} (hp : p < ps.length) : partB size (pget ps p) = true := by
  simp only [gateShapedB, Bool.and_eq_true] at h
  exact all_range h.2 hp

/-! Other changes of a row -/

theorem RowP.out {cs : List (List Int)} {G : Gates} {L fix func up : List Int} {out out' K : Nat} {ns : List Nd} {ps : List RPart}
    {σ : Assignment} (h : RowP cs G L fix func up out K ns ps σ) (hm : cnf σ cs = true → ev ns σ out' = false)
    (hb : ev ns σ out' = false → ev ns σ out = false) : RowP cs G L fix func up out' K ns ps σ :=
  ⟨hm, h.model_up, fun ho => h.fixed (hb ho), fun ho => h.defined (hb ho), h.model_bad, fun p hp hq ho => h.settled p hp hq (hb ho)⟩

theorem gateShapedB_out {n : Nat} {L fix : List Int} {out out' : Nat} {func up : List Int} {size : Nat} {ps : List RPart}
    (h : gateShapedB n L fix out func up size ps = true) (h' : out' < size) : gateShapedB n L fix out' func up size ps = true := by
  simp only [gateShapedB, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨⟨⟨h.1.1.1, h'⟩, h.1.2⟩, h.2⟩

theorem HornD.Ok.good {H : HornD} (ok : H.Ok) : FactsGood H.n H.ds H.fp.all :=
  ⟨nodesOkB_shaped ok.nodes (gateShapedB_facts ok.shape).2.2.2.2.1, by rw [ok.fall]; exact ok.facts⟩

theorem HornD.Ok.shaped {H : HornD} (ok : H.Ok) : shapedB H.n H.ds = true := ok.good.shaped

theorem HornD.Ok.partB {H : HornD} (ok : H.Ok) {p : Nat} (hp : p < H.ps.length) :
    0 ≤ (pget H.ps p).vars ∧ 0 ≤ (pget H.ps p).clauseSet ∧ 0 ≤ (pget H.ps p).bad ∧ (pget H.ps p).bad < H.ds.length :=
  (gateShapedB_facts ok.shape).2.2.2.2.2.2.2 p hp

/-! Writing into a list -/

theorem put_step {C : Calls} {s : Nat} {p e : Expr} {env env' : Env} {old : Value} {i : Nat} {x new : Value}
    (h : (Stmt.set s (.op2 .push (.const (.list #[])) p) e).exec C env = some env')
    (hs : env[s]? = some old) (hp : p.eval C env = some (.int i)) (he : e.eval C env = some x)
    (hput : Value.put x [.int i] old = some new) : env' = env.set s new := by
  have h2 : (Expr.op2 .push (.const (.list #[])) p).eval C env = some (.list ⟨[.int i]⟩) := by
    simp [Expr.eval, hp, op_push]
  rw [put_run he h2] at h
  simp only [update, hs, hput] at h
  exact (Option.some.inj h).symm

theorem ints_put {xs : List Int} {i : Nat} (h : i < xs.length) (x : Int) :
    Value.put (.int x) [.int i] (ints xs) = some (ints (xs.set i x)) :=
  put_map (f := Value.int) xs h (path := []) (y := x) rfl

theorem parts_put {ps : List RPart} {i : Nat} (h : i < ps.length) (q : RPart) :
    Value.put (partV q) [.int i] (partsV ps) = some (partsV (ps.set i q)) :=
  put_map (f := partV) ps h (path := []) (y := q) rfl

theorem iget_set {xs : List Int} {i j : Nat} (h : i < xs.length) (x : Int) :
    iget (xs.set i x) j = if j = i then x else iget xs j := by
  unfold iget
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  split
  · subst_vars; simp [h]
  · rw [ite_eq_right_iff.mpr fun e => absurd e.symm ‹_›]

theorem pget_set {ps : List RPart} {i j : Nat} (h : i < ps.length) (q : RPart) :
    pget (ps.set i q) j = if j = i then q else pget ps j := by
  unfold pget
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  split
  · subst_vars; simp [h]
  · rw [ite_eq_right_iff.mpr fun e => absurd e.symm ‹_›]

/-! Changes of `fix`, `func` and `up` -/

theorem gateShapedB_funcs {n : Nat} {L fix fix' : List Int} {out : Nat} {func func' up up' : List Int} {size : Nat} {ps : List RPart}
    (h : gateShapedB n L fix out func up size ps = true) (e1 : fix'.length = fix.length) (e2 : func'.length = func.length)
    (e3 : up'.length = up.length) (h' : ∀ v < func.length, funcB L fix' func' up' size v = true) :
    gateShapedB n L fix' out func' up' size ps = true := by
  simp only [gateShapedB, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rw [e1, e2, e3]
  refine ⟨⟨h.1.1, List.all_eq_true.mpr fun v hv => h' v (by simpa [e2] using hv)⟩, h.2⟩

theorem gateShapedB_func {n : Nat} {L fix : List Int} {out : Nat} {func up : List Int} {size : Nat} {ps : List RPart}
    (h : gateShapedB n L fix out func up size ps = true) {v : Nat} (hv : v < func.length) : funcB L fix func up size v = true := by
  simp only [gateShapedB, Bool.and_eq_true] at h
  exact all_range h.1.2 hv

theorem RowP.fix {cs : List (List Int)} {G : Gates} {L fix fix' func up : List Int} {out K : Nat} {ns : List Nd} {ps : List RPart}
    {σ : Assignment} (h : RowP cs G L fix func up out K ns ps σ)
    (h' : ev ns σ out = false → ∀ v < fix'.length, iget fix' v ≠ 0 → lit σ (iget fix' v) = true) :
    RowP cs G L fix' func up out K ns ps σ :=
  ⟨h.model_out, h.model_up, h', h.defined, h.model_bad, h.settled⟩

theorem RowP.up {cs : List (List Int)} {G : Gates} {L fix func up up' : List Int} {out K : Nat} {ns : List Nd} {ps : List RPart}
    {σ : Assignment} (h : RowP cs G L fix func up out K ns ps σ)
    (h' : cnf σ cs = true → ∀ v < L.length, iget L v ≠ 0 → lit σ (iget L v) = true → ev ns σ (iget up' v).toNat = true) :
    RowP cs G L fix func up' out K ns ps σ :=
  ⟨h.model_out, h', h.fixed, h.defined, h.model_bad, h.settled⟩

/-! The proofs -/

variable {C : Calls} (hH : C[horn.Horn.invariant.pos]? = some horn.Horn.invariant.call)

include hH in
theorem hornPart_keeps : Keeps C horn.hornPart horn.hornPart.call := by
  intro args v ha h
  obtain ⟨x, y, rfl, hx, ⟨p, rfl⟩⟩ := promised2 ha
  obtain ⟨H, ok, rfl⟩ := (horn_iff hH).mp hx
  obtain ⟨env, h1, hr⟩ := call_some h
  simp only [horn.hornPart, Stmt.exec] at h1
  cases h1
  by_cases hp : 0 ≤ p ∧ p < H.ps.length
  · obtain ⟨P, rfl⟩ := Int.eq_ofNat_of_zero_le hp.1
    have hP : P < H.ps.length := by omega
    refine (horn_iff hH).mpr ⟨{ H with ps := H.ps ++ [pget H.ps P] }, ?_, ?_⟩
    · refine ⟨ok.nfit, ok.ffit, ok.nall, ok.fall, ok.scope, ok.so, ok.gates, ok.forcing, ok.nodes, ok.facts, ?_, ?_⟩
      · refine gateShapedB_parts ok.shape fun q hq => ?_
        rw [pget_append]
        split
        · exact gateShapedB_part ok.shape (by omega)
        · rw [ifp (by simp at hq; omega)]; exact gateShapedB_part ok.shape hP
      · refine hornedB_iff.mpr fun r hr => ?_
        have row := hornedB_iff.mp ok.horned r hr
        refine row.parts fun q hq => ?_
        rw [pget_append]
        split
        · exact row.part (by omega)
        · rw [ifp (by simp at hq; omega)]; exact row.part hP
    · refine Option.some.inj (hr.symm.trans ?_)
      ev [horn.hornPart, hornV, get5, get6, get7, get8, get9, get10, get11, get12, get13, get14, get15, get_parts hP, parts_push]
  · exfalso
    by_cases h0 : p < 0
    · ev_at hr [horn.hornPart, hornV, get5, get6, get7, get8, get9, get10, get11, get12, get13, get14, get15, Value.get, h0, partsV]
    · have : ¬ p.toNat < H.ps.length := by omega
      ev_at hr [horn.hornPart, hornV, get5, get6, get7, get8, get9, get10, get11, get12, get13, get14, get15, Value.get, h0, partsV, this]

include hH in
theorem hornExclude_keeps : Keeps C horn.hornExclude horn.hornExclude.call := by
  intro args v ha h
  obtain ⟨x, y, z, rfl, hx, ⟨p, rfl⟩, ⟨w, rfl⟩⟩ := promised3 ha
  obtain ⟨H, ok, rfl⟩ := (horn_iff hH).mp hx
  have cLook : horn.hornExclude.calls[horn.look.pos]? = some horn.look.call := rfl
  obtain ⟨env, h1, hr⟩ := call_some h
  obtain ⟨y, hy, rfl⟩ := set_some h1
  by_cases hp : 0 ≤ p ∧ p < H.ps.length
  · obtain ⟨P, rfl⟩ := Int.eq_ofNat_of_zero_le hp.1
    have hP : P < H.ps.length := by omega
    obtain ⟨r, rfl, h0, h1, h2, h3, h4, h5, he⟩ := look_eval cLook ok.good ok.ffit (w := w) (both := false) (a := H.out) (b := (pget H.ps P).bad) hy
      (by ev [horn.hornExclude, hornV, get9, get14, get15, get_parts hP, part2])
    obtain ⟨R, rfl⟩ := Int.eq_ofNat_of_zero_le h4
    refine (horn_iff hH).mpr ⟨{ H with out := R }, ?_, ?_⟩
    · refine ⟨ok.nfit, ok.ffit, ok.nall, ok.fall, ok.scope, ok.so, ok.gates, ok.forcing, ok.nodes, ok.facts, gateShapedB_out ok.shape (by dsimp only; omega), ?_⟩
      refine hornedB_iff.mpr fun r hr => ?_
      have row := hornedB_iff.mp ok.horned r hr
      have hb := row.part hP
      have e := he (ofRow r)
      simp only [op, Bool.false_eq_true, ite_false, Int.toNat_natCast] at e
      refine row.out (fun hm => ?_) (fun ho => ?_)
      · rw [e, row.model_out hm, hb.model hm]; rfl
      · rw [e, Bool.or_eq_false_iff] at ho; exact ho.1
    · refine Option.some.inj (hr.symm.trans ?_)
      ev [horn.hornExclude, hornV, get5, get6, get7, get8, get9, get10, get11, get12, get13, get14, get15]
  · exfalso
    by_cases h0 : p < 0
    · ev_at hy [horn.hornExclude, hornV, get9, get14, get15, Value.get, h0, partsV]
    · have : ¬ p.toNat < H.ps.length := by omega
      ev_at hy [horn.hornExclude, hornV, get9, get14, get15, Value.get, h0, partsV, this]

theorem abs_step {C : Calls} {env env' : Env} {l : Int} {a : Value} (h0 : env[1]? = some (.int l)) (h4 : env[4]? = some a)
    (h : (Stmt.ite (.op2 .lt (.var 1) (.const (.int 0))) (.set 4 noPath (.op2 .add (.const (.int 0)) (.op2 .mul (.const (.int (-1))) (.var 1))))
      .skip).exec C (env.set 4 (.int l)) = some env') : env' = env.set 4 (.int l.natAbs) := by
  have hl4 : 4 < env.length := (List.getElem?_eq_some_iff.mp h4).1
  rcases ite_some h with ⟨hc, h⟩ | ⟨hc, h⟩
  · obtain ⟨y, hy, rfl⟩ := set_some h
    have : l < 0 := by
      simp [Expr.eval, List.getElem?_set, h0, show (1 : Nat) ≠ 4 by omega, op_lt] at hc; exact hc
    simp [Expr.eval, List.getElem?_set, h0, show (1 : Nat) ≠ 4 by omega, op_add, op_mul] at hy
    rw [← hy]
    simp only [List.set_set]
    congr 2; omega
  · simp only [Stmt.exec, Option.some.injEq] at h
    have : ¬ l < 0 := by
      simp [Expr.eval, List.getElem?_set, h0, show (1 : Nat) ≠ 4 by omega, op_lt] at hc; omega
    rw [← h]
    congr 2; omega

include hH in
theorem hornFix_keeps : Keeps C horn.hornFix horn.hornFix.call := by
  intro args v ha h
  obtain ⟨x, y, z, u, rfl, hx, ⟨l, rfl⟩, ⟨X, rfl⟩, ⟨w, rfl⟩⟩ := promised4 ha
  obtain ⟨H, ok, rfl⟩ := (horn_iff hH).mp hx
  have cLook : horn.hornFix.calls[horn.look.pos]? = some horn.look.call := rfl
  have cNodeAt : horn.hornFix.calls[horn.nodeAt.pos]? = some horn.nodeAt.call := rfl
  obtain ⟨hl, -, hlv⟩ := gatesOkB_facts ok.gates
  obtain ⟨-, hfx, hfn, hup, h2, hout, hv, hp⟩ := gateShapedB_facts ok.shape
  let E (a b c : Value) : Env := [hornV H, .int l, .int X, .int w, a, b, c]
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨y, hy, rfl⟩ := set_some h1
  obtain rfl : y = .int l := Option.some.inj (hy.symm.trans (by ev [horn.hornFix]))
  obtain ⟨e1, h1, h⟩ := seq_some h
  have e1e := abs_step (l := l) (a := Value.int 0) (by ev [horn.hornFix]) (by ev [horn.hornFix]) h1
  subst e1e
  have ee : (([hornV H, .int l, .int X, .int w] ++ List.replicate horn.hornFix.locals (Value.int 0)).set 4 (Value.int l.natAbs)) =
      E (.int l.natAbs) (.int 0) (.int 0) := by simp [E, horn.hornFix, List.replicate]
  rw [ee] at h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  have hvn : 0 < l.natAbs ∧ l.natAbs ≤ H.n := by
    ev_at hq [E, hornV, cnfValue]; omega
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  have hlit : iget H.lit l.natAbs = 0 := by
    ev_at hq [E, hornV, get_ints' (show l.natAbs < H.lit.length by omega)]; exact hq
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨y, hy, rfl⟩ := set_some h1
  obtain ⟨X, rfl, hX', rfl⟩ := node_eval cNodeAt ok.nfit (x := X) hy (by ev [E, hornV, get13])
  rw [ok.nall] at hX'
  rw [ok.nall] at h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  have hnode : (rget H.ds X).1 = (l.natAbs : Int) ∧ ((l < 0 ∧ (rget H.ds X).2.1 = 0 ∧ (rget H.ds X).2.2 = 1) ∨
      (0 < l ∧ (rget H.ds X).2.1 = 1 ∧ (rget H.ds X).2.2 = 0)) := by
    ev_at hq [E, nodeV]; simpa only [and_assoc] using hq
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  obtain ⟨z, hz1, hz2⟩ := eq_true hq
  obtain rfl : z = .int X := Option.some.inj (hz2.symm.trans (by ev [E]))
  obtain ⟨r, er, -, -, -, -, -, -, he⟩ := look_eval cLook ok.good ok.ffit (w := w) (both := true) (a := X) (b := H.out) hz1
    (by ev [E, hornV, get9, get14])
  cases er
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨y, hy, rfl⟩ := set_some h1
  obtain rfl : y = ints H.fix := Option.some.inj (hy.symm.trans (by ev [E, hornV, get8]))
  have hvf : l.natAbs < H.fix.length := by omega
  have := put_step h (old := ints H.fix) (i := l.natAbs) (x := .int l) (by simp [E]) (by ev [E]) (by ev [E]) (ints_put hvf l)
  subst this
  refine (horn_iff hH).mpr ⟨{ H with fix := H.fix.set l.natAbs l }, ?_, ?_⟩
  · refine ⟨ok.nfit, ok.ffit, ok.nall, ok.fall, ok.scope, ok.so, ok.gates, ok.forcing, ok.nodes, ok.facts, ?_, ?_⟩
    · refine gateShapedB_funcs ok.shape (by simp) rfl rfl fun v' hv' => ?_
      have old := gateShapedB_func ok.shape hv'
      simp only [funcB, iget_set hvf] at old ⊢
      split
      · rename_i e; subst e
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at old ⊢
        refine ⟨old.1, .inr ⟨?_, hlit⟩⟩
        omega
      · exact old
    · refine hornedB_iff.mpr fun r hr => ?_
      have row := hornedB_iff.mp ok.horned r hr
      refine row.fix fun ho v' hv' h0 => ?_
      rw [iget_set hvf] at h0 ⊢
      split
      · have e := he (ofRow r)
        simp only [Int.toNat_natCast] at e
        rw [ev_litnode ok.shaped hX' hnode.1 (by omega) hnode.2] at e
        simp only [op, ite_true, Int.toNat_natCast, ho, Bool.and_false] at e
        cases hlσ : lit (ofRow r) l
        · rw [hlσ] at e; cases e
        · rfl
      · rw [ifn (by assumption)] at h0
        exact row.fixed ho v' (by simpa using hv') h0
  · refine Option.some.inj (hr.symm.trans ?_)
    ev [E, horn.hornFix, hornV, get5, get6, get7, get8, get9, get10, get11, get12, get13, get14, get15]

include hH in
theorem hornWiden_keeps : Keeps C horn.hornWiden horn.hornWiden.call := by
  intro args v ha h
  obtain ⟨x, y, z, u, rfl, hx, ⟨y, rfl⟩, ⟨Z, rfl⟩, ⟨w, rfl⟩⟩ := promised4 ha
  obtain ⟨H, ok, rfl⟩ := (horn_iff hH).mp hx
  have cLook : horn.hornWiden.calls[horn.look.pos]? = some horn.look.call := rfl
  obtain ⟨hl, -, hlv⟩ := gatesOkB_facts ok.gates
  obtain ⟨-, hfx, hfn, hup, h2, hout, hv, hp⟩ := gateShapedB_facts ok.shape
  let E (a : Value) : Env := [hornV H, .int y, .int Z, .int w, a]
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  have hsz : H.np.size = H.ds.length := by rw [Pieces.size_eq ok.nfit, ok.nall]
  have hy : 0 < y ∧ y ≤ H.n ∧ 0 ≤ Z ∧ Z < H.ds.length := by
    ev_at hq [horn.hornWiden, hornV, cnfValue, get13, piecesV, List.replicate]; omega
  obtain ⟨Y, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ y by omega)
  obtain ⟨Z, rfl⟩ := Int.eq_ofNat_of_zero_le hy.2.2.1
  have hY : Y < H.up.length := by omega
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  obtain ⟨z, hz1, hz2⟩ := eq_true hq
  obtain rfl : z = .int (iget H.up Y) := Option.some.inj (hz2.symm.trans (by
    ev [horn.hornWiden, hornV, get12, List.replicate, get_ints' hY]))
  obtain ⟨r, er, -, -, -, -, -, -, he⟩ := look_eval cLook ok.good ok.ffit (w := w) (both := true) (a := iget H.up Y) (b := Z) hz1
    (by ev [horn.hornWiden, hornV, get12, get14, List.replicate, get_ints' hY])
  cases er
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  obtain rfl : x = ints H.up := Option.some.inj (hx.symm.trans (by ev [horn.hornWiden, hornV, get12, List.replicate]))
  have := put_step h (old := ints H.up) (i := Y) (x := .int Z) (by simp [horn.hornWiden, List.replicate])
    (by ev [horn.hornWiden, List.replicate]) (by ev [horn.hornWiden, List.replicate]) (ints_put hY Z)
  subst this
  refine (horn_iff hH).mpr ⟨{ H with up := H.up.set Y Z }, ?_, ?_⟩
  · refine ⟨ok.nfit, ok.ffit, ok.nall, ok.fall, ok.scope, ok.so, ok.gates, ok.forcing, ok.nodes, ok.facts, ?_, ?_⟩
    · refine gateShapedB_funcs ok.shape rfl rfl (by simp) fun v' hv' => ?_
      have old := gateShapedB_func ok.shape hv'
      dsimp only at old ⊢
      simp only [funcB, iget_set hY] at old ⊢
      split
      · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at old ⊢
        exact ⟨⟨⟨old.1.1.1, by omega⟩, by omega⟩, old.2⟩
      · exact old
    · refine hornedB_iff.mpr fun r hr => ?_
      have row := hornedB_iff.mp ok.horned r hr
      refine row.up fun hm v' hv' h0 hlσ => ?_
      have old := row.model_up hm v' hv' h0 hlσ
      rw [iget_set hY]
      split
      · subst_vars
        have e := he (ofRow r)
        simp only [op, ite_true, Int.toNat_natCast] at e
        rw [old] at e
        simp only [Int.toNat_natCast]
        simpa using e.symm
      · exact old
  · refine Option.some.inj (hr.symm.trans ?_)
    ev [horn.hornWiden, List.replicate, hornV, get5, get6, get7, get8, get9, get10, get11, get12, get13, get14, get15]

theorem settledB_zero (cs : List (List Int)) (V : Nat) (τ : Assignment) : settledB cs V 0 τ = true := by
  simp [settledB]

theorem settledB_or {n : Nat} {cs : List (List Int)} (hc : InScope n cs) {V W K K' : Nat} {τ : Assignment}
    (h : settledB cs V K τ = true) (h' : settledB cs W K' τ = true) : settledB cs (V ||| W) (K ||| K') τ = true := by
  rw [settledB_iff hc] at h h' ⊢
  exact (h.keep fun v hv => ⟨in_or.mpr (.inl hv), rfl⟩).or (h'.keep fun v hv => ⟨in_or.mpr (.inr hv), rfl⟩)

theorem HornD.Ok.ev_zero {H : HornD} (ok : H.Ok) (σ : Assignment) : ev (nds H.ds) σ 0 = false :=
  Diagrams.ev_zero (shapedB_in ok.shaped).1 σ

theorem HornD.Ok.ev_one {H : HornD} (ok : H.Ok) (σ : Assignment) : ev (nds H.ds) σ 1 = true :=
  Diagrams.ev_one (shapedB_in ok.shaped).1 σ

include hH in
theorem hornJoin_keeps : Keeps C horn.hornJoin horn.hornJoin.call := by
  intro args v ha h
  obtain ⟨x, y, z, u, rfl, hx, ⟨p, rfl⟩, ⟨q, rfl⟩, ⟨w, rfl⟩⟩ := promised4 ha
  obtain ⟨H, ok, rfl⟩ := (horn_iff hH).mp hx
  have cLook : horn.hornJoin.calls[horn.look.pos]? = some horn.look.call := rfl
  let E (a b c d : Value) : Env := [hornV H, .int p, .int q, .int w, a, b, c, d]
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  have hpq : p ≠ q := by ev_at hq [horn.hornJoin, List.replicate]; exact hq
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  obtain rfl : x = partsV H.ps := Option.some.inj (hx.symm.trans (by ev [horn.hornJoin, hornV, get15, List.replicate]))
  have inr : ∀ (k : Int) (y : Value) (s t : Nat) (env : Env), env[s]? = some (partsV H.ps) →
      (Expr.op2 .get (.var s) (.var t)).eval horn.hornJoin.calls env = some y → ∀ (hk : env[t]? = some (.int k)),
      ∃ K : Nat, k = K ∧ K < H.ps.length ∧ y = partV (pget H.ps K) := by
    intro k y s t env hs hy hk
    simp only [Expr.eval, hs, hk] at hy
    obtain ⟨m, hm, d, hd, rfl⟩ := map_get hy
    cases hm
    obtain ⟨hl, e⟩ := getElem?_lt hd
    refine ⟨m, rfl, hl, ?_⟩
    rw [← e]; unfold pget; rw [getD_eq hl]
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  obtain ⟨P, rfl, hP, rfl⟩ := inr p x 4 1 _ (by simp [horn.hornJoin, List.replicate]) hx (by simp [horn.hornJoin, List.replicate])
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  obtain ⟨Q, rfl, hQ, rfl⟩ := inr q x 4 2 _ (by simp [horn.hornJoin, List.replicate]) hx (by simp [horn.hornJoin, List.replicate])
  obtain ⟨hp0, hp1, hp2, hp3⟩ := ok.partB hP
  obtain ⟨hq0, hq1, hq2, hq3⟩ := ok.partB hQ
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  obtain ⟨r, rfl, -, -, -, -, hr0, hr1, he⟩ := look_eval cLook ok.good ok.ffit (w := w) (both := false) (a := (pget H.ps P).bad)
    (b := (pget H.ps Q).bad) hx (by ev [horn.hornJoin, hornV, get14, List.replicate, partV])
  obtain ⟨R, rfl⟩ := Int.eq_ofNat_of_zero_le hr0
  obtain ⟨VP, eVP⟩ := Int.eq_ofNat_of_zero_le hp0
  obtain ⟨KP, eKP⟩ := Int.eq_ofNat_of_zero_le hp1
  obtain ⟨VQ, eVQ⟩ := Int.eq_ofNat_of_zero_le hq0
  obtain ⟨KQ, eKQ⟩ := Int.eq_ofNat_of_zero_le hq1
  let X : RPart := ⟨(VP ||| VQ : Nat), (KP ||| KQ : Nat), R⟩
  obtain ⟨e1, h1, h⟩ := seq_some h
  have := put_step h1 (old := partsV H.ps) (i := P) (x := partV X) (by simp [horn.hornJoin, List.replicate])
    (by ev [horn.hornJoin, List.replicate]) (by ev [horn.hornJoin, List.replicate, partV, eVP, eKP, eVQ, eKQ, op_join, X])
    (parts_put hP X)
  subst this
  have hQ' : Q < (H.ps.set P X).length := by simpa using hQ
  have := put_step h (old := partsV (H.ps.set P X)) (i := Q) (x := partV dpart) (by simp [horn.hornJoin, List.replicate])
    (by ev [horn.hornJoin, List.replicate]) (by ev [horn.hornJoin, List.replicate, partV, dpart]) (parts_put hQ' dpart)
  subst this
  have hne : Q ≠ P := fun e => hpq (by omega)
  have gp : ∀ j, pget ((H.ps.set P X).set Q dpart) j = if j = Q then dpart else if j = P then X else pget H.ps j := by
    intro j; rw [pget_set hQ', pget_set hP]
  refine (horn_iff hH).mpr ⟨{ H with ps := (H.ps.set P X).set Q dpart }, ?_, ?_⟩
  · refine ⟨ok.nfit, ok.ffit, ok.nall, ok.fall, ok.scope, ok.so, ok.gates, ok.forcing, ok.nodes, ok.facts, ?_, ?_⟩
    · refine gateShapedB_parts ok.shape fun j hj => ?_
      rw [gp]
      split
      · simp [partB, dpart]; omega
      · split
        · simp [partB, X]; omega
        · exact gateShapedB_part ok.shape (by simpa using hj)
    · refine hornedB_iff.mpr fun r hr => ?_
      have row := hornedB_iff.mp ok.horned r hr
      refine row.parts fun j hj => ?_
      rw [gp]
      split
      · exact ⟨fun _ => by simpa [dpart] using ok.ev_zero (ofRow r), fun _ _ => by simpa [dpart] using settledB_zero _ _ _⟩
      · split
        · have a := row.part hP
          have b := row.part hQ
          have e := he (ofRow r)
          simp only [op, Bool.false_eq_true, ite_false, Int.toNat_natCast] at e
          refine ⟨fun hm => ?_, fun hb ho => ?_⟩
          · simp only [X, Int.toNat_natCast]; rw [e, a.model hm, b.model hm]; rfl
          · simp only [X, Int.toNat_natCast] at hb ⊢
            rw [e, Bool.or_eq_false_iff] at hb
            have sa := a.settled hb.1 ho
            have sb := b.settled hb.2 ho
            rw [eVP, eKP, Int.toNat_natCast, Int.toNat_natCast] at sa
            rw [eVQ, eKQ, Int.toNat_natCast, Int.toNat_natCast] at sb
            exact settledB_or ok.scope sa sb
        · exact row.part (by simpa using hj)
  · refine Option.some.inj (hr.symm.trans ?_)
    ev [horn.hornJoin, List.replicate, hornV, get5, get6, get7, get8, get9, get10, get11, get12, get13, get14, get15]

/-! More nodes, more facts -/

theorem rget_append_right {ds ms : List Raw} {i : Nat} (h : ds.length ≤ i) : rget (ds ++ ms) i = rget ms (i - ds.length) := by
  unfold rget; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem nodesOkB_append {n : Int} {L : List Int} {ds ms : List Raw} (h : nodesOkB n L ds 0 = true)
    (h' : nodesOkB n L ms ds.length = true) : nodesOkB n L (ds ++ ms) 0 = true := by
  unfold nodesOkB at h h' ⊢
  refine List.all_eq_true.mpr fun j hj => ?_
  have hj : j < ds.length + ms.length := by simpa using hj
  simp only [Nat.zero_add] at h ⊢
  by_cases hd : j < ds.length
  · rw [rget_append hd]
    simpa using all_range h hd
  · have := all_range h' (i := j - ds.length) (by omega)
    rwa [show ds.length + (j - ds.length) = j by omega, ← rget_append_right (by omega)] at this

theorem belowI_append {ds ms : List Raw} {a : Nat} (h : a < ds.length) (v : Int) (t : Bool) :
    belowI (ds ++ ms) a v t = belowI ds a v t := by
  unfold belowI
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem factOkB_nodes {ds ms : List Raw} {fs : List RFact} {k : Nat} (h : factOkB ds fs k = true) :
    factOkB (ds ++ ms) fs k = true := by
  unfold factOkB at h ⊢
  simp only at h ⊢
  by_cases hr : 0 ≤ (fget fs k).a ∧ (fget fs k).a < ds.length ∧ 0 ≤ (fget fs k).b ∧ (fget fs k).b < ds.length ∧
      0 ≤ (fget fs k).r ∧ (fget fs k).r < ds.length
  · rw [ifp hr] at h
    rw [ifp (by simp; omega)]
    by_cases hv : (fget fs k).v = 0
    · rw [ifp hv] at h ⊢; exact h
    · rw [ifn hv] at h ⊢
      by_cases hl : 0 ≤ (fget fs k).lo ∧ (fget fs k).lo < k ∧ 0 ≤ (fget fs k).hi ∧ (fget fs k).hi < k
      · rw [ifp hl] at h ⊢
        simp only [sideB, belowI_append (show (fget fs k).a.toNat < ds.length by omega),
          belowI_append (show (fget fs k).b.toNat < ds.length by omega), belowI_append (show (fget fs k).r.toNat < ds.length by omega)]
        exact h
      · rw [ifn hl] at h; cases h
  · rw [ifn hr] at h; cases h

theorem factsOkB_nodes {ds ms : List Raw} {fs : List RFact} (h : factsOkB ds fs 0 = true) : factsOkB (ds ++ ms) fs 0 = true := by
  unfold factsOkB at h ⊢
  exact List.all_eq_true.mpr fun j hj => factOkB_nodes (List.all_eq_true.mp h j hj)

theorem factOkB_facts {ds : List Raw} {fs more : List RFact} {k : Nat} (hk : k < fs.length) :
    factOkB ds (fs ++ more) k = factOkB ds fs k := by
  unfold factOkB
  simp only [fget_append hk]
  split
  · split
    · rfl
    · split
      · rename_i hl
        rw [fget_append (show (fget fs k).lo.toNat < fs.length by omega), fget_append (show (fget fs k).hi.toNat < fs.length by omega)]
      · rfl
  · rfl

theorem factsOkB_append {ds : List Raw} {fs more : List RFact} (h : factsOkB ds fs 0 = true)
    (h' : factsOkB ds (fs ++ more) fs.length = true) : factsOkB ds (fs ++ more) 0 = true := by
  unfold factsOkB at h h' ⊢
  refine List.all_eq_true.mpr fun j hj => ?_
  have hj : j < fs.length + more.length := by simpa using hj
  simp only [Nat.zero_add] at h ⊢
  by_cases hd : j < fs.length
  · rw [factOkB_facts hd]
    simpa using all_range h hd
  · have := all_range h' (i := j - fs.length) (by simp; omega)
    rwa [show fs.length + (j - fs.length) = j by omega] at this

theorem ev_append {ds ms : List Raw} (σ : Assignment) {i : Nat} (h : i < ds.length) :
    ev (nds (ds ++ ms)) σ i = ev (nds ds) σ i := by
  unfold ev vals
  rw [show nds (ds ++ ms) = nds ds ++ nds ms by simp [nds], List.foldl_append, foldl_get]
  rw [foldl_length]; simpa using h

theorem gateShapedB_size {n : Nat} {L fix : List Int} {out : Nat} {func up : List Int} {size size' : Nat} {ps : List RPart}
    (h : gateShapedB n L fix out func up size ps = true) (hs : size ≤ size') : gateShapedB n L fix out func up size' ps = true := by
  simp only [gateShapedB, funcB, partB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h ⊢
  refine ⟨⟨⟨⟨h.1.1.1.1, by omega⟩, by omega⟩, fun v hv => ?_⟩, fun p hp => ?_⟩
  · have := h.1.2 v hv; exact ⟨⟨⟨⟨this.1.1.1.1, by omega⟩, this.1.1.2⟩, by omega⟩, this.2⟩
  · have := h.2 p hp; exact ⟨this.1, by omega⟩

theorem HornD.Ok.row_nodes {H : HornD} (ok : H.Ok) {ns : List Nd} {σ : Assignment} {r : List Bool}
    (hr : r ∈ table H.n) (he : ∀ i < H.ds.length, ev ns σ i = ev (nds H.ds) (ofRow r) i) (hσ : σ = ofRow r) :
    RowP H.cs (toGates H.cs H.lit H.forcing H.order H.place) H.lit H.fix H.func H.up H.out H.K ns H.ps σ := by
  subst hσ
  have row := hornedB_iff.mp ok.horned r hr
  obtain ⟨hl, -, -⟩ := gatesOkB_facts ok.gates
  obtain ⟨-, hfx, hfn, hup, h2, hout, hb4, hp⟩ := gateShapedB_facts ok.shape
  have E : ∀ x : Int, 0 ≤ x → x < H.ds.length → ev ns (ofRow r) x.toNat = ev (nds H.ds) (ofRow r) x.toNat :=
    fun x h0 h1 => he _ (by omega)
  have eo := he _ hout
  refine ⟨fun hm => by rw [eo]; exact row.model_out hm, fun hm v hv h0 hlσ => ?_, fun ho => row.fixed (by rw [← eo]; exact ho),
    fun ho v hv => ?_, fun hm p hp' => ?_, fun p hp' hb ho => ?_⟩
  · have := hb4 v (by omega); rw [E _ this.2.2.1 this.2.2.2.1]; exact row.model_up hm v hv h0 hlσ
  · have := row.defined (by rw [← eo]; exact ho) v hv
    have b := hb4 v (by omega)
    rwa [E _ b.1 b.2.1]
  · have := hp p hp'; rw [E _ this.2.2.1 this.2.2.2]; exact row.model_bad hm p hp'
  · have := hp p hp'
    rw [E _ this.2.2.1 this.2.2.2] at hb
    exact row.settled p hp' hb (by rw [← eo]; exact ho)

theorem nodes_cat (ds ms : List Raw) : Op2.eval .cat (nodesV ds) (nodesV ms) = some (nodesV (ds ++ ms)) := by
  simp [nodesV, op_cat]

theorem facts_cat (fs more : List RFact) : Op2.eval .cat (factsV fs) (factsV more) = some (factsV (fs ++ more)) := by
  simp [factsV, op_cat]

include hH in
theorem hornGrow_keeps : Keeps C horn.hornGrow horn.hornGrow.call := by
  intro args v ha h
  obtain ⟨x, y, rfl, hx, hm⟩ := promised2 ha
  obtain ⟨H, ok, rfl⟩ := (horn_iff hH).mp hx
  obtain ⟨ms, rfl⟩ := (nodes_ok _).mp hm
  have cNodesOk : horn.hornGrow.calls[horn.nodesOk.pos]? = some horn.nodesOk.call := rfl
  have cMoreNodes : horn.hornGrow.calls[horn.moreNodes.pos]? = some horn.moreNodes.call := rfl
  obtain ⟨hl, -, -⟩ := gatesOkB_facts ok.gates
  have hsz : H.np.size = H.ds.length := by rw [Pieces.size_eq ok.nfit, ok.nall]
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨hq, rfl⟩ := require_some h
  rw [eval_call cNodesOk (vs := [.int H.n, ints H.lit, nodesV ms, .int (H.ds.length : Nat)])
    (by ev [horn.hornGrow, hornV, cnfValue, get13, piecesV, hsz, List.replicate]), nodesOk_run hl] at hq
  have hn := nodesOkB_append ok.nodes (Value.bool.inj (Option.some.inj hq))
  refine (horn_iff hH).mpr ⟨{ H with ds := H.ds ++ ms, np := H.np.grow ms }, ?_, ?_⟩
  · refine ⟨Pieces.grow_fit ok.nfit ms, ok.ffit, by rw [Pieces.grow_all, ok.nall], ok.fall, ok.scope, ok.so, ok.gates, ok.forcing, hn,
      factsOkB_nodes ok.facts, gateShapedB_size ok.shape (by simp), ?_⟩
    refine hornedB_iff.mpr fun r hr => ok.row_nodes hr (fun i hi => ev_append _ hi) rfl
  · refine Option.some.inj (hr.symm.trans ?_)
    ev [horn.hornGrow, List.replicate, hornV, get5, get6, get7, get8, get9, get10, get11, get12, get13, get14, get15, cMoreNodes,
      moreNodes_run _ (Pieces.rounds_nn ok.nfit)]

include hH in
theorem hornFacts_keeps : Keeps C horn.hornFacts horn.hornFacts.call := by
  intro args v ha h
  obtain ⟨x, y, rfl, hx, hm⟩ := promised2 ha
  obtain ⟨H, ok, rfl⟩ := (horn_iff hH).mp hx
  obtain ⟨more, rfl⟩ := (facts_ok _).mp hm
  have cNewFactOk : horn.hornFacts.calls[horn.newFactOk.pos]? = some horn.newFactOk.call := rfl
  have cMoreFacts : horn.hornFacts.calls[horn.moreFacts.pos]? = some horn.moreFacts.call := rfl
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨⟨w, rfl⟩, hk⟩ := loop_inv (n := more.length)
    (fun k e => (∃ w, e = [hornV H, factsV more, w]) ∧ ∀ i < k, factOkB H.ds (H.fs ++ more) (H.fs.length + i) = true)
    h (by ev [horn.hornFacts, List.replicate, len_facts]) ⟨⟨.int 0, by simp [horn.hornFacts, List.replicate]⟩, fun i h => absurd h (Nat.not_lt_zero i)⟩
    (by
      rintro k e e' hk ⟨⟨w, rfl⟩, ih⟩ he
      obtain ⟨hq, rfl⟩ := require_some he
      rw [eval_call cNewFactOk (vs := [piecesV nodeV H.np, piecesV factV H.fp, factsV more, .int k])
        (by ev [horn.hornFacts, hornV, get13, get14])] at hq
      have hn := newFactOk_true ok.nfit ok.ffit hk hq
      rw [ok.nall, ok.fall] at hn
      refine ⟨⟨.int k, by simp⟩, fun i hi => ?_⟩
      by_cases e : i = k
      · subst e; exact hn
      · exact ih i (by omega))
  have hf : factsOkB H.ds (H.fs ++ more) H.fs.length = true := by
    unfold factsOkB
    refine List.all_eq_true.mpr fun j hj => hk j (by simpa using hj)
  refine (horn_iff hH).mpr ⟨{ H with fs := H.fs ++ more, fp := H.fp.grow more }, ⟨ok.nfit, Pieces.grow_fit ok.ffit more, ok.nall,
    by rw [Pieces.grow_all, ok.fall], ok.scope, ok.so, ok.gates, ok.forcing, ok.nodes, factsOkB_append ok.facts hf, ok.shape, ok.horned⟩, ?_⟩
  refine Option.some.inj (hr.symm.trans ?_)
  ev [horn.hornFacts, List.replicate, hornV, get5, get6, get7, get8, get9, get10, get11, get12, get13, get14, get15, cMoreFacts,
    moreFacts_run _ (Pieces.rounds_nn ok.ffit)]

/-! `hornStart` -/

theorem promised8 {C : Calls} {t1 t2 t3 t4 t5 t6 t7 t8 : Ty} {args : List Value} (h : Promised C [t1, t2, t3, t4, t5, t6, t7, t8] args) :
    ∃ a b c d e f g k, args = [a, b, c, d, e, f, g, k] ∧ t1.Ok C a ∧ t2.Ok C b ∧ t3.Ok C c ∧ t4.Ok C d ∧ t5.Ok C e ∧ t6.Ok C f ∧
      t7.Ok C g ∧ t8.Ok C k := by
  match args, h with
  | [a, b, c, d, e, f, g, k], h => exact ⟨a, b, c, d, e, f, g, k, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

theorem fill_ints (k : Nat) (x : Int) : Op2.eval .fill (.int k) (.int x) = some (ints (List.replicate k x)) := by
  rw [op_fill]; simp [ints, List.map_replicate]

theorem fill_ints' (k : Nat) (x : Int) : Op2.eval .fill (.int ((k : Int) + 1)) (.int x) = some (ints (List.replicate (k + 1) x)) := by
  have := fill_ints (k + 1) x; simpa using this

theorem iget_replicate {k v : Nat} {x : Int} (h : v < k) : iget (List.replicate k x) v = x := by
  rw [iget_eq (by simpa using h)]; simp

def startNodes : List Raw := [(0, 0, 0), (0, 0, 0)]

theorem start_ev (σ : Assignment) : ev (nds startNodes) σ 0 = false ∧ ev (nds startNodes) σ 1 = true := by
  simp [ev, vals, nds, startNodes, next]

variable (hF : C[components.Implied.invariant.pos]? = some components.Implied.invariant.call)

include hH hF in
theorem hornStart_keeps : Keeps C horn.hornStart horn.hornStart.call := by
  intro args v ha h
  obtain ⟨D, s, o, li, g, fo, od, pl, rfl, hD, ⟨S, rfl⟩, ⟨O, rfl⟩, hli, ⟨G, rfl⟩, hfo, hod, hpl⟩ := promised8 ha
  obtain ⟨n, cs, ds, hc, -, -, rfl⟩ := (implied_iff hF).mp hD
  obtain ⟨lit, rfl⟩ := (ints_ok _).mp hli
  obtain ⟨forcing, rfl⟩ := (cls_ok _).mp hfo
  obtain ⟨order, rfl⟩ := (ints_ok _).mp hod
  obtain ⟨place, rfl⟩ := (ints_ok _).mp hpl
  have cGatesOk : horn.hornStart.calls[horn.gatesOk.pos]? = some horn.gatesOk.call := rfl
  have cForcingOk : horn.hornStart.calls[horn.forcingOk.pos]? = some horn.forcingOk.call := rfl
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  obtain rfl : x = cnfValue n cs := Option.some.inj (hx.symm.trans (by ev [horn.hornStart]))
  let E : Env := [.list #[cnfValue n cs, cls ds], .int S, .int O, ints lit, .int G, cls forcing, ints order, ints place, cnfValue n cs]
  have eE : ([.list #[cnfValue n cs, cls ds], .int S, .int O, ints lit, .int G, cls forcing, ints order, ints place] ++
      List.replicate horn.hornStart.locals (Value.int 0)).set 8 (cnfValue n cs) = E := by simp [E, horn.hornStart, List.replicate]
  rw [eE] at h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  obtain ⟨hq, h3⟩ := and_true hq
  obtain ⟨h1, h2⟩ := and_true hq
  obtain ⟨S, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h1)
  obtain ⟨O, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h2)
  have hSO := subset_some h3 rfl rfl
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  have hG : 0 ≤ G := by
    apply Classical.byContradiction; intro hG
    rw [eval_call cGatesOk (vs := [.int n, ints lit, .int G]) (by ev [E, cnfValue]), gatesOk_neg _ _ (by omega)] at hq
    cases hq
  obtain ⟨G, rfl⟩ := Int.eq_ofNat_of_zero_le hG
  rw [eval_call cGatesOk (vs := [.int n, ints lit, .int G]) (by ev [E, cnfValue]), gatesOk_run] at hq
  have hg := Value.bool.inj (Option.some.inj hq)
  have hl := (gatesOkB_facts hg).1
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨-, rfl⟩ := require_some h1
  obtain ⟨hq, rfl⟩ := require_some h
  rw [eval_call cForcingOk (vs := [cnfValue n cs, ints lit, cls forcing, ints order, ints place]) (by ev [E]), forcingOk_run hc] at hq
  have hf := Value.bool.inj (Option.some.inj hq)
  refine (horn_iff hH).mpr ⟨⟨n, cs, S, O, lit, G, forcing, order, place, List.replicate (n + 1) 0, 0, 0, List.replicate (n + 1) 0,
    List.replicate (n + 1) 1, startNodes, [], [⟨0, 0, 0⟩], ⟨[startNodes], [0], 2, 0⟩, ⟨[], [], 0, 0⟩⟩, ?_, ?_⟩
  · have hn : nodesOkB n lit startNodes 0 = true := by
      simp only [nodesOkB, startNodes, List.all_eq_true, List.mem_range]
      intro x hx
      have : x = 0 ∨ x = 1 := by simp at hx; omega
      rcases this with rfl | rfl <;> simp [nodeOkB, rget]
    refine ⟨show Pieces.fit ⟨[startNodes], [0], 2, 0⟩ = true by decide, show Pieces.fit (⟨[], [], 0, 0⟩ : Pieces RFact) = true by decide,
      by simp [Pieces.all, startNodes], rfl, hc, hSO, hg, hf, hn, by simp [factsOkB], ?_, ?_⟩
    · simp only [gateShapedB, funcB, partB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
        List.length_replicate, hl, startNodes, List.length_cons, List.length_nil]
      refine ⟨⟨by simp, fun v hv => ?_⟩, fun p hp => ?_⟩
      · have hv' : v < n + 1 := by simpa using hv
        simp [iget_replicate hv']
      · have : p = 0 := by simp at hp; omega
        subst this; simp [pget]
    · refine hornedB_iff.mpr fun r hr => ?_
      have e := start_ev (ofRow r)
      refine ⟨fun _ => e.1, fun _ v hv _ _ => ?_, fun _ v hv h0 => ?_, fun _ v hv => ?_, fun _ p hp => ?_, fun p hp _ _ => ?_⟩
      · simp only at hv ⊢; rw [iget_replicate (by omega)]; exact e.2
      · simp only at hv h0; rw [iget_replicate (by simpa using hv)] at h0; exact absurd rfl h0
      · simp only at hv ⊢; rw [Nat.zero_testBit]; exact iget_replicate (by omega)
      · have : p = 0 := by simp at hp; omega
        subst this; simpa [pget] using e.1
      · have : p = 0 := by simp at hp; omega
        subst this; simpa [pget] using settledB_zero cs 0 _
  · refine Option.some.inj (hr.symm.trans ?_)
    ev [E, horn.hornStart, hornV, get5, get6, get7, get8, get9, get10, get11, get12, get13, get14, get15, len_ints, hl, fill_ints, fill_ints',
      startNodes, nodesV, nodeV, factsV, partsV, partV]
    exact ⟨rfl, rfl⟩

end Cert.Horn
