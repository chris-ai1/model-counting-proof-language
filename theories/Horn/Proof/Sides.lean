import Horn.Proof.Parts
/-
`sides`: a clause as three nodes.
-/
namespace Cert.Horn
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Diagrams

set_option linter.unusedSimpArgs false

/-- The least assignment of a Horn. -/
abbrev HornD.least (H : HornD) (σ : Assignment) : Assignment := (toGates H.cs H.lit H.forcing H.order H.place).least σ

abbrev HornD.E (H : HornD) (σ : Assignment) (x : Int) : Bool := ev (nds H.ds) σ x.toNat

/-- What the sides of the literals in `pre` say. -/
structure SidesInv (H : HornD) (skip : Int) (pre : List Int) (b lo up hd : Int) (f : Bool) : Prop where
  b0 : 0 ≤ b
  b1 : b < H.ds.length
  lo0 : 0 ≤ lo
  lo1 : lo < H.ds.length
  up0 : 0 ≤ up
  up1 : up < H.ds.length
  hd0 : 0 ≤ hd
  found : f = true → skip ∈ pre
  heads : hd = 0 → ∀ l ∈ pre, l ≠ skip → iget H.lit l.natAbs ≠ l
  body : ∀ r ∈ table H.n, ev (nds H.ds) (ofRow r) H.out = false →
    (H.E (ofRow r) b = true ↔ ∀ l ∈ pre, l ≠ skip → iget H.lit l.natAbs ≠ l → Cnf.lit (H.least (ofRow r)) l = false)
  lo : ∀ r ∈ table H.n, ev (nds H.ds) (ofRow r) H.out = false → H.E (ofRow r) lo = true →
    ∃ l ∈ pre, l ≠ skip ∧ iget H.lit l.natAbs = l ∧ Cnf.lit (H.least (ofRow r)) l = true
  up : ∀ r ∈ table H.n, cnf (ofRow r) H.cs = true →
    (∃ l ∈ pre, l ≠ skip ∧ iget H.lit l.natAbs = l ∧ Cnf.lit (ofRow r) l = true) → H.E (ofRow r) up = true

theorem SidesInv.start (H : HornD) (ok : H.Ok) (skip : Int) : SidesInv H skip [] 1 0 0 0 false := by
  have h2 := (gateShapedB_facts ok.shape).2.2.2.2.1
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun h => (by cases h), fun _ l hl => (by cases hl),
    fun r _ _ => ?_, fun r _ _ h => ?_, fun r _ _ ⟨l, hl, _⟩ => (by cases hl)⟩
  · simp only [HornD.E, Int.toNat_one, ok.ev_one]; simp
  · simp only [HornD.E, Int.toNat_zero, ok.ev_zero] at h; cases h

theorem SidesInv.skip {H : HornD} {skip : Int} {pre : List Int} {b lo up hd : Int} {f : Bool} (h : SidesInv H skip pre b lo up hd f) :
    SidesInv H skip (pre ++ [skip]) b lo up hd true := by
  refine ⟨h.b0, h.b1, h.lo0, h.lo1, h.up0, h.up1, h.hd0, fun _ => (by simp), fun e l hl hs => ?_, fun r hr ho => ?_,
    fun r hr ho hlo => ?_, fun r hr hm ⟨l, hl, hs, hh, ht⟩ => ?_⟩
  · rw [List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | rfl
    · exact h.heads e l hl hs
    · exact absurd rfl hs
  · rw [h.body r hr ho]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · intro a l hl hs; rcases hl with hl | rfl
      · exact a l hl hs
      · exact absurd rfl hs
    · intro a l hl; exact a l (.inl hl)
  · obtain ⟨l, hl, a⟩ := h.lo r hr ho hlo; exact ⟨l, List.mem_append_left _ hl, a⟩
  · rw [List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | rfl
    · exact h.up r hr hm ⟨l, hl, hs, hh, ht⟩
    · exact absurd rfl hs

/-- A head: its function joins `lo`, and its upper function joins `up`. -/
theorem SidesInv.head {H : HornD} (ok : H.Ok) {skip : Int} {pre : List Int} {b lo up hd : Int} {f : Bool}
    (h : SidesInv H skip pre b lo up hd f) {l : Int} (hl0 : l ≠ 0) (hln : l.natAbs ≤ H.n) (hs : l ≠ skip)
    (hh : iget H.lit l.natAbs = l) {lo' up' : Int} (hlo : Is H.ds false lo (iget H.func l.natAbs) lo')
    (hup : Is H.ds false up (iget H.up l.natAbs) up') : SidesInv H skip (pre ++ [l]) b lo' up' (hd + 1) f := by
  obtain ⟨hl, -, -⟩ := gatesOkB_facts ok.gates
  obtain ⟨-, -, -, -, -, -, hv, -⟩ := gateShapedB_facts ok.shape
  refine ⟨h.b0, h.b1, hlo.2.2.2.2.1, hlo.2.2.2.2.2.1, hup.2.2.2.2.1, hup.2.2.2.2.2.1, (by have := h.hd0; omega),
    fun e => List.mem_append_left _ (h.found e), fun e => (by have := h.hd0; omega), fun r hr ho => ?_, fun r hr ho hlo' => ?_,
    fun r hr hm ⟨l', hl', hs', hh', ht'⟩ => ?_⟩
  · rw [h.body r hr ho]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · intro a l' hl' hs' hh'; rcases hl' with hl' | rfl
      · exact a l' hl' hs' hh'
      · exact absurd hh hh'
    · intro a l' hl'; exact a l' (.inl hl')
  · have e := hlo.2.2.2.2.2.2 (ofRow r)
    simp only [HornD.E, op, Bool.false_eq_true, ite_false] at e hlo'
    rw [e, Bool.or_eq_true] at hlo'
    rcases hlo' with a | a
    · obtain ⟨l', hl', b'⟩ := h.lo r hr ho a; exact ⟨l', List.mem_append_left _ hl', b'⟩
    · have d := (hornedB_iff.mp ok.horned r hr).defined ho l.natAbs (by omega)
      split at d
      · rw [d, hh] at a; exact ⟨l, by simp, hs, hh, a⟩
      · rw [d] at a; simp [ok.ev_zero] at a
  · have e := hup.2.2.2.2.2.2 (ofRow r)
    simp only [HornD.E, op, Bool.false_eq_true, ite_false] at e ⊢
    rw [e, Bool.or_eq_true]
    rw [List.mem_append, List.mem_singleton] at hl'
    rcases hl' with hl' | rfl
    · exact .inl (h.up r hr hm ⟨l', hl', hs', hh', ht'⟩)
    · exact .inr ((hornedB_iff.mp ok.horned r hr).model_up hm l'.natAbs (by omega) (by rw [hh]; exact hl0) (by rw [hh]; exact ht'))

/-- Another literal: its node, true where it is false in the least assignment, joins the body. -/
theorem SidesInv.other {H : HornD} {skip : Int} {pre : List Int} {b lo up hd : Int} {f : Bool}
    (h : SidesInv H skip pre b lo up hd f) {l : Int} (hs : l ≠ skip) (hh : iget H.lit l.natAbs ≠ l) {x b' : Int}
    (hx : ∀ r ∈ table H.n, ev (nds H.ds) (ofRow r) H.out = false → H.E (ofRow r) x = !Cnf.lit (H.least (ofRow r)) l)
    (hb : Is H.ds true b x b') : SidesInv H skip (pre ++ [l]) b' lo up hd f := by
  refine ⟨hb.2.2.2.2.1, hb.2.2.2.2.2.1, h.lo0, h.lo1, h.up0, h.up1, h.hd0, fun e => List.mem_append_left _ (h.found e),
    fun e l' hl' hs' => ?_, fun r hr ho => ?_, fun r hr ho hlo => ?_, fun r hr hm ⟨l', hl', hs', hh', ht'⟩ => ?_⟩
  · rw [List.mem_append, List.mem_singleton] at hl'
    rcases hl' with hl' | rfl
    · exact h.heads e l' hl' hs'
    · exact hh
  · have e := hb.2.2.2.2.2.2 (ofRow r)
    simp only [HornD.E, op, ite_true] at e ⊢
    rw [e, Bool.and_eq_true]
    have hb' := h.body r hr ho
    simp only [HornD.E] at hb'
    rw [hb']
    have hx' := hx r hr ho
    simp only [HornD.E] at hx'
    rw [hx']
    simp only [List.mem_append, List.mem_singleton, Bool.not_eq_true']
    constructor
    · rintro ⟨a, c⟩ l' hl' hs' hh'
      rcases hl' with hl' | rfl
      · exact a l' hl' hs' hh'
      · exact c
    · intro a; exact ⟨fun l' hl' => a l' (.inl hl'), a l (.inr rfl) hs hh⟩
  · obtain ⟨l', hl', c⟩ := h.lo r hr ho hlo; exact ⟨l', List.mem_append_left _ hl', c⟩
  · rw [List.mem_append, List.mem_singleton] at hl'
    rcases hl' with hl' | rfl
    · exact h.up r hr hm ⟨l', hl', hs', hh', ht'⟩
    · exact absurd hh' hh

/-! The node of a literal that is no head -/

theorem HornD.Ok.other_gate {H : HornD} (ok : H.Ok) {l : Int} (hl0 : l ≠ 0) (hln : l.natAbs ≤ H.n) (hz : iget H.lit l.natAbs ≠ 0)
    (hh : iget H.lit l.natAbs ≠ l) (hk : H.K.testBit l.natAbs = true) :
    ∀ r ∈ table H.n, ev (nds H.ds) (ofRow r) H.out = false → H.E (ofRow r) (iget H.func l.natAbs) = !Cnf.lit (H.least (ofRow r)) l := by
  obtain ⟨hl, -, hlv⟩ := gatesOkB_facts ok.gates
  intro r hr ho
  have d := (hornedB_iff.mp ok.horned r hr).defined ho l.natAbs (by omega)
  rw [hk] at d
  simp only [ite_true] at d
  have hneg : iget H.lit l.natAbs = -l := by rcases (hlv l.natAbs hln).1 with e | e | e <;> omega
  simp only [HornD.E, HornD.least]
  rw [d, hneg, lit_neg hl0]

theorem HornD.Ok.other_fixed {H : HornD} (ok : H.Ok) {l : Int} (hl0 : l ≠ 0) (hln : l.natAbs ≤ H.n) (hz : iget H.lit l.natAbs = 0)
    (hf : iget H.fix l.natAbs ≠ 0) :
    ∀ r ∈ table H.n, ev (nds H.ds) (ofRow r) H.out = false →
      H.E (ofRow r) (if iget H.fix l.natAbs = l then 0 else 1) = !Cnf.lit (H.least (ofRow r)) l := by
  obtain ⟨-, hfx, -, -, -, -, hv, -⟩ := gateShapedB_facts ok.shape
  intro r hr ho
  have t := (hornedB_iff.mp ok.horned r hr).fixed ho l.natAbs (by omega) hf
  rw [HornD.least, ok.free _ hz]
  have hform := (hv l.natAbs hln).2.2.2.2
  split
  · rename_i e; rw [e] at t; simp [HornD.E, ok.ev_zero, t]
  · rename_i e
    have e' : iget H.fix l.natAbs = -l := by omega
    rw [e', lit_neg hl0] at t
    simp only [HornD.E, Int.toNat_one, ok.ev_one]
    revert t; cases Cnf.lit (ofRow r) l <;> simp

theorem HornD.Ok.other_node {H : HornD} (ok : H.Ok) {l : Int} (hl0 : l ≠ 0) (hz : iget H.lit l.natAbs = 0) {X : Nat}
    (hX : X < H.ds.length) (hv : (rget H.ds X).1 = (l.natAbs : Int))
    (hlh : (l < 0 ∧ (rget H.ds X).2.1 = 0 ∧ (rget H.ds X).2.2 = 1) ∨ (0 < l ∧ (rget H.ds X).2.1 = 1 ∧ (rget H.ds X).2.2 = 0)) :
    ∀ r ∈ table H.n, ev (nds H.ds) (ofRow r) H.out = false → H.E (ofRow r) X = !Cnf.lit (H.least (ofRow r)) l := by
  intro r _ _
  simp only [HornD.E, HornD.least, Int.toNat_natCast]
  rw [ok.free _ hz, ev_litnode ok.shaped hX hv hl0 hlh]

/-! `sides` runs -/

theorem take_succ_eq {c : List Int} {k : Nat} (h : k < c.length) : c.take (k + 1) = c.take k ++ [c[k]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl

def sidesV (b lo up hd : Int) (f : Bool) : Value := .list #[.int b, .int lo, .int up, .int hd, .bool f]

theorem sides_some {H : HornD} (ok : H.Ok) {c : List Int} (hsc : Scope H.n c) {skip : Int} {atoms ws : List Int} {res : Value}
    (h : horn.sides.call [hornV H, ints c, .int skip, ints atoms, ints ws] = some res) :
    ∃ b lo up hd f, res = sidesV b lo up hd f ∧ SidesInv H skip c b lo up hd f := by
  have c9 : horn.sides.calls[9]? = some components.has.call := rfl
  have c84 : horn.sides.calls[84]? = some horn.look.call := rfl
  obtain ⟨hl, -, hlv⟩ := gatesOkB_facts ok.gates
  obtain ⟨-, hfx, hfn, hup, h2, hout, hv, -⟩ := gateShapedB_facts ok.shape
  let E (b lo up hd : Int) (f : Bool) (w : Int) (a b' c' d e : Value) : Env :=
    [hornV H, ints c, .int skip, ints atoms, ints ws, .int b, .int lo, .int up, .int hd, .bool f, .int w, a, b', c', d, e]
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  obtain rfl : x = .int 1 := Option.some.inj (hx.symm.trans (by ev []))
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  obtain rfl : x = .int 0 := Option.some.inj (hx.symm.trans (by ev []))
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  obtain rfl : x = .int 0 := Option.some.inj (hx.symm.trans (by ev []))
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  obtain rfl : x = .int 0 := Option.some.inj (hx.symm.trans (by ev []))
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  obtain rfl : x = .bool false := Option.some.inj (hx.symm.trans (by ev []))
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨x, hx, rfl⟩ := set_some h1
  obtain rfl : x = .int 0 := Option.some.inj (hx.symm.trans (by ev []))
  have eE : (((((([hornV H, ints c, .int skip, ints atoms, ints ws] ++ List.replicate horn.sides.locals (Value.int 0)).set 5 (.int 1)).set 6
      (.int 0)).set 7 (.int 0)).set 8 (.int 0)).set 9 (.bool false)).set 10 (.int 0) =
      E 1 0 0 0 false 0 (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) := by
    simp [E, horn.sides, List.replicate]
  rw [eE] at h
  let I (k : Nat) (e : Env) : Prop := ∃ b lo up hd f w a b' c' d e', e = E b lo up hd f w a b' c' d e' ∧ SidesInv H skip (c.take k) b lo up hd f
  have hI := loop_inv (n := c.length) I h (by ev [E]) ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, by simpa using SidesInv.start H ok skip⟩ (by
    rintro k e e' hk ⟨b, lo, up, hd, f, w, a, b', c', d, e'', rfl, inv⟩ h
    have hlc : c[k] ∈ c := List.getElem_mem hk
    obtain ⟨hl0, hln⟩ := hsc _ hlc
    show ∃ b lo up hd f w x1 x2 x3 x4 x5, e' = E b lo up hd f w x1 x2 x3 x4 x5 ∧ SidesInv H skip (c.take (k + 1)) b lo up hd f
    rw [take_succ_eq hk]
    have gk := get_ints hk
    generalize c[k] = l at hl0 hln gk hlc
    have hY : l.natAbs < H.lit.length := by omega
    obtain ⟨e1, h1, h⟩ := seq_some h
    obtain ⟨x, hx, rfl⟩ := set_some h1
    obtain rfl : x = .int l := Option.some.inj (hx.symm.trans (by ev [E, gk]))
    obtain ⟨e1, h1, h⟩ := seq_some h
    obtain ⟨x, hx, rfl⟩ := set_some h1
    obtain rfl : x = .int l := Option.some.inj (hx.symm.trans (by ev [E]))
    obtain ⟨e1, h1, h⟩ := seq_some h
    have := abs_at (src := 12) (dst := 13) (l := l) (by omega) (by simp [E]) (by simp [E]) h1
    subst this
    have eE : ((((E b lo up hd f w a b' c' d e'').set 11 (.int k)).set 12 (.int l)).set 13 (.int l.natAbs)) =
        E b lo up hd f w (.int k) (.int l) (.int l.natAbs) d e'' := by simp [E]
    rw [eE] at h
    rcases ite_some h with ⟨hc, h⟩ | ⟨hc, h⟩
    · have e : l = skip := by ev_at hc [E]; exact hc
      subst e
      obtain ⟨x, hx, rfl⟩ := set_some h
      obtain rfl : x = .bool true := Option.some.inj (hx.symm.trans (by ev []))
      exact ⟨b, lo, up, hd, true, w, .int k, .int l, .int l.natAbs, d, e'', by simp [E], inv.skip⟩
    · have hs : l ≠ skip := by ev_at hc [E]; exact hc
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨-, rfl⟩ := require_some h1
      rcases ite_some h with ⟨hc, h⟩ | ⟨hc, h⟩
      · have hh : iget H.lit l.natAbs = l := by ev_at hc [E, hornV, get_ints' hY]; exact hc
        obtain ⟨e1, h1, h⟩ := seq_some h
        obtain ⟨x, hx, rfl⟩ := set_some h1
        obtain rfl : x = .int (hd + 1) := Option.some.inj (hx.symm.trans (by ev [E]))
        obtain ⟨e1, h1, h⟩ := seq_some h
        obtain ⟨x, hx, rfl⟩ := set_some h1
        have hfY : l.natAbs < H.func.length := by omega
        have hw : 0 ≤ w ∧ w < ws.length := by
          apply Classical.byContradiction; intro hw
          ev_at hx [E, hornV, get11, get14, get_ints_none hw]
        obtain ⟨lo', rfl, hlo⟩ := look_eval c84 ok.good (w := iget ws w.toNat) (both := false) (a := lo) (b := iget H.func l.natAbs) hx
          (by ev [E, hornV, get11, get14, get_int_ints hw.1 hw.2, get_ints' hfY])
        obtain ⟨e1, h1, h⟩ := seq_some h
        obtain ⟨x, hx, rfl⟩ := set_some h1
        have huY : l.natAbs < H.up.length := by omega
        have hw1 : 0 ≤ w + 1 ∧ w + 1 < ws.length := by
          apply Classical.byContradiction; intro hw1
          ev_at hx [E, hornV, get12, get14, get_ints_none hw1]
        obtain ⟨up', rfl, hup'⟩ := look_eval c84 ok.good (w := iget ws (w + 1).toNat) (both := false) (a := up) (b := iget H.up l.natAbs) hx
          (by ev [E, hornV, get12, get14, get_int_ints hw1.1 hw1.2, get_ints' huY])
        obtain ⟨x, hx, rfl⟩ := set_some h
        obtain rfl : x = .int (w + 2) := Option.some.inj (hx.symm.trans (by ev [E]))
        exact ⟨b, lo', up', hd + 1, f, w + 2, .int k, .int l, .int l.natAbs, d, e'', by simp [E], inv.head ok hl0 hln hs hh hlo hup'⟩
      · have hh : iget H.lit l.natAbs ≠ l := by ev_at hc [E, hornV, get_ints' hY]; exact hc
        have hfY : l.natAbs < H.func.length := by omega
        have hxY : l.natAbs < H.fix.length := by omega
        obtain ⟨e1, h1, h⟩ := seq_some h
        obtain ⟨x, hx, rfl⟩ := set_some h1
        obtain rfl : x = .int (iget H.func l.natAbs) := Option.some.inj (hx.symm.trans (by ev [E, hornV, get11, get_ints' hfY]))
        obtain ⟨e1, h1, h⟩ := seq_some h
        -- the node of the literal
        have key : ∃ (X : Int) (a' : Value), e1 = E b lo up hd f w (.int k) (.int l) (.int l.natAbs) (.int X) a' ∧
            0 ≤ X ∧ X < H.ds.length ∧
            ∀ r ∈ table H.n, ev (nds H.ds) (ofRow r) H.out = false → H.E (ofRow r) X = !Cnf.lit (H.least (ofRow r)) l := by
          have hF := hv l.natAbs hln
          rcases ite_some h1 with ⟨hc, h1⟩ | ⟨hc, h1⟩
          · have hz : iget H.lit l.natAbs = 0 := by ev_at hc [E, hornV, get_ints' hY]; exact hc
            rcases ite_some h1 with ⟨hc2, h1⟩ | ⟨hc2, h1⟩
            · have hf0 : iget H.fix l.natAbs = 0 := by ev_at hc2 [E, hornV, get8, get_ints' hxY]; exact hc2
              obtain ⟨e2, h3, h1⟩ := seq_some h1
              obtain ⟨x, hx, rfl⟩ := set_some h3
              have ha : k < atoms.length := by
                apply Classical.byContradiction; intro ha
                ev_at hx [E, get_ints_none (show ¬ (0 ≤ (k : Int) ∧ (k : Int) < atoms.length) by omega)]
              obtain rfl : x = .int (iget atoms k) := Option.some.inj (hx.symm.trans (by ev [E, get_ints' ha]))
              obtain ⟨e2, h3, h1⟩ := seq_some h1
              obtain ⟨x, hx, rfl⟩ := set_some h3
              have hX : 0 ≤ iget atoms k ∧ iget atoms k < H.ds.length := by
                apply Classical.byContradiction; intro hX
                ev_at hx [E, hornV, get13, get_nodes_none hX]
              obtain ⟨X, eX⟩ := Int.eq_ofNat_of_zero_le hX.1
              have hX' : X < H.ds.length := by omega
              obtain rfl : x = nodeV (rget H.ds X) := Option.some.inj (hx.symm.trans (by ev [E, hornV, get13, eX, get_nodes' hX']))
              obtain ⟨hq, rfl⟩ := require_some h1
              have hnode : (rget H.ds X).1 = (l.natAbs : Int) ∧ ((l < 0 ∧ (rget H.ds X).2.1 = 0 ∧ (rget H.ds X).2.2 = 1) ∨
                  (0 < l ∧ (rget H.ds X).2.1 = 1 ∧ (rget H.ds X).2.2 = 0)) := by
                ev_at hq [E, nodeV]; simpa only [and_assoc] using hq
              refine ⟨X, nodeV (rget H.ds X), by simp [E, eX], by omega, by omega, ?_⟩
              have := ok.other_node hl0 hz hX' hnode.1 hnode.2
              simpa using this
            · have hf0 : iget H.fix l.natAbs ≠ 0 := by ev_at hc2 [E, hornV, get8, get_ints' hxY]; exact hc2
              rcases ite_some h1 with ⟨hc3, h1⟩ | ⟨hc3, h1⟩
              · have hfl : iget H.fix l.natAbs = l := by ev_at hc3 [E, hornV, get8, get_ints' hxY]; exact hc3
                obtain ⟨x, hx, rfl⟩ := set_some h1
                obtain rfl : x = .int 0 := Option.some.inj (hx.symm.trans (by ev []))
                refine ⟨0, e'', by simp [E], by omega, by omega, ?_⟩
                have := ok.other_fixed hl0 hln hz hf0
                rw [ifp hfl] at this; exact this
              · have hfl : iget H.fix l.natAbs ≠ l := by ev_at hc3 [E, hornV, get8, get_ints' hxY]; exact hc3
                obtain ⟨x, hx, rfl⟩ := set_some h1
                obtain rfl : x = .int 1 := Option.some.inj (hx.symm.trans (by ev []))
                refine ⟨1, e'', by simp [E], by omega, by omega, ?_⟩
                have := ok.other_fixed hl0 hln hz hf0
                rw [ifn hfl] at this; exact this
          · have hz : iget H.lit l.natAbs ≠ 0 := by ev_at hc [E, hornV, get_ints' hY]; exact hc
            obtain ⟨hq, rfl⟩ := require_some h1
            rw [eval_call c9 (vs := [.int H.K, .int l.natAbs]) (by ev [E, hornV, get10]), has_run] at hq
            have hk : H.K.testBit l.natAbs = true := Value.bool.inj (Option.some.inj hq)
            exact ⟨_, _, rfl, hF.1, hF.2.1, ok.other_gate hl0 hln hz hh hk⟩
        obtain ⟨X, a', rfl, hX0, hX1, hX⟩ := key
        obtain ⟨e1, h1, h⟩ := seq_some h
        obtain ⟨x, hx, rfl⟩ := set_some h1
        have hw : 0 ≤ w ∧ w < ws.length := by
          apply Classical.byContradiction; intro hw
          ev_at hx [E, hornV, get14, get_ints_none hw]
        obtain ⟨b2, rfl, hb2⟩ := look_eval c84 ok.good (w := iget ws w.toNat) (both := true) (a := b) (b := X) hx
          (by ev [E, hornV, get14, get_int_ints hw.1 hw.2])
        obtain ⟨x, hx, rfl⟩ := set_some h
        obtain rfl : x = .int (w + 1) := Option.some.inj (hx.symm.trans (by ev [E]))
        exact ⟨b2, lo, up, hd, f, w + 1, .int k, .int l, .int l.natAbs, .int X, a', by simp [E], inv.other hs hh hX hb2⟩)
  obtain ⟨b, lo, up, hd, f, w, a, b', c', d, e', rfl, inv⟩ := hI
  rw [List.take_length] at inv
  refine ⟨b, lo, up, hd, f, Option.some.inj (hr.symm.trans (by ev [E, horn.sides, sidesV])), inv⟩

end Cert.Horn
