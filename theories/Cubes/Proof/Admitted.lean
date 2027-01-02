import ProofKit.Admit
import Cubes.Proof.Ok
import ProofKit.Import
/-
Every function of `cubes.lib` that returns a type with an invariant keeps the invariants.
-/
namespace Cert.Cubes
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Arjun Cert.Cover

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {C : Calls}

variable (hF : C[components.Implied.invariant.pos]? = some components.Implied.invariant.call) (hA : C[arjun.AtMost.invariant.pos]? = some arjun.AtMost.invariant.call)

set_option maxHeartbeats 1600000 in
include hF hA in
theorem cubes_keeps : Keeps C cubes.cubes cubes.cubes.call := by
  intro args v ha h
  refine (atMost_iff hA).mpr ?_
  match args, ha with
  | [x1, x2, x3, x4, x5], ha =>
  obtain ⟨hx1, hx2, hx3, hx4, ⟨ei, rfl⟩, -⟩ := ha
  obtain ⟨nq, qs, vq, rfl⟩ := problem_ok.mp hx1
  obtain ⟨n0, cs, vs, rfl⟩ := problem_ok.mp hx2
  obtain ⟨fs, rfl⟩ := (fams_ok _).mp hx3
  obtain ⟨N, gs, us, hg, hus, hentU, rfl⟩ := (implied_iff hF).mp hx4
  have cWellFormed : cubes.cubes.calls[cnf.wellFormed.pos]? = some cnf.wellFormed.call := rfl
  have cHas : cubes.cubes.calls[components.has.pos]? = some components.has.call := rfl
  have cSetOf : cubes.cubes.calls[components.setOf.pos]? = some components.setOf.call := rfl
  have cVariable : cubes.cubes.calls[arjun.variable.pos]? = some arjun.variable.call := rfl
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  cases val_of hz (y := cnfValue n0 cs) (by ev [cubes.cubes, problemValue])
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  cases val_of hz (y := .int n0) (by ev [cubes.cubes, cnfValue])
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  obtain ⟨hq, q4⟩ := and_true hq
  obtain ⟨hq, q3⟩ := and_true hq
  obtain ⟨q1, q2⟩ := and_true hq
  rw [eval_call cWellFormed (vs := [cnfValue n0 cs]) (by ev [cubes.cubes]), wellFormed_run] at q1
  obtain ⟨n, rfl, hc⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj q1))
  rw [eval_call cWellFormed (vs := [cnfValue nq qs]) (by ev [cubes.cubes, problemValue]), wellFormed_run] at q2
  obtain ⟨nq, rfl, hqs⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj q2))
  have en : nq = n := by
    have := Value.int.inj (eq_vals q3 (x := .int nq) (y := .int n) (by ev [cubes.cubes, problemValue, cnfValue]) (by ev [cubes.cubes]))
    omega
  subst en
  have ev' := ints_inj (eq_vals q4 (x := ints vq) (y := ints vs) (by ev [cubes.cubes, problemValue]) (by ev [cubes.cubes, problemValue]))
  subst ev'
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  rw [eval_call cSetOf (vs := [.int nq, ints vq]) (by ev [cubes.cubes, problemValue])] at hz
  obtain ⟨hv, rfl⟩ := setOf_some hz
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  cases val_of hz (y := .list (Array.replicate (2 * nq + 1) (.int 0))) (by ev [cubes.cubes, fill_zero])
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  cases val_of hz (y := .int 0) (by ev [])
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  cases val_of hz (y := cls qs) (by ev [cubes.cubes, problemValue, cnfValue])
  obtain ⟨e1, h1, h⟩ := seq_some h
  let S : Nat := setN vq
  let neg (c : List Int) : List Int := c.map (- ·)
  let B : List Value := [problemValue nq qs vq, problemValue nq cs vq, famsV fs, impliedValue N gs us, .int ei, cnfValue nq cs,
    .int nq, .int S]
  let E (a : Array Value) (t : Int) (ask : List (List Int)) (w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 : Value) :
      List Value :=
    B ++ [.list a, .int t, cls ask, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24]
  have hS : Within nq S := within_setN hv
  obtain ⟨a, t, cb, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, rfl, hfresh, hgood⟩ := loop_inv (n := fs.length)
    (fun f e => ∃ (a : Array Value) (t : Int) (cb : List (List Int)) (w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 : Value),
      e = E a t (qs ++ cb.map neg) w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 ∧ Fresh a t ∧ ∀ c ∈ cb, Good cs S c)
    h1 (by ev [cubes.cubes, len_fams])
    ⟨Array.replicate (2 * nq + 1) (.int 0), 0, [], .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0,
      .int 0, .int 0, .int 0, .int 0, by simp [E, B, S, cubes.cubes, impliedValue], fun i x hi => by
        have := (get_fill hi).1
        cases this
        exact Int.le_refl _, fun c hc' => nomatch hc'⟩ (by
      rintro f e e' hf ⟨a, t, cb, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, rfl, hfresh, hgood⟩ h
      rcases hfe : fs[f] with ⟨Bs, pl, Ws⟩
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨z, hz, rfl⟩ := set_some h1
      cases val_of hz (y := famV (Bs, pl, Ws)) (by ev [E, B, get_fams hf, hfe])
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨z, hz, rfl⟩ := set_some h1
      cases val_of hz (y := .int (t + 1)) (by ev [E, B])
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨z, hz, rfl⟩ := set_some h1
      cases val_of hz (y := .int (t + 1)) (by ev [E, B])
      let EF (a : Array Value) (t' : Int) (ask : List (List Int)) (w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 : Value) : List Value :=
        E a t' ask (.int f) (famV (Bs, pl, Ws)) (.int (t + 1)) w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24
      -- the base
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨a, w14, w15, rfl, hmB, hfr, hhid⟩ := loop_inv (n := Bs.length)
        (fun k e => ∃ (a : Array Value) (w14 w15 : Value),
          e = EF a (t + 1) (qs ++ cb.map neg) w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 ∧
          Marked a nq (t + 1) (Bs.take k) ∧ Fresh a (t + 1) ∧ ∀ l ∈ Bs.take k, S.testBit l.natAbs = false ∧ (l ≠ 0 → -l ∉ Bs.take k))
        h1 (by ev [E, B, fam0, len_ints])
        ⟨a, w14, w15, by simp [EF, E, B], Marked.new hfresh (by omega), hfresh.mono (by omega), fun l hl => by simp at hl⟩ (by
          rintro k e e' hk ⟨a, w14, w15, rfl, hm, hfr, hhid⟩ h
          obtain ⟨e1, h1, h⟩ := seq_some h
          obtain ⟨z, hz, rfl⟩ := set_some h1
          cases val_of hz (y := .int Bs[k]) (by ev [EF, E, B, fam0, get_ints hk])
          obtain ⟨e1, h1, h⟩ := seq_some h
          obtain ⟨hq, rfl⟩ := require_some h1
          obtain ⟨q1, q2⟩ := and_true hq
          have q1 := not_true q1
          have q2 := not_true q2
          have l1 : S.testBit Bs[k].natAbs = false :=
            Value.bool.inj (val_of q1 (has_eval cHas (a := .var 7) (V := S) (i := Bs[k].natAbs) (by ev [EF, E, B])
              (variable_eval cVariable (by ev [EF, E, B]))))
          have l2 := mark_ne q2 (a := a) (i := nq + -1 * Bs[k]) (s := t + 1) (by ev [EF, E, B]) (by ev [EF, E, B]) (by ev [EF, E, B])
          obtain ⟨v, j, b, hv', hj, hp, rfl⟩ := put_some h (a := a) (by simp [EF, E, B])
          cases val_of hv' (y := .int (t + 1)) (by ev [EF, E, B])
          cases val_of hj (y := .int (nq + Bs[k])) (by ev [EF, E, B])
          have hno : -Bs[k] ∉ Bs.take k := fun hm' => l2 (by
            have := hm.2 _ hm'
            rwa [show (nq : Int) + -Bs[k] = nq + -1 * Bs[k] by omega] at this)
          rw [List.take_succ_eq_append_getElem hk]
          refine ⟨b, .int k, .int Bs[k], by simp [EF, E, B], hm.add hp, hfr.put hp (Int.le_refl _), fun l hl => ?_⟩
          rcases List.mem_append.mp hl with hl | hl
          · refine ⟨(hhid l hl).1, fun h0 hm' => ?_⟩
            rcases List.mem_append.mp hm' with hm' | hm'
            · exact (hhid l hl).2 h0 hm'
            · rw [List.mem_singleton] at hm'
              have : -Bs[k] = l := by omega
              exact hno (this ▸ hl)
          · rw [List.mem_singleton] at hl
            subst hl
            refine ⟨l1, fun h0 hm' => ?_⟩
            rcases List.mem_append.mp hm' with hm' | hm'
            · exact hno hm'
            · rw [List.mem_singleton] at hm'
              omega)
      rw [List.take_length] at hmB hhid
      -- the clauses that it leaves open
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨z, hz, rfl⟩ := set_some h1
      cases val_of hz (y := ints []) (by ev [ints])
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨os, w17, rfl, hopen⟩ := loop_inv (n := cs.length)
        (fun i e => ∃ (os : List Int) (w17 : Value),
          e = EF a (t + 1) (qs ++ cb.map neg) w14 w15 (ints os) w17 w18 w19 w20 w21 w22 w23 w24 ∧
          ∀ i' (hi' : i' < cs.length), i' < i → (i' : Int) ∈ os ∨ ∃ l ∈ cs[i'], l ∈ Bs)
        h1 (by ev [EF, E, B, cnfValue, len_cls])
        ⟨[], w17, by simp [EF, E, B], fun i' _ h => absurd h (Nat.not_lt_zero i')⟩ (by
          rintro i e e' hi ⟨os, w17, rfl, hopen⟩ h
          rcases ite_some h with ⟨hc', h⟩ | ⟨hc', h⟩
          · obtain ⟨z, hz, rfl⟩ := set_some h
            cases val_of hz (y := ints (os ++ [(i : Int)])) (by ev [EF, E, B, push_ints])
            refine ⟨os ++ [(i : Int)], .int i, by simp [EF, E, B], fun i' hi' hlt => ?_⟩
            by_cases e : i' = i
            · subst e; exact .inl (by simp)
            · rcases hopen i' hi' (by omega) with h' | h'
              · exact .inl (List.mem_append_left _ h')
              · exact .inr h'
          · obtain ⟨hq, rfl⟩ := require_some h
            obtain ⟨z, h1, h2⟩ := eq_true hq
            cases val_of h2 (y := .int (t + 1)) (by ev [EF, E, B])
            obtain ⟨p, q, hp, hq', hg'⟩ := op2_some h1
            cases val_of hp (y := .list a) (by ev [EF, E, B])
            obtain ⟨p1, q1, hp1, hq1, hadd⟩ := op2_some hq'
            cases val_of hp1 (y := .int nq) (by ev [EF, E, B])
            obtain ⟨p2, q2, hp2, hq2, hg2⟩ := op2_some hq1
            cases val_of hp2 (y := ints cs[i]) (by ev [EF, E, B, cnfValue, get_cls hi])
            obtain ⟨l, hl, rfl⟩ := get_int_some hg2
            rw [op_add] at hadd
            cases hadd
            rw [op_get] at hg'
            have := hmB.1 _ hg'
            rw [show (nq : Int) + l - nq = l by omega] at this
            refine ⟨os, .int i, by simp [EF, E, B], fun i' hi' hlt => ?_⟩
            by_cases e : i' = i
            · subst e; exact .inr ⟨l, hl, this⟩
            · exact hopen i' hi' (by omega))
      -- the witnesses
      obtain ⟨a, t', w14, w15, w18, w19, w20, w21, w22, w23, w24, rfl, hmB, hfr, hst, hgoodW⟩ := loop_inv (n := Ws.length)
        (fun j e => ∃ (a : Array Value) (t' : Int) (w14 w15 w18 w19 w20 w21 w22 w23 w24 : Value),
          e = EF a t' (qs ++ cb.map neg ++ ((Ws.take j).map (·.1)).map neg) w14 w15 (ints os) w17 w18 w19 w20 w21 w22 w23 w24 ∧
          Marked a nq (t + 1) Bs ∧ Fresh a t' ∧ t + 1 ≤ t' ∧ ∀ w ∈ Ws.take j, Good cs S w.1)
        h (by ev [EF, E, B, fam2, len_wits])
        ⟨a, t + 1, w14, w15, w18, w19, w20, w21, w22, w23, w24, by simp [EF, E, B], hmB, hfr, Int.le_refl _, fun w hw => by simp at hw⟩ (by
          rintro j e e' hj ⟨a, t', w14, w15, w18, w19, w20, w21, w22, w23, w24, rfl, hmB, hfr, hst, hgoodW⟩ h
          rcases hwe : Ws[j] with ⟨Cs, Es⟩
          obtain ⟨e1, h1, h⟩ := seq_some h
          obtain ⟨z, hz, rfl⟩ := set_some h1
          cases val_of hz (y := witV (Cs, Es)) (by ev [EF, E, B, fam2, get_wits hj, hwe])
          obtain ⟨e1, h1, h⟩ := seq_some h
          obtain ⟨z, hz, rfl⟩ := set_some h1
          cases val_of hz (y := .int (t' + 1)) (by ev [EF, E, B])
          obtain ⟨e1, h1, h⟩ := seq_some h
          obtain ⟨z, hz, rfl⟩ := set_some h1
          cases val_of hz (y := ints []) (by ev [ints])
          let ask : List (List Int) := qs ++ cb.map neg ++ ((Ws.take j).map (·.1)).map neg
          let EW (a : Array Value) (ask' : List (List Int)) (w14 w15 w20 w21 w22 w23 w24 : Value) : List Value :=
            EF a (t' + 1) ask' w14 w15 (ints os) w17 (.int j) (witV (Cs, Es)) w20 w21 w22 w23 w24
          -- its cube
          obtain ⟨e1, h1, h⟩ := seq_some h
          obtain ⟨a, w14, w15, rfl, hmC, hmB, hfr, hshown⟩ := loop_inv (n := Cs.length)
            (fun k e => ∃ (a : Array Value) (w14 w15 : Value),
              e = EW a ask w14 w15 (ints ((Cs.take k).map (- ·))) w21 w22 w23 w24 ∧
              Marked a nq (t' + 1) (Cs.take k) ∧ Marked a nq (t + 1) Bs ∧ Fresh a (t' + 1) ∧ ∀ l ∈ Cs.take k, S.testBit l.natAbs = true)
            h1 (by ev [EF, E, B, wit0, len_ints])
            ⟨a, w14, w15, by simp [EW, EF, E, B, ask, ints], Marked.new hfr (by omega), hmB, hfr.mono (by omega), fun l hl => by simp at hl⟩ (by
              rintro k e e' hk ⟨a, w14, w15, rfl, hmC, hmB, hfr, hshown⟩ h
              obtain ⟨e1, h1, h⟩ := seq_some h
              obtain ⟨z, hz, rfl⟩ := set_some h1
              cases val_of hz (y := .int Cs[k]) (by ev [EW, EF, E, B, wit0, get_ints hk])
              obtain ⟨e1, h1, h⟩ := seq_some h
              obtain ⟨hq, rfl⟩ := require_some h1
              have l1 : S.testBit Cs[k].natAbs = true :=
                Value.bool.inj (val_of hq (has_eval cHas (a := .var 7) (V := S) (i := Cs[k].natAbs) (by ev [EW, EF, E, B])
                  (variable_eval cVariable (by ev [EW, EF, E, B]))))
              obtain ⟨e1, h1, h⟩ := seq_some h
              obtain ⟨v, i, b, hv', hi, hp, rfl⟩ := put_some h1 (a := a) (by simp [EW, EF, E, B])
              cases val_of hv' (y := .int (t' + 1)) (by ev [EW, EF, E, B])
              cases val_of hi (y := .int (nq + Cs[k])) (by ev [EW, EF, E, B])
              obtain ⟨z, hz, rfl⟩ := set_some h
              cases val_of hz (y := ints ((Cs.take k).map (- ·) ++ [-Cs[k]])) (by ev [EW, EF, E, B, push_ints])
              have hnb : Cs[k] ∉ Bs := fun hm' => by
                have := (hhid _ hm').1
                rw [l1] at this
                cases this
              have hts : List.take k (Cs.map (- ·)) ++ [-Cs[k]] = List.take (k + 1) (Cs.map (- ·)) := by
                rw [List.take_succ_eq_append_getElem (by simpa using hk)]
                simp
              rw [List.take_succ_eq_append_getElem hk]
              refine ⟨b, .int k, .int Cs[k], by simp [EW, EF, E, B, hts], hmC.add hp, hmB.keep hp (by omega) hnb, hfr.put hp (Int.le_refl _),
                fun l hl => ?_⟩
              rcases List.mem_append.mp hl with hl | hl
              · exact hshown l hl
              · rw [List.mem_singleton] at hl
                subst hl
                exact l1)
          rw [List.take_length] at hmC hshown
          obtain ⟨e1, h1, h⟩ := seq_some h
          obtain ⟨z, hz, rfl⟩ := set_some h1
          cases val_of hz (y := cls (ask ++ [Cs.map (- ·)])) (by ev [EW, EF, E, B, push_cls])
          -- what it sets
          obtain ⟨e1, h1, h⟩ := seq_some h
          obtain ⟨a, w14, w15, rfl, hmC, hmB, hfr, hE⟩ := loop_inv (n := Es.length)
            (fun k e => ∃ (a : Array Value) (w14 w15 : Value),
              e = EW a (ask ++ [Cs.map (- ·)]) w14 w15 (ints (Cs.map (- ·))) w21 w22 w23 w24 ∧
              Marked a nq (t' + 1) (Cs ++ Es.take k) ∧ Marked a nq (t + 1) Bs ∧ Fresh a (t' + 1) ∧
              ∀ l ∈ Es.take k, S.testBit l.natAbs = false ∧ -l ∉ Bs ∧ (l ≠ 0 → -l ∉ Es.take k))
            h1 (by ev [EW, EF, E, B, wit1, len_ints])
            ⟨a, w14, w15, by simp [EW, EF, E, B], by simpa using hmC, hmB, hfr, fun l hl => by simp at hl⟩ (by
              rintro k e e' hk ⟨a, w14, w15, rfl, hmC, hmB, hfr, hE⟩ h
              obtain ⟨e1, h1, h⟩ := seq_some h
              obtain ⟨z, hz, rfl⟩ := set_some h1
              cases val_of hz (y := .int Es[k]) (by ev [EW, EF, E, B, wit1, get_ints hk])
              obtain ⟨e1, h1, h⟩ := seq_some h
              obtain ⟨hq, rfl⟩ := require_some h1
              obtain ⟨hq, q4⟩ := and_true hq
              obtain ⟨hq, q3⟩ := and_true hq
              obtain ⟨q1, q2⟩ := and_true hq
              have q1 := not_true q1
              have q2 := not_true q2
              have q3 := not_true q3
              have q4 := not_true q4
              have l1 : S.testBit Es[k].natAbs = false :=
                Value.bool.inj (val_of q1 (has_eval cHas (a := .var 7) (V := S) (i := Es[k].natAbs) (by ev [EW, EF, E, B])
                  (variable_eval cVariable (by ev [EW, EF, E, B]))))
              have l2 := mark_ne q2 (a := a) (i := nq + -1 * Es[k]) (s := t' + 1) (by ev [EW, EF, E, B]) (by ev [EW, EF, E, B])
                (by ev [EW, EF, E, B])
              have l3 := mark_ne q3 (a := a) (i := nq + -1 * Es[k]) (s := t + 1) (by ev [EW, EF, E, B]) (by ev [EW, EF, E, B])
                (by ev [EW, EF, E, B])
              have l4 := mark_ne q4 (a := a) (i := nq + Es[k]) (s := t + 1) (by ev [EW, EF, E, B]) (by ev [EW, EF, E, B])
                (by ev [EW, EF, E, B])
              obtain ⟨v, i, b, hv', hi, hp, rfl⟩ := put_some h (a := a) (by simp [EW, EF, E, B])
              cases val_of hv' (y := .int (t' + 1)) (by ev [EW, EF, E, B])
              cases val_of hi (y := .int (nq + Es[k])) (by ev [EW, EF, E, B])
              have e1 : (nq : Int) + -Es[k] = nq + -1 * Es[k] := by omega
              have hno : -Es[k] ∉ Cs ++ Es.take k := fun hm' => l2 (by
                have := hmC.2 _ hm'
                rwa [e1] at this)
              have hnb : -Es[k] ∉ Bs := fun hm' => l3 (by
                have := hmB.2 _ hm'
                rwa [e1] at this)
              have hnb' : Es[k] ∉ Bs := fun hm' => l4 (hmB.2 _ hm')
              rw [List.take_succ_eq_append_getElem hk]
              refine ⟨b, .int k, .int Es[k], by simp [EW, EF, E, B], by rw [← List.append_assoc]; exact hmC.add hp,
                hmB.keep hp (by omega) hnb', hfr.put hp (Int.le_refl _), fun l hl => ?_⟩
              rcases List.mem_append.mp hl with hl | hl
              · obtain ⟨a1, a2, a3⟩ := hE l hl
                refine ⟨a1, a2, fun h0 hm' => ?_⟩
                rcases List.mem_append.mp hm' with hm' | hm'
                · exact a3 h0 hm'
                · rw [List.mem_singleton] at hm'
                  have : -Es[k] = l := by omega
                  exact hno (List.mem_append_right _ (this ▸ hl))
              · rw [List.mem_singleton] at hl
                subst hl
                refine ⟨l1, hnb, fun h0 hm' => ?_⟩
                rcases List.mem_append.mp hm' with hm' | hm'
                · exact hno (List.mem_append_right _ hm')
                · rw [List.mem_singleton] at hm'
                  omega)
          rw [List.take_length] at hmC hE
          -- each open clause has a literal that is true
          obtain ⟨w14, w21, w22, w23, w24, rfl, hscan⟩ := loop_inv (n := os.length)
            (fun k e => ∃ (w14 w21 w22 w23 w24 : Value),
              e = EW a (ask ++ [Cs.map (- ·)]) w14 w15 (ints (Cs.map (- ·))) w21 w22 w23 w24 ∧
              ∀ k' (hk' : k' < os.length), k' < k →
                ∃ (m : Nat) (d : List Int), os[k'] = (m : Int) ∧ cs[m]? = some d ∧ ∃ l ∈ d, l ∈ Cs ++ Es ∨ l ∈ Bs)
            h (by ev [EW, EF, E, B, len_ints])
            ⟨w14, w21, w22, w23, w24, by simp [EW, EF, E, B], fun k' _ h => absurd h (Nat.not_lt_zero k')⟩ (by
              rintro k e e' hk ⟨w14, w21, w22, w23, w24, rfl, hscan⟩ h
              obtain ⟨e1, h1, h⟩ := seq_some h
              obtain ⟨z, hz, rfl⟩ := set_some h1
              obtain ⟨p, q, hp, hq', hg'⟩ := op2_some hz
              cases val_of hp (y := cls cs) (by ev [EW, EF, E, B, cnfValue])
              cases val_of hq' (y := .int os[k]) (by ev [EW, EF, E, B, get_ints hk])
              obtain ⟨m, em, d, hdm, rfl⟩ := map_get (f := ints) hg'
              have em := Value.int.inj em
              obtain ⟨e1, h1, h⟩ := seq_some h
              obtain ⟨z, hz, rfl⟩ := set_some h1
              cases val_of hz (y := .bool false) (by ev [])
              obtain ⟨e1, h1, h⟩ := seq_some h
              obtain ⟨bb, w23, w24, rfl, hsome⟩ := loop_inv (n := d.length)
                (fun q e => ∃ (bb : Bool) (w23 w24 : Value),
                  e = EW a (ask ++ [Cs.map (- ·)]) (.int k) w15 (ints (Cs.map (- ·))) (ints d) (.bool bb) w23 w24 ∧
                  (bb = true → ∃ l ∈ d, l ∈ Cs ++ Es ∨ l ∈ Bs))
                h1 (by ev [EW, EF, E, B, len_ints])
                ⟨false, w23, w24, by simp [EW, EF, E, B], fun h => nomatch h⟩ (by
                  rintro q e e' hq ⟨bb, w23, w24, rfl, hsome⟩ h
                  obtain ⟨e1, h1, h⟩ := seq_some h
                  obtain ⟨z, hz, rfl⟩ := set_some h1
                  rw [eval_op2 (x := .list a) (y := .int (nq + d[q])) (by ev [EW, EF, E, B]) (by ev [EW, EF, E, B, get_ints hq]),
                    op_get] at hz
                  obtain ⟨z2, hz2, rfl⟩ := set_some h
                  cases val_of hz2 (y := .bool (bb || decide (z = .int (t' + 1)) || decide (z = .int (t + 1)))) (by ev [EW, EF, E, B])
                  refine ⟨bb || decide (z = .int (t' + 1)) || decide (z = .int (t + 1)), .int q, z, by simp [EW, EF, E, B], fun hb => ?_⟩
                  simp only [Bool.or_eq_true, decide_eq_true_eq] at hb
                  rcases hb with (hb | hb) | hb
                  · exact hsome hb
                  · subst hb
                    have := hmC.1 _ hz
                    rw [show (nq : Int) + d[q] - nq = d[q] by omega] at this
                    exact ⟨_, List.getElem_mem hq, .inl this⟩
                  · subst hb
                    have := hmB.1 _ hz
                    rw [show (nq : Int) + d[q] - nq = d[q] by omega] at this
                    exact ⟨_, List.getElem_mem hq, .inr this⟩)
              obtain ⟨hq, rfl⟩ := require_some h
              have hb : bb = true := Value.bool.inj (val_of hq (y := .bool bb) (by ev [EW, EF, E, B]))
              refine ⟨.int k, ints d, .bool bb, w23, w24, by simp [EW, EF, E, B], fun k' hk' hlt => ?_⟩
              by_cases e : k' = k
              · subst e; exact ⟨m, d, em, hdm, hsome hb⟩
              · exact hscan k' hk' (by omega))
          have hgoodC : Good cs S Cs := by
            refine ⟨hshown, Bs ++ Es, fun l hl => ?_, fun d hd => ?_⟩
            · rcases List.mem_append.mp hl with hl | hl
              · refine ⟨(hhid l hl).1, fun h0 hm' => ?_⟩
                rcases List.mem_append.mp hm' with hm' | hm'
                · exact (hhid l hl).2 h0 hm'
                · have := (hE _ hm').2.1
                  rw [Int.neg_neg] at this
                  exact this hl
              · obtain ⟨a1, a2, a3⟩ := hE l hl
                refine ⟨a1, fun h0 hm' => ?_⟩
                rcases List.mem_append.mp hm' with hm' | hm'
                · exact a2 hm'
                · exact a3 h0 hm'
            · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
              rcases hopen i hi hi with h' | ⟨l, hl, hb⟩
              · obtain ⟨k, hk, ek⟩ := List.getElem_of_mem h'
                obtain ⟨m, d, em, hdm, l, hl, hcase⟩ := hscan k hk hk
                have : m = i := by omega
                subst this
                rw [List.getElem?_eq_getElem hi] at hdm
                cases hdm
                refine ⟨l, hl, ?_⟩
                rcases hcase with h1 | h1
                · rcases List.mem_append.mp h1 with h1 | h1
                  · exact .inr h1
                  · exact .inl (List.mem_append_right _ h1)
                · exact .inl (List.mem_append_left _ h1)
              · exact ⟨l, hl, .inl (List.mem_append_left _ hb)⟩
          refine ⟨a, t' + 1, w14, w15, .int j, witV (Cs, Es), ints (Cs.map (- ·)), w21, w22, w23, w24, ?_, hmB, hfr, by omega,
            fun w hw => ?_⟩
          · simp [EW, EF, E, B, ask, neg, List.take_succ_eq_append_getElem hj, hwe]
          · rw [List.take_succ_eq_append_getElem hj, List.mem_append, List.mem_singleton] at hw
            rcases hw with hw | rfl
            · exact hgoodW w hw
            · rw [hwe]; exact hgoodC)
      rw [List.take_length] at hgoodW
      refine ⟨a, t', cb ++ Ws.map (·.1), .int f, famV (Bs, pl, Ws), .int (t + 1), w14, w15, ints os, w17, w18, w19, w20, w21, w22,
        w23, w24, ?_, hfr, fun c hc' => ?_⟩
      · simp [EF, E, B, List.take_length]
      · rcases List.mem_append.mp hc' with h' | h'
        · exact hgood c h'
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h'
          exact hgoodW w hw)
  obtain ⟨hq, rfl⟩ := require_some h
  obtain ⟨q1, q2⟩ := and_true hq
  have hgs := cls_inj (eq_vals q1 (x := cls gs) (y := cls (qs ++ cb.map neg)) (by ev [E, B, impliedValue, cnfValue]) (by ev [E, B]))
  subst hgs
  have hu : ∀ ρ, cnf ρ (qs ++ cb.map neg) = false := by
    obtain ⟨z, hz1, hz2⟩ := eq_true q2
    cases val_of hz2 (y := .int 0) (by ev [])
    obtain ⟨x, hx, hl⟩ := op1_some hz1
    obtain ⟨p, q, hp, -, hg'⟩ := op2_some hx
    cases val_of hp (y := cls us) (by ev [E, B, impliedValue])
    obtain ⟨m, -, d, hdm, rfl⟩ := map_get (f := ints) hg'
    rw [len_ints] at hl
    have hd0 : d = [] := List.eq_nil_of_length_eq_zero (by have := Value.int.inj (Option.some.inj hl); omega)
    subst hd0
    intro ρ
    cases hρ : cnf ρ (qs ++ cb.map neg) with
    | false => rfl
    | true =>
      have := List.all_eq_true.mp (hentU ρ hρ) _ (List.mem_of_getElem? hdm)
      simp [clause] at this
  refine ⟨nq, qs, vq, nq, cs, vq, hqs, hv, hc, hv, projected_le hc hS hS fun σ hσ => cubes_core hc hS hgood hu σ hσ, ?_⟩
  refine Option.some.inj (hr.symm.trans ?_)
  ev [cubes.cubes, E, B]

/-- `cover.lib` comes first in `cubes.lib`, so its functions keep their numbers. -/
theorem has_cover : Imports cover.lib cubes.lib id := Library.imports_ok (by decide +kernel)

theorem admitted : cubes.lib.Admitted := by
  admitted_by cubes after cover by fun _ h => has_cover.admitted Cover.admitted h with
    | cubes => cubes_keeps rfl rfl

end Cert.Cubes
