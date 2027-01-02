import Bce.Proof.Ok
import ProofKit.Import
/-
Every function of `bce.lib` that returns a type with an invariant keeps the invariants: those of `arjun.lib` as they are proven there,
and `unblock`.
-/
namespace Cert.Bce
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Arjun Cert.Cover

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {C : Calls}

variable (hI : C[31]? = some components.Index.invariant.call) (hP : C[20]? = some components.Component.invariant.call)

set_option maxHeartbeats 1600000 in
include hI hP in
theorem unblock_keeps : Keeps C bce.unblock bce.unblock.call := by
  intro args v ha h
  refine (component_iff hP).mpr ?_
  obtain ⟨X, p, B, rfl, hX, hp, hB⟩ := promised3 ha
  obtain ⟨n', cs', occ, xps, xpl, hocc, -, -, rfl⟩ := index_iff hI hX
  obtain ⟨n, cs, S, O, V, outer, K, k, hc, ho, hSO, hok, rfl⟩ := (component_iff hP).mp hp
  obtain ⟨bs, rfl⟩ := (backs_ok _).mp hB
  have c9 : bce.unblock.calls[9]? = some components.has.call := rfl
  have c49 : bce.unblock.calls[49]? = some arjun.variable.call := rfl
  obtain ⟨env, h, hr⟩ := call_some h
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  cases val_of hz (y := cnfValue n cs) (by ev [bce.unblock, componentValue, get5, get6])
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  cases val_of hz (y := .int n) (by ev [bce.unblock, cnfValue])
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨hq, rfl⟩ := require_some h1
  obtain ⟨en, ecs⟩ := cnf_inj (eq_vals hq (x := cnfValue n' cs') (y := cnfValue n cs) (by ev [bce.unblock]) (by ev [bce.unblock]))
  subst n' cs'
  obtain ⟨a, rfl, hoc⟩ := occurrences_full hc hocc
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  cases val_of hz (y := .int K) (by ev [bce.unblock, componentValue, get5, get6])
  obtain ⟨e1, h1, h⟩ := seq_some h
  obtain ⟨z, hz, rfl⟩ := set_some h1
  have hfill : Op2.eval .fill (.int (2 * (n : Int) + 1)) (.int (-1)) = some (.list (Array.replicate (2 * n + 1) (.int (-1)))) := op_fill (2 * n + 1) _
  cases val_of hz (y := .list (Array.replicate (2 * n + 1) (.int (-1)))) (by ev [bce.unblock, hfill])
  let E (T : Nat) (mk : Array Value) (w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 : Value) : Env :=
    [.list #[cnfValue n cs, .list a, xps, xpl], componentValue n cs S O V outer K k, dropsV bs, cnfValue n cs, .int n, .int T, .list mk,
      w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17]
  obtain ⟨T, mk, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, rfl, hlow, -⟩ := loop_inv (n := bs.length)
    (fun s e => ∃ (T : Nat) (mk : Array Value) (w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 : Value),
      e = E T mk w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 ∧ Lower cs n O V T [] k ∧
      ∀ j v, Value.get mk j = some v → ∃ u : Int, v = .int u ∧ u < s)
    h (by ev [bce.unblock, len_drops]) ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, hok.lower, fun j v hj => by
        obtain ⟨rfl, -, -⟩ := get_fill hj
        exact ⟨-1, rfl, by omega⟩⟩ (by
      rintro s e e' hs ⟨T, mk, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, rfl, hlow, hmk⟩ h
      obtain ⟨ci, pl, os, hbs⟩ : ∃ ci pl os, bs[s] = (ci, pl, os) := ⟨_, _, _, rfl⟩
      -- the clause that goes back
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨z, hz, rfl⟩ := set_some h1
      cases val_of hz (y := .int ci) (by ev [E, get_drops hs, hbs, drop0])
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨hq, rfl⟩ := require_some h1
      obtain ⟨q1, -⟩ := and_true hq
      obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some (x := ci) (y := 0) q1 (by ev [E]) (by ev []))
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨z, hz, rfl⟩ := set_some h1
      obtain ⟨p, q, hp, hq', hg⟩ := op2_some hz
      cases val_of hp (y := cls cs) (by ev [E, cnfValue])
      cases val_of hq' (y := .int i) (by ev [E])
      obtain ⟨m, hm, c, hci, rfl⟩ := map_get (f := ints) hg
      obtain rfl : i = m := by have := Value.int.inj hm; omega
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨z, hz, rfl⟩ := set_some h1
      obtain ⟨p, q, hp, hq', hg⟩ := op2_some hz
      cases val_of hp (y := ints c) (by ev [E])
      cases val_of hq' (y := .int pl) (by ev [E, get_drops hs, hbs, drop1])
      obtain ⟨pl, hm, l, hl, rfl⟩ := map_get (f := Value.int) hg
      cases hm
      have hlc : l ∈ c := List.mem_of_getElem? hl
      have hsc := hc c (List.mem_of_getElem? hci)
      -- the pivot is a hidden variable of the component
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨hq, rfl⟩ := require_some h1
      obtain ⟨q1, q2⟩ := and_true hq
      have hV : V.testBit l.natAbs = true :=
        Value.bool.inj (val_of q1 (has_eval c9 (a := .op2 .get (.var 1) (.const (.int 3))) (V := V) (i := l.natAbs)
          (by ev [E, componentValue, get5, get6]) (variable_eval c49 (a := .var 10) (l := l) (by ev [E]))))
      have hO : O.testBit l.natAbs = false :=
        Value.bool.inj (val_of (not_true q2) (has_eval c9 (a := .op2 .get (.var 1) (.const (.int 2))) (V := O) (i := l.natAbs)
          (by ev [E, componentValue, get5, get6]) (variable_eval c49 (a := .var 10) (l := l) (by ev [E]))))
      -- the literals of the clause are marked
      obtain ⟨e1, h1, h⟩ := seq_some h
      simp only [E, List.set_cons_succ, List.set_cons_zero] at h1
      obtain ⟨mk', w11', rfl, hm1, hm2⟩ := put_loop (s := 6) (i := 11)
        (E := fun x w => [.list #[cnfValue n cs, .list a, xps, xpl], componentValue n cs S O V outer K k, dropsV bs, cnfValue n cs, .int n,
          .int T, x, .int s, .int i, ints c, .int l, w, w12, w13, w14, w15, w16, w17]) places
        (fun mk => (∀ j v, Value.get mk j = some v → ∃ u : Int, v = .int u ∧ u ≤ s) ∧ ∀ j, Value.get mk j = some (.int s) → ∃ y ∈ c, j = n + y)
        (n := c.length) (a := mk) (w := w11) h1 (by ev [len_ints])
        ⟨fun j v hj => by obtain ⟨u, rfl, hu⟩ := hmk j v hj; exact ⟨u, rfl, by omega⟩, fun j hj => by
          obtain ⟨u, e, hu⟩ := hmk j _ hj
          cases e
          omega⟩
        (fun k a b v j hk ha hv hj hp => by
          ev_at hv []
          subst hv
          ev_at hj [get_ints hk]
          subst hj
          refine ⟨fun j v hj => ?_, fun j hj => ?_⟩
          · rw [hp.2] at hj
            by_cases e : j = n + c[k]
            · rw [if_pos e] at hj; cases hj; exact ⟨s, rfl, by omega⟩
            · rw [if_neg e] at hj; exact ha.1 j v hj
          · rw [hp.2] at hj
            by_cases e : j = n + c[k]
            · exact ⟨c[k], List.getElem_mem hk, e⟩
            · rw [if_neg e] at hj; exact ha.2 j hj)
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨z, hz, rfl⟩ := set_some h1
      cases val_of hz (y := .int 0) (by ev [])
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨z, hz, rfl⟩ := set_some h1
      cases val_of hz (y := hitsV os) (by ev [get_drops hs, hbs, drop2])
      -- each of the hits has a literal of a variable of the component that is negated in the clause
      obtain ⟨e1, h1, h⟩ := seq_some h
      let E2 (H : Nat) (u14 u15 u16 : Value) : Env :=
        [.list #[cnfValue n cs, .list a, xps, xpl], componentValue n cs S O V outer K k, dropsV bs, cnfValue n cs, .int n, .int T, .list mk',
          .int s, .int i, ints c, .int l, w11', .int H, hitsV os, u14, u15, u16, w17]
      obtain ⟨H, u14, u15, u16, rfl, hH⟩ := loop_inv (n := os.length)
        (fun k e => ∃ (H : Nat) (u14 u15 u16 : Value), e = E2 H u14 u15 u16 ∧
          ∀ j, H.testBit j = true → ∃ d, cs[j]? = some d ∧ ∃ x ∈ d, -x ∈ c ∧ x ≠ -l ∧ V.testBit x.natAbs = true)
        h1 (by ev [len_hits]) ⟨0, _, _, _, rfl, fun j hj => by simp at hj⟩ (by
          rintro k e e' hk ⟨H, u14, u15, u16, rfl, hH⟩ h
          obtain ⟨e1, h1, h⟩ := seq_some h
          obtain ⟨z, hz, rfl⟩ := set_some h1
          obtain ⟨p, q, hp, hq', hg⟩ := op2_some hz
          cases val_of hp (y := cls cs) (by ev [E2, cnfValue])
          cases val_of hq' (y := .int os[k].1) (by ev [E2, get_hits hk, hit0])
          obtain ⟨j', hm, d, hdj, rfl⟩ := map_get (f := ints) hg
          have ej : os[k].1 = (j' : Int) := Value.int.inj hm
          obtain ⟨e1, h1, h⟩ := seq_some h
          obtain ⟨z, hz, rfl⟩ := set_some h1
          obtain ⟨p, q, hp, hq', hg⟩ := op2_some hz
          cases val_of hp (y := ints d) (by ev [E2])
          obtain ⟨p', -, x, hx, rfl⟩ := map_get (f := Value.int) hg
          have hxd : x ∈ d := List.mem_of_getElem? hx
          obtain ⟨e1, h1, h⟩ := seq_some h
          obtain ⟨hq, rfl⟩ := require_some h1
          obtain ⟨hq, q3⟩ := and_true hq
          obtain ⟨q1, q2⟩ := and_true hq
          obtain ⟨z, hz1, hz2⟩ := eq_true q1
          cases val_of hz2 (y := .int s) (by ev [E2])
          obtain ⟨p, q, hp, hq', hg⟩ := op2_some hz1
          cases val_of hp (y := .list mk') (by ev [E2])
          cases val_of hq' (y := .int (n + -1 * x)) (by ev [E2])
          rw [op_get] at hg
          obtain ⟨y, hy, ey⟩ := hm2 _ hg
          have hxc : -x ∈ c := by
            have : y = -x := by omega
            rw [← this]; exact hy
          have hne : x ≠ -l := by
            have := ne_of_eq_false (x := .int x) (y := .int (0 + -1 * l)) (not_true q2) (by ev [E2]) (by ev [E2])
            intro e
            exact this (by rw [e]; congr 1; omega)
          have hxV : V.testBit x.natAbs = true :=
            Value.bool.inj (val_of q3 (has_eval c9 (a := .op2 .get (.var 1) (.const (.int 3))) (V := V) (i := x.natAbs)
              (by ev [E2, componentValue, get5, get6]) (variable_eval c49 (a := .var 16) (l := x) (by ev [E2]))))
          obtain ⟨z, hz, rfl⟩ := set_some h
          cases val_of hz (y := .int (H ||| 2 ^ j' : Nat)) (by ev [E2, get_hits hk, hit0, ej, join_pow])
          refine ⟨H ||| 2 ^ j', .int k, ints d, .int x, by simp [E2], fun j hj => ?_⟩
          rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hj
          rcases hj with hj | rfl
          · exact hH j hj
          · exact ⟨d, hdj, x, hxd, hxc, hne, hxV⟩)
      -- these are all clauses of the set that have the negated pivot
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨z, hz, rfl⟩ := set_some h1
      obtain ⟨p, q, hp, hq', hv⟩ := op2_some hz
      obtain ⟨p2, q2, hp2, hq2, hg⟩ := op2_some hp
      cases val_of hp2 (y := .list a) (by ev [E2])
      cases val_of hq2 (y := .int (n + -1 * l)) (by ev [E2])
      rw [op_get] at hg
      obtain ⟨s0, hs0⟩ := hoc.1 (n + -1 * l) (by have := (hsc l hlc).2; omega) (by have := (hsc l hlc).2; omega)
      cases hs0.symm.trans hg
      cases val_of hq' (y := .int T) (by ev [E2])
      rw [op_meet] at hv
      cases hv
      obtain ⟨e1, h1, h⟩ := seq_some h
      obtain ⟨hq, rfl⟩ := require_some h1
      have hsub : (s0 &&& T) &&& H = s0 &&& T := subset_some hq (by ev [E2]) (by ev [E2])
      have hb : ∀ j d, cs[j]? = some d → T.testBit j = true → -l ∈ d → ∃ x ∈ d, -x ∈ c ∧ x ≠ -l ∧ V.testBit x.natAbs = true := by
        intro j d hd hj hm
        obtain ⟨s1, h1, h2⟩ := hoc.2 j d (List.getElem?_eq_some_iff.mp hd).1 hd (-l) hm
        rw [show (n : Int) + -l = n + -1 * l by omega] at h1
        cases hs0.symm.trans h1
        have : ((s0 &&& T) &&& H).testBit j = true := by rw [hsub, Nat.testBit_and, h2, hj]; rfl
        rw [Nat.testBit_and, Bool.and_eq_true] at this
        obtain ⟨d', hd', hx⟩ := hH j this.2
        cases hd.symm.trans hd'
        exact hx
      -- the clause joins the set
      obtain ⟨z, hz, rfl⟩ := set_some h
      cases val_of hz (y := .int (T ||| 2 ^ i : Nat)) (by ev [E2, join_pow])
      refine ⟨T ||| 2 ^ i, mk', .int s, .int i, ints c, .int l, w11', .int H, hitsV os, u14, u15, u16, .int (s0 &&& T : Nat),
        by simp [E2, E], lower_step hc hci hlc hV hO hb hlow, fun j v hj => ?_⟩
      obtain ⟨u, rfl, hu⟩ := hm1 j v hj
      exact ⟨u, rfl, by omega⟩)
  refine ⟨n, cs, S, O, V, outer, T, k, hc, ho, hSO, ⟨hok.upper, hlow⟩, ?_⟩
  exact Option.some.inj (hr.symm.trans (by ev [bce.unblock, E, componentValue, get5, get6]))

/-- `arjun.lib` comes first in `bce.lib`, so its 67 functions keep their numbers. -/
theorem has_arjun : Imports arjun.lib bce.lib id := Library.imports_ok (by decide +kernel)

theorem admitted : bce.lib.Admitted := by
  refine Library.admitted_of_all fun i hi => ?_
  have hi : i < 68 := hi
  by_cases h1 : i < 67
  · exact has_arjun.admitted Arjun.admitted (i := i) h1
  · have e : i = 67 := by omega
    subst e
    intro f run hf hr hc
    cases hf; cases hr
    exact unblock_keeps rfl rfl

end Cert.Bce
