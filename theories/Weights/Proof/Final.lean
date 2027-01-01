import Weights.Proof.Ok
import Components.Proof.Final
import Meaning.Weighted
/-
From the weighted count of `weights.lib` to that of `Meaning/Weighted.lean`.
-/
namespace Cert.Weights
open Cert Cert.Count Cert.Cnf Cert.Components

set_option linter.unusedSimpArgs false

theorem sum_upd {x : Nat} (f : Assignment → Num) (b : Bool) : ∀ {k : Nat}, k ≤ x →
    ∀ σ, Cert.sum k f (upd σ x b) = Cert.sum k (fun τ => f (upd τ x b)) σ
  | 0, _, _ => rfl
  | k + 1, h, σ => by
    have ih := sum_upd f b (k := k) (x := x) (by omega)
    have e : x ≠ k := by omega
    simp only [Cert.sum, upd_comm e, ih]

theorem sum_add (g h : Assignment → Num) : ∀ (k : Nat) σ, Cert.sum k (fun τ => g τ + h τ) σ = Cert.sum k g σ + Cert.sum k h σ
  | 0, _ => rfl
  | k + 1, σ => by
    show Cert.sum k _ _ + Cert.sum k _ _ = (Cert.sum k g _ + Cert.sum k g _) + (Cert.sum k h _ + Cert.sum k h _)
    rw [sum_add g h k, sum_add g h k]; ac_rfl

/-- The sum over all rows is the sum of `Meaning/Weighted.lean`. -/
theorem rows_sum0 : ∀ (n : Nat) (f : Assignment → Num), lsum (rows n) (fun r => f (ofRow r)) = Cert.sum n f (fun _ => false)
  | 0, f => by
    show lsum [[]] _ = f _
    rw [lsum_cons, lsum_nil, add_zero]; rfl
  | n + 1, f => by
    have step : ∀ rs : List (List Bool), (∀ r ∈ rs, r.length = n) →
        lsum (rs.flatMap fun r => [r ++ [false], r ++ [true]]) (fun r => f (ofRow r)) =
        lsum rs (fun r => f (upd (ofRow r) n false) + f (upd (ofRow r) n true)) := by
      intro rs
      induction rs with
      | nil => intro _; rfl
      | cons r rs ih =>
        intro h
        have h1 := h r List.mem_cons_self
        rw [List.flatMap_cons, lsum_append, lsum_cons, lsum_cons, lsum_nil, add_zero, lsum_cons, ofRow_append, ofRow_append, h1,
          ih fun r' hr => h r' (List.mem_cons_of_mem _ hr)]
    refine (step _ fun r h => rows_length h).trans ((rows_sum0 n fun τ => f (upd τ n false) + f (upd τ n true)).trans ?_)
    show _ = Cert.sum n f _ + Cert.sum n f _
    rw [sum_upd f false (Nat.le_refl n), sum_upd f true (Nat.le_refl n), ← sum_add]

/-- The weights as pairs, as the claim has them. -/
def toPairs (wl : List (List Frac)) : List (Frac × Frac) := wl.map fun l => (l.getD 0 fone, l.getD 1 fone)

theorem pairs_value {n : Nat} {wl : List (List Frac)} (hw : OkW n wl) :
    Value.list ((toPairs wl).map fun p => Value.list #[p.1.value, p.2.value]).toArray = wsValue wl := by
  rw [toPairs, List.map_map, wsValue]
  congr 2
  refine List.map_congr_left fun l hl => ?_
  have := (hw.2 l hl).1
  match l, this with
  | [a, b], _ => rfl

theorem pairs_weight {n : Nat} {wl : List (List Frac)} (hw : OkW n wl) {k : Nat} (hk : k < n) (b : Bool) :
    weightOf (toPairs wl) k b = wfun wl (k + 1) b := by
  have hi : k < wl.length := by rw [hw.1]; exact hk
  have hl := (hw.2 _ (List.getElem_mem hi)).1
  have : (toPairs wl)[k]? = some (wl[k].getD 0 fone, wl[k].getD 1 fone) := by simp [toPairs, List.getElem?_eq_getElem hi]
  unfold weightOf wfun fw
  rw [this]
  have e : wl.getD (k + 1 - 1) [] = wl[k] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [e]
  cases b <;> rfl

theorem weight_wt {n : Nat} {wl : List (List Frac)} {vs : List Int} (hw : OkW n wl) (hv : Components.Vars n vs) (r : List Bool) :
    ∀ k, k ≤ n → wt (wfun wl) (setN vs) k (ofRow (false :: r)) = weight (weightOf (toPairs wl)) (toShown vs) k (ofRow r)
  | 0, _ => rfl
  | k + 1, h => by
    have ih := weight_wt hw hv r k (by omega)
    have shift : ofRow (false :: r) (k + 1) = ofRow r k := congrFun (row_shift r) k
    show (if (setN vs).testBit (k + 1) = true then _ else _) = if k ∈ toShown vs then _ else _
    by_cases hm : k ∈ toShown vs
    · rw [if_pos hm, if_pos ((shown_bit hv k).mpr hm), ih, shift, pairs_weight hw (by omega)]; rfl
    · rw [if_neg hm, if_neg fun e => hm ((shown_bit hv k).mp e), ih]

theorem ext_extends {n : Nat} {cs : List (List Int)} {vs : List Int} (hc : InScope n cs) (hv : Components.Vars n vs) {r : List Bool}
    (hr : r ∈ rows n) : extB cs n (setN vs) [] (false :: r) = true ↔ (toFormula n cs).Extends (toShown vs) (ofRow r) := by
  have hr' : false :: r ∈ table n := List.mem_map.mpr ⟨r, hr, rfl⟩
  simp only [extB, clause, List.any_nil, Bool.not_false, Bool.and_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  have shift (v) : ofRow (false :: r) (v + 1) = ofRow r v := congrFun (row_shift r) v
  constructor
  · rintro ⟨s, hs, h1, h2⟩
    refine ⟨fun v h => ?_, fun v => ofRow s (v + 1), fun v h => ?_, by rw [← cnf_holds _ hc, h1]⟩
    · rw [← shift, ← h2]
      by_cases hn : v + 1 ≤ n
      · have : (setN vs).testBit (v + 1) = false := Bool.eq_false_iff.mpr fun e => h ((shown_bit hv v).mp e)
        rw [cut_get hn, this]; simp
      · simp [ofRow, cut, List.getD_eq_getElem?_getD, List.getElem?_eq_none (l := List.range (n + 1)) (i := v + 1) (by simp; omega)]
    · have := toShown_scope hv v h
      rw [← shift, ← h2, cut_in ⟨by omega, by omega, (shown_bit hv v).mpr h⟩]
  · rintro ⟨h0, τ, h1, h2⟩
    obtain ⟨s, hs, e⟩ := table_all n fun v => τ (v - 1)
    refine ⟨s, hs, ?_, ?_⟩
    · rw [cnf_agree hc e, cnf_holds _ hc]
      exact h2
    · refine row_ext (n := n) (by simp [cut]) (table_length hr') fun v h => ?_
      rw [cut_get h]
      cases v with
      | zero => rw [table_zero hr']; simp
      | succ v =>
        rw [shift, e _ (by omega) h]
        cases hb : (setN vs).testBit (v + 1)
        · rw [h0 v fun hm => by rw [(shown_bit hv v).mpr hm] at hb; cases hb]; simp
        · rw [← h1 v ((shown_bit hv v).mp hb)]; simp

/-- The count of the library is the weighted count. -/
theorem weighted_count {n : Nat} {cs : List (List Int)} {vs : List Int} {wl : List (List Frac)} (hc : InScope n cs)
    (hv : Components.Vars n vs) (hw : OkW n wl) :
    (countF n cs (setN vs) wl).num = (toFormula n cs).weighted (toShown vs) (weightOf (toPairs wl)) := by
  classical
  obtain ⟨-, h2⟩ := fsum_num (fun r => if extB cs n (setN vs) [] r then weightF wl (setN vs) (ofRow r) n else fzero) (table n) fzero
    (by decide) fun r _ => by
      split
      · exact (weightF_num hw _ _ n).1
      · decide
  refine h2.trans ?_
  rw [fzero_num, zero_add, table, lsum_map, Formula.weighted, show (toFormula n cs).size = n from rfl, ← rows_sum0]
  refine lsum_congr fun r hr => ?_
  by_cases he : extB cs n (setN vs) [] (false :: r) = true
  · rw [if_pos he, if_pos ((ext_extends hc hv hr).mp he), (weightF_num hw _ _ n).2, weight_wt hw hv r n (Nat.le_refl n)]
  · rw [if_neg he, if_neg fun e => he ((ext_extends hc hv hr).mpr e)]
    exact fzero_num

end Cert.Weights
