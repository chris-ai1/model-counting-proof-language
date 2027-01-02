import Diagrams.Proof.Meaning
/-
What the types `Relation` and `Cofactor` promise about data, in terms of `Rel.lean`.
-/
namespace Cert.Diagrams
open Cert Cert.Count Cert.Cnf Cert.Components

set_option linter.unusedSimpArgs false

def relV (n : Int) (cs : List (List Int)) (S O V K H : Int) (ds : List Raw) (root : Int) : Value :=
  .list #[cnfValue n cs, .int S, .int O, .int V, .int K, .int H, nodesV ds, .int root]

def cofV (n : Int) (xs : List Raw) (at_ v : Int) (b : Bool) (ds : List Raw) (root : Int) : Value :=
  .list #[.int n, nodesV xs, .int at_, .int v, .bool b, nodesV ds, .int root]

/-- The variables 1 .. n. -/
def full (n : Nat) : Nat := 2 ^ (n + 1) - 2

def IsRelation (v : Value) : Prop :=
  ∃ (n : Nat) (cs : List (List Int)) (S O V K H : Nat) (ds : List Raw) (root : Nat), InScope n cs ∧ S &&& O = S ∧ H &&& full n = H ∧
    shapedB n ds = true ∧ root < ds.length ∧ RelOk cs n V K H (nds ds) root ∧ v = relV n cs S O V K H ds root

def IsCofactor (v : Value) : Prop :=
  ∃ (n : Nat) (xs : List Raw) (at_ w : Nat) (b : Bool) (ds : List Raw) (root : Nat), shapedB n xs = true ∧ shapedB n ds = true ∧
    at_ < xs.length ∧ root < ds.length ∧ 1 ≤ w ∧ w ≤ n ∧ (∀ σ, ev (nds ds) σ root = ev (nds xs) (upd σ w b) at_) ∧
    v = cofV n xs at_ w b ds root

theorem full_lt {n H : Nat} (h : H &&& full n = H) : H < 2 ^ (n + 1) := by
  have := Nat.and_le_right (n := H) (m := full n)
  have := Nat.two_pow_pos (n + 1)
  rw [h] at *
  unfold full at *
  omega

theorem full_bit {n v : Nat} : (full n).testBit v = (decide (1 ≤ v) && decide (v ≤ n)) := by
  have e : full n = 2 ^ (n + 1) - (1 + 1) := rfl
  have h1 : 1 < 2 ^ (n + 1) := Nat.one_lt_two_pow (by omega)
  rw [e, Nat.testBit_two_pow_sub_succ h1]
  cases v with
  | zero => simp
  | succ v => simp [Nat.testBit_succ]; omega

variable {C : Calls}

theorem full_eval {a : Expr} {env : Env} {n : Nat} (ha : a.eval C env = some (.int n)) :
    (Expr.op2 .add (.op1 .bit (.op2 .add a (.const (.int 1)))) (.op2 .mul (.const (.int (-1))) (.const (.int 2)))).eval C env =
      some (.int (full n)) := by
  have eb : Op1.eval .bit (.int ((n : Int) + 1)) = some (.int ((2 : Int) ^ (n + 1))) := by
    have := op_bit (n + 1)
    simpa using this
  have e : (2 : Int) ^ (n + 1) + -2 = ((full n : Nat) : Int) := by
    have : ((2 ^ (n + 1) : Nat) : Int) = (2 : Int) ^ (n + 1) := by simp
    have := Nat.one_lt_two_pow (show n + 1 ≠ 0 by omega)
    unfold full; omega
  ev [ha, eb, e]

theorem relation_iff (hC : C[diagrams.Relation.invariant.pos]? = some diagrams.Relation.invariant.call) {v : Value} : diagrams.Relation.Ok C v ↔ IsRelation v := by
  have cWellFormed : diagrams.Relation.invariant.calls[cnf.wellFormed.pos]? = some cnf.wellFormed.call := rfl
  have cShaped : diagrams.Relation.invariant.calls[diagrams.shaped.pos]? = some diagrams.shaped.call := rfl
  have cRelates : diagrams.Relation.invariant.calls[diagrams.relates.pos]? = some diagrams.relates.call := rfl
  constructor
  · rintro ⟨⟨x1, _, rfl, hF, x2, _, e1, ⟨S, rfl⟩, x3, _, e2, ⟨O, rfl⟩, x4, _, e3, ⟨V, rfl⟩, x5, _, e4, ⟨K, rfl⟩, x6, _, e5, ⟨H, rfl⟩,
      x7, _, e6, hn, x8, _, e7, ⟨root, rfl⟩, e8⟩, _, _, hr, e9, h⟩
    cases e1; cases e2; cases e3; cases e4; cases e5; cases e6; cases e7; cases e8; cases e9
    cases hC.symm.trans hr
    obtain ⟨_, h1, h⟩ := call_some h
    cases h1
    obtain ⟨n, cs, rfl⟩ := cnf_ok.mp hF
    obtain ⟨ds, rfl⟩ := (nodes_ok _).mp hn
    obtain ⟨h, h12⟩ := and_true h
    obtain ⟨h, h11⟩ := and_true h
    obtain ⟨h, h10⟩ := and_true h
    obtain ⟨h, h9⟩ := and_true h
    obtain ⟨h, h8⟩ := and_true h
    obtain ⟨h, h7⟩ := and_true h
    obtain ⟨h, h6⟩ := and_true h
    obtain ⟨h, h5⟩ := and_true h
    obtain ⟨h, h4⟩ := and_true h
    obtain ⟨h, h3⟩ := and_true h
    obtain ⟨h1, h2⟩ := and_true h
    rw [eval_call cWellFormed (vs := [cnfValue n cs]) rfl, wellFormed_run] at h1
    obtain ⟨n, rfl, hc⟩ := wellFormedB_iff.mp (Value.bool.inj (Option.some.inj h1))
    obtain ⟨S, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h2)
    obtain ⟨O, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h3)
    have hSO := subset_some h4 rfl rfl
    obtain ⟨V, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h5)
    obtain ⟨K, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h6)
    obtain ⟨H, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h7)
    have hH := subset_some h8 rfl (full_eval (n := n) (by ev [cnfValue]))
    rw [eval_call cShaped (vs := [.int n, nodesV ds]) (by ev [cnfValue]), shaped_run] at h9
    have hs := Value.bool.inj (Option.some.inj h9)
    obtain ⟨root, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h10)
    have hroot : root < ds.length := by ev_at h11 [len_nodes]; exact h11
    rw [eval_call cRelates (vs := [cnfValue n cs, .int V, .int K, .int H, nodesV ds, .int root]) rfl, relates_run hc hs hroot (full_lt hH)] at h12
    exact ⟨n, cs, S, O, V, K, H, ds, root, hc, hSO, hH, hs, hroot,
      (relates_iff hc (shapedB_in hs) (by simpa using hroot) (full_lt hH)).mp (Value.bool.inj (Option.some.inj h12)), rfl⟩
  · rintro ⟨n, cs, S, O, V, K, H, ds, root, hc, hSO, hH, hs, hroot, hrel, rfl⟩
    refine ⟨⟨_, _, rfl, cnf_ok.mpr ⟨_, _, rfl⟩, _, _, rfl, ⟨_, rfl⟩, _, _, rfl, ⟨_, rfl⟩, _, _, rfl, ⟨_, rfl⟩, _, _, rfl, ⟨_, rfl⟩, _, _, rfl, ⟨_, rfl⟩,
      _, _, rfl, (nodes_ok _).mpr ⟨_, rfl⟩, _, _, rfl, ⟨_, rfl⟩, rfl⟩, _, _, hC, rfl, call_run rfl ?_⟩
    refine and_eval (and_eval (and_eval (and_eval (and_eval (and_eval (and_eval (and_eval (and_eval (and_eval (and_eval ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · rw [eval_call cWellFormed (vs := [cnfValue n cs]) rfl, wellFormed_run, wellFormedB_iff.mpr ⟨n, rfl, hc⟩]
    · exact le_eval rfl rfl (Int.natCast_nonneg _)
    · exact le_eval rfl rfl (Int.natCast_nonneg _)
    · exact subset_eval hSO rfl rfl
    · exact le_eval rfl rfl (Int.natCast_nonneg _)
    · exact le_eval rfl rfl (Int.natCast_nonneg _)
    · exact le_eval rfl rfl (Int.natCast_nonneg _)
    · exact subset_eval hH rfl (full_eval (n := n) (by ev [cnfValue]))
    · rw [eval_call cShaped (vs := [.int n, nodesV ds]) (by ev [cnfValue]), shaped_run, hs]
    · exact le_eval rfl rfl (Int.natCast_nonneg _)
    · ev [len_nodes]; exact hroot
    · rw [eval_call cRelates (vs := [cnfValue n cs, .int V, .int K, .int H, nodesV ds, .int root]) rfl, relates_run hc hs hroot (full_lt hH),
        (relates_iff hc (shapedB_in hs) (by simpa using hroot) (full_lt hH)).mpr hrel]

theorem cofactor_iff (hC : C[diagrams.Cofactor.invariant.pos]? = some diagrams.Cofactor.invariant.call) {v : Value} : diagrams.Cofactor.Ok C v ↔ IsCofactor v := by
  have cShaped : diagrams.Cofactor.invariant.calls[diagrams.shaped.pos]? = some diagrams.shaped.call := rfl
  have cCofactors : diagrams.Cofactor.invariant.calls[diagrams.cofactors.pos]? = some diagrams.cofactors.call := rfl
  constructor
  · rintro ⟨⟨x1, _, rfl, ⟨n, rfl⟩, x2, _, e1, hx, x3, _, e2, ⟨at_, rfl⟩, x4, _, e3, ⟨w, rfl⟩, x5, _, e4, ⟨b, rfl⟩, x6, _, e5, hn,
      x7, _, e6, ⟨root, rfl⟩, e7⟩, _, _, hr, e8, h⟩
    cases e1; cases e2; cases e3; cases e4; cases e5; cases e6; cases e7; cases e8
    cases hC.symm.trans hr
    obtain ⟨_, h1, h⟩ := call_some h
    cases h1
    obtain ⟨xs, rfl⟩ := (nodes_ok _).mp hx
    obtain ⟨ds, rfl⟩ := (nodes_ok _).mp hn
    obtain ⟨h, h10⟩ := and_true h
    obtain ⟨h, h9⟩ := and_true h
    obtain ⟨h, h8⟩ := and_true h
    obtain ⟨h, h7⟩ := and_true h
    obtain ⟨h, h6⟩ := and_true h
    obtain ⟨h, h5⟩ := and_true h
    obtain ⟨h, h4⟩ := and_true h
    obtain ⟨h, h3⟩ := and_true h
    obtain ⟨h1, h2⟩ := and_true h
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h1)
    rw [eval_call cShaped (vs := [.int n, nodesV xs]) rfl, shaped_run] at h2
    rw [eval_call cShaped (vs := [.int n, nodesV ds]) rfl, shaped_run] at h3
    have hx := Value.bool.inj (Option.some.inj h2)
    have hs := Value.bool.inj (Option.some.inj h3)
    obtain ⟨at_, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h4)
    have hat : at_ < xs.length := by ev_at h5 [len_nodes]; exact h5
    obtain ⟨root, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt_some h6)
    have hroot : root < ds.length := by ev_at h7 [len_nodes]; exact h7
    have hw1 : 0 < w := by ev_at h8 []; exact h8
    have hwn := not_lt_some h9
    obtain ⟨w, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ w by omega)
    have hwn : w ≤ n := by omega
    rw [eval_call cCofactors (vs := [.int n, nodesV xs, .int at_, .int w, .bool b, nodesV ds, .int root]) rfl, cofactors_run hx hs hat hroot hwn] at h10
    exact ⟨n, xs, at_, w, b, ds, root, hx, hs, hat, hroot, by omega, hwn,
      (cofactors_iff (shapedB_in hx) (shapedB_in hs) (by simpa using hat) (by simpa using hroot)).mp (Value.bool.inj (Option.some.inj h10)), rfl⟩
  · rintro ⟨n, xs, at_, w, b, ds, root, hx, hs, hat, hroot, hw1, hwn, hco, rfl⟩
    refine ⟨⟨_, _, rfl, ⟨_, rfl⟩, _, _, rfl, (nodes_ok _).mpr ⟨_, rfl⟩, _, _, rfl, ⟨_, rfl⟩, _, _, rfl, ⟨_, rfl⟩, _, _, rfl, ⟨_, rfl⟩,
      _, _, rfl, (nodes_ok _).mpr ⟨_, rfl⟩, _, _, rfl, ⟨_, rfl⟩, rfl⟩, _, _, hC, rfl, call_run rfl ?_⟩
    refine and_eval (and_eval (and_eval (and_eval (and_eval (and_eval (and_eval (and_eval (and_eval ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · exact le_eval rfl rfl (Int.natCast_nonneg _)
    · rw [eval_call cShaped (vs := [.int n, nodesV xs]) rfl, shaped_run, hx]
    · rw [eval_call cShaped (vs := [.int n, nodesV ds]) rfl, shaped_run, hs]
    · exact le_eval rfl rfl (Int.natCast_nonneg _)
    · ev [len_nodes]; exact hat
    · exact le_eval rfl rfl (Int.natCast_nonneg _)
    · ev [len_nodes]; exact hroot
    · ev []; omega
    · exact le_eval rfl rfl (by omega)
    · rw [eval_call cCofactors (vs := [.int n, nodesV xs, .int at_, .int w, .bool b, nodesV ds, .int root]) rfl, cofactors_run hx hs hat hroot hwn,
        (cofactors_iff (shapedB_in hx) (shapedB_in hs) (by simpa using hat) (by simpa using hroot)).mpr hco]

end Cert.Diagrams
