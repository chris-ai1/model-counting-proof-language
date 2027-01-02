import Tables.Proof.Meaning
/-
What the type `Table` promises about data, in terms of `Table.lean`.
-/
namespace Cert.Tables
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Arjun

set_option linter.unusedSimpArgs false

def tableValue (n : Int) (cs : List (List Int)) (S O V : Int) (U : List Int) (K : Int) (ms : List Int) : Value :=
  .list #[cnfValue n cs, .int S, .int O, .int V, ints U, .int K, ints ms]

def nats (ns : List Nat) : List Int := ns.map Int.ofNat

def IsTable (v : Value) : Prop :=
  ∃ (n : Nat) (cs : List (List Int)) (S O V : Nat) (U : List Int) (K : Nat) (ns : List Nat), InScope n cs ∧ S &&& O = S ∧ Asc n U ∧
    TableOk cs n S O V U K ns ∧ v = tableValue n cs S O V U K (nats ns)

variable {C : Calls}

theorem table_iff (hC : C[tables.Table.invariant.pos]? = some tables.Table.invariant.call) {v : Value} : tables.Table.Ok C v ↔ IsTable v := by
  have cWellFormed : tables.Table.invariant.calls[cnf.wellFormed.pos]? = some cnf.wellFormed.call := rfl
  have cEntriesHold : tables.Table.invariant.calls[tables.entriesHold.pos]? = some tables.entriesHold.call := rfl
  have cAscending : tables.Table.invariant.calls[tables.ascending.pos]? = some tables.ascending.call := rfl
  constructor
  · rintro ⟨⟨x1, _, rfl, hF, x2, _, e1, ⟨S, rfl⟩, x3, _, e2, ⟨O, rfl⟩, x4, _, e3, ⟨V, rfl⟩, x5, _, e4, ho, x6, _, e5, ⟨K, rfl⟩,
      x7, _, e6, hm, e7⟩, _, _, hr, e8, h⟩
    cases e1; cases e2; cases e3; cases e4; cases e5; cases e6; cases e7; cases e8
    cases hC.symm.trans hr
    obtain ⟨_, h1, h⟩ := call_some h
    cases h1
    obtain ⟨n, cs, rfl⟩ := cnf_ok.mp hF
    obtain ⟨U, rfl⟩ := (ints_ok _).mp ho
    obtain ⟨ms, rfl⟩ := (ints_ok _).mp hm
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
    rw [eval_call cAscending (vs := [.int n, ints U]) rfl, ascending_run] at h7
    have hU := ascB_iff.mp (Value.bool.inj (Option.some.inj h7))
    rw [eval_call cEntriesHold (vs := [cnfValue n cs, .int S, .int O, .int V, ints U, .int K, ints ms]) rfl, entriesHold_run hc hU] at h9
    have hB := Value.bool.inj (Option.some.inj h9)
    obtain ⟨ns, rfl⟩ := entries_nat hB
    have hs : ns.length = 2 ^ U.length := by
      ev_at h8 []
      exact_mod_cast h8
    exact ⟨n, cs, S, O, V, U, K, ns, hc, hSO, hU, (entries_iff hc hU hs).mp hB, rfl⟩
  · rintro ⟨n, cs, S, O, V, U, K, ns, hc, hSO, hU, ht, rfl⟩
    refine ⟨⟨_, _, rfl, cnf_ok.mpr ⟨_, _, rfl⟩, _, _, rfl, ⟨_, rfl⟩, _, _, rfl, ⟨_, rfl⟩, _, _, rfl, ⟨_, rfl⟩, _, _, rfl, (ints_ok _).mpr ⟨_, rfl⟩,
      _, _, rfl, ⟨_, rfl⟩, _, _, rfl, (ints_ok _).mpr ⟨_, rfl⟩, rfl⟩, _, _, hC, rfl, call_run rfl ?_⟩
    refine and_eval (and_eval (and_eval (and_eval (and_eval (and_eval (and_eval (and_eval ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · rw [eval_call cWellFormed (vs := [cnfValue n cs]) rfl, wellFormed_run, wellFormedB_iff.mpr ⟨n, rfl, hc⟩]
    · exact le_eval rfl rfl (Int.natCast_nonneg _)
    · exact le_eval rfl rfl (Int.natCast_nonneg _)
    · exact subset_eval hSO rfl rfl
    · exact le_eval rfl rfl (Int.natCast_nonneg _)
    · exact le_eval rfl rfl (Int.natCast_nonneg _)
    · rw [eval_call cAscending (vs := [.int n, ints U]) rfl, ascending_run, ascB_iff.mpr hU]
    · have : ((nats ns).length : Int) = ((2 ^ U.length : Nat) : Int) := by simp [nats, ht.size]
      ev [this]
    · rw [eval_call cEntriesHold (vs := [cnfValue n cs, .int S, .int O, .int V, ints U, .int K, ints (nats ns)]) rfl, entriesHold_run hc hU]
      exact congrArg (fun b => some (Value.bool b)) ((entries_iff hc hU ht.size).mpr ht)

end Cert.Tables
