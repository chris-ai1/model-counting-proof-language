import Cnf.Proof.Meaning
/-
What the types of `cnf.lib` promise about data, and what the invariants with these definitions say.
-/
namespace Cert.Cnf
open Cert Cert.Count

set_option linter.unusedSimpArgs false

variable {C : Calls}

/-! Types without an invariant -/

theorem int_ok (v : Value) : Ty.int.Ok C v ↔ ∃ i, v = .int i := Iff.rfl
theorem ints_ok (v : Value) : (Ty.list .int).Ok C v ↔ ∃ c, v = ints c := list_ok int_ok v
theorem cls_ok (v : Value) : (Ty.list (.list .int)).Ok C v ↔ ∃ cs, v = cls cs := list_ok ints_ok v

theorem cnf_ok {v : Value} : cnf.Formula.Ok C v ↔ ∃ n cs, v = cnfValue n cs := by
  constructor
  · rintro ⟨x, _, rfl, ⟨n, rfl⟩, y, _, e, hy, e'⟩
    cases e; cases e'
    obtain ⟨cs, rfl⟩ := (cls_ok _).mp hy
    exact ⟨n, cs, rfl⟩
  · rintro ⟨n, cs, rfl⟩
    exact ⟨_, _, rfl, ⟨n, rfl⟩, _, _, rfl, (cls_ok _).mpr ⟨cs, rfl⟩, rfl⟩

theorem entails_all {n : Nat} {cs ds : List (List Int)} (hc : InScope n cs) (hd : InScope n ds) :
    ((table n).all fun r => !cnf (ofRow r) cs || cnf (ofRow r) ds) = true ↔ ∀ σ, cnf σ cs = true → cnf σ ds = true := by
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h σ hσ
    obtain ⟨r, hr, e⟩ := table_all n σ
    rw [← cnf_agree hc e] at hσ
    rw [← cnf_agree hd e]
    exact (h r hr).resolve_left (by simp [hσ])
  · intro h r _
    cases e : cnf (ofRow r) cs
    · exact .inl rfl
    · exact .inr (h _ e)

end Cert.Cnf
