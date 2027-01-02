import Bce.Proof.Math
import Cover.Proof.Admitted
/-
The data of `bce.lib`. A Back has the shape of a Drop of `cover.lib`, so the values are those of `Cover.Proof.Ok`.
-/
namespace Cert.Bce
open Cert Cert.Count Cert.Cnf Cert.Components Cert.Arjun Cert.Cover

set_option linter.unusedSimpArgs false

load_library bce

theorem get5 (a : Array Value) : Value.get a 5 = a[5]? := rfl
theorem get6 (a : Array Value) : Value.get a 6 = a[6]? := rfl

variable {C : Calls}

theorem hit_ok (v : Value) : bce.Hit.Ok C v ↔ ∃ h, v = hitV h := by
  constructor
  · rintro ⟨x1, _, rfl, ⟨a, rfl⟩, x2, _, e1, ⟨b, rfl⟩, e2⟩
    cases e1; cases e2
    exact ⟨(a, b), rfl⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    exact ⟨_, _, rfl, ⟨a, rfl⟩, _, _, rfl, ⟨b, rfl⟩, rfl⟩

theorem hits_ok (v : Value) : (Ty.list bce.Hit).Ok C v ↔ ∃ hs, v = hitsV hs := list_ok hit_ok v

theorem back_ok (v : Value) : bce.Back.Ok C v ↔ ∃ d, v = dropV d := by
  constructor
  · rintro ⟨x1, _, rfl, ⟨a, rfl⟩, x2, _, e1, ⟨b, rfl⟩, x3, _, e2, h3, e3⟩
    cases e1; cases e2; cases e3
    obtain ⟨hs, rfl⟩ := (hits_ok _).mp h3
    exact ⟨(a, b, hs), rfl⟩
  · rintro ⟨⟨a, b, hs⟩, rfl⟩
    exact ⟨_, _, rfl, ⟨a, rfl⟩, _, _, rfl, ⟨b, rfl⟩, _, _, rfl, (hits_ok _).mpr ⟨hs, rfl⟩, rfl⟩

theorem backs_ok (v : Value) : (Ty.list bce.Back).Ok C v ↔ ∃ bs, v = dropsV bs := list_ok back_ok v

end Cert.Bce
