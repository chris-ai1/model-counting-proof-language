import Cert.Count.Model
/-
Different formulas are written as different data.
-/
namespace Cert

theorem Lit.value_inj {a b : Lit} (h : a.value = b.value) : a = b := by
  cases a; cases b; simpa [Lit.value, Int.natCast_inj] using h

theorem map_inj {α} {f : α → Value} (hf : ∀ {a b}, f a = f b → a = b) : ∀ {xs ys : List α}, xs.map f = ys.map f → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: _, _ :: _, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hf h.1, map_inj hf h.2]

theorem clauseValue_inj {a b : List Lit} (h : clauseValue a = clauseValue b) : a = b :=
  map_inj Lit.value_inj (by simpa [clauseValue] using h)

theorem clausesValue_inj {a b : List (List Lit)} (h : clausesValue a = clausesValue b) : a = b :=
  map_inj clauseValue_inj (by simpa [clausesValue] using h)

theorem Formula.value_inj {F G : Formula} (h : F.value = G.value) : F = G := by
  cases F; cases G
  simp only [Formula.value, Value.list.injEq, Array.mk.injEq, List.cons.injEq, Value.int.injEq, and_true] at h
  rw [clausesValue_inj h.2, Int.ofNat.inj h.1]

/-- Data whose elements are all of a form is a list of that form. -/
theorem exists_map {α} {f : α → Value} : ∀ {xs : List Value}, (∀ x ∈ xs, ∃ a, x = f a) → ∃ as : List α, xs = as.map f
  | [], _ => ⟨[], rfl⟩
  | x :: xs, h => by
    obtain ⟨a, rfl⟩ := h x List.mem_cons_self
    obtain ⟨as, rfl⟩ := exists_map fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ⟨a :: as, rfl⟩

end Cert
