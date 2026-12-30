import ProofKit.Loops
import ProofKit.CountMath
import ProofKit.ModelData
namespace Cert.Count
open Cert
set_option linter.unusedSimpArgs false

/-! Assignments as data: the values of the variables 0, 1, .. -/

def rowValue (r : List Bool) : Value := .list (r.map Value.bool).toArray
def rowsValue (rs : List (List Bool)) : Value := .list (rs.map rowValue).toArray
def ofRow (r : List Bool) : Assignment := fun i => r.getD i false

def rows : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (rows n).flatMap fun r => [r ++ [false], r ++ [true]]

theorem rows_length {n : Nat} : ∀ {r}, r ∈ rows n → r.length = n := by
  induction n with
  | zero => intro r h; simp [rows] at h; simp [h]
  | succ n ih =>
    intro r h
    obtain ⟨r', h', h⟩ := List.mem_flatMap.mp h
    have := ih h'
    simp at h
    rcases h with rfl | rfl <;> simp [this]

theorem rows_pos (n : Nat) : 0 < (rows n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨r, h⟩ := List.exists_mem_of_length_pos ih
    exact List.length_pos_of_mem (List.mem_flatMap.mpr ⟨r, h, List.mem_cons_self⟩)

theorem ofRow_append (r : List Bool) (b : Bool) : ofRow (r ++ [b]) = upd (ofRow r) r.length b := by
  funext i
  simp only [ofRow, upd, List.getD_eq_getElem?_getD]
  by_cases h : i < r.length
  · rw [List.getElem?_append_left h, ite_eq_right (by omega)]
  · rw [List.getElem?_append_right (by omega)]
    by_cases e : i = r.length
    · simp [e]
    · rw [ite_eq_right e, List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem count_rows (n : Nat) : ∀ f : Assignment → Bool,
    (rows n).countP (fun r => f (ofRow r)) = Cert.count n f (fun _ => false) := by
  induction n with
  | zero =>
    intro f
    have : ofRow [] = fun _ => false := rfl
    simp [rows, Cert.count, this, List.countP_cons]
  | succ n ih =>
    intro f
    rw [count_succ, ← ih, ← ih]
    have : ∀ rs : List (List Bool), (∀ r ∈ rs, r.length = n) →
        (rs.flatMap fun r => [r ++ [false], r ++ [true]]).countP (fun r => f (ofRow r)) =
        rs.countP (fun r => f (upd (ofRow r) n false)) + rs.countP (fun r => f (upd (ofRow r) n true)) := by
      intro rs
      induction rs with
      | nil => intro _; rfl
      | cons r rs ih =>
        intro h
        have h1 := h r List.mem_cons_self
        have h2 := ih fun r' hr => h r' (List.mem_cons_of_mem _ hr)
        simp only [List.flatMap_cons, List.countP_append, List.countP_cons, List.countP_nil, ofRow_append, h1, h2]
        omega
    exact this _ fun r h => rows_length h

variable {C : Calls}

variable {C : Calls}

theorem list_ok {α} {t : Ty} {f : α → Value} (h : ∀ v, t.Ok C v ↔ ∃ a, v = f a) (v : Value) :
    (Ty.list t).Ok C v ↔ ∃ as : List α, v = .list (as.map f).toArray := by
  constructor
  · rintro ⟨xs, rfl, hx⟩
    obtain ⟨as, e⟩ := exists_map (f := f) (xs := xs.toList) fun x hm => (h x).mp (hx x (Array.mem_toList_iff.mp hm))
    exact ⟨as, by rw [← e]⟩
  · rintro ⟨as, rfl⟩
    refine ⟨_, rfl, fun x hx => (h x).mpr ?_⟩
    obtain ⟨a, _, e⟩ := List.mem_map.mp (List.mem_toArray.mp hx)
    exact ⟨a, e.symm⟩

theorem row_get {r : List Bool} {i : Nat} (h : i < r.length) :
    Value.get (r.map Value.bool).toArray (i : Int) = some (.bool (ofRow r i)) := by
  rw [get_map _ _ h]; simp [ofRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

end Cert.Count
