import Checker.Core
/-
A certificate, one command at a time. The type of the state says that it is what `run` gives for some list of commands, so the
program that reads them needs no proof: an answer comes with the proof that `check` accepts it.
-/
namespace Cert

theorem run_snoc {lib : Library} {C : Calls} {c : Cmd} : ∀ {cs : List Cmd} {t : Table},
    run lib C (cs ++ [c]) t = (run lib C cs t).bind (step lib C · c)
  | [], t => by simp only [List.nil_append, run, Option.bind_some]; cases step lib C t c <;> rfl
  | d :: cs, t => by
    simp only [List.cons_append, run]
    cases step lib C t d with
    | none => rfl
    | some t => exact run_snoc

/-- What the functions of `lib` do, computed once -/
abbrev Ready (lib : Library) := { C : Calls // C = lib.calls }
def Library.ready (lib : Library) : Ready lib := ⟨lib.calls, rfl⟩

/-- A table that some commands lead to -/
abbrev Reached (lib : Library) := { t : Table // ∃ cs, run lib lib.calls cs #[] = some t }
def Reached.start (lib : Library) : Reached lib := ⟨#[], [], rfl⟩

def Reached.step {lib : Library} (C : Ready lib) (t : Reached lib) (c : Cmd) : Option (Reached lib) :=
  match h : Cert.step lib C.1 t.1 c with
  | some t' => some ⟨t', by
    obtain ⟨cs, hs⟩ := t.2
    refine ⟨cs ++ [c], ?_⟩
    rw [run_snoc, hs]
    have e := C.2
    exact (congrArg (Cert.step lib · t.1 c) e).symm.trans h⟩
  | none => none

/-- `check` accepts some certificate for this input, with this answer. -/
def Accepted (lib : Library) (input answer : Value) : Prop := ∃ cs last, check lib cs last input = some answer

def Reached.finish {lib : Library} (t : Reached lib) (last : Nat) (input : Value) : Option { a // Accepted lib input a } :=
  match h : Cert.finish lib t.1 last input with
  | some a => some ⟨a, by
    obtain ⟨cs, hs⟩ := t.2
    exact ⟨cs, last, by simp only [check, hs, h]⟩⟩
  | none => none

end Cert
