import Checker.Fast
/-
Certificates: a table of entries that only literals and the functions of a library can fill.
`check_sound`: if all functions keep the invariants, these hold for every entry.
-/
namespace Cert


abbrev Entry := Ty × Value

inductive Arg where
  | entry (addr : Nat)
  /-- Written down in the call. The parameter says of which type. -/
  | data (v : Value)

inductive Cmd where
  | literal (t : Ty) (v : Value)
  | call (fn : Nat) (args : List Arg)
  | delete (addr : Nat)

/-- `none`: deleted -/
abbrev Table := Array (Option Entry)

def fetch (t : Table) (i : Nat) : Option Entry := (t[i]?).join

def fetchArgs (t : Table) : List Ty → List Arg → Option (List Value)
  | [], [] => some []
  | k :: ks, .entry i :: is => match fetch t i, fetchArgs t ks is with
    | some (k', v), some vs => if k = k' then some (v :: vs) else none
    | _, _ => none
  | k :: ks, .data v :: is => match fetchArgs t ks is with
    | some vs => if k.check v then some (v :: vs) else none
    | none => none
  | _, _ => none

/-- `C` is `lib.calls`, computed once. -/
def step (lib : Library) (C : Calls) (t : Table) : Cmd → Option Table
  | .literal ty v => if ty.check v then some (t.push (some (ty, v))) else none
  | .call i is => match lib.fns[i]?, C[i]? with
    | some f, some run => match fetchArgs t f.params is with
      | some vs => match run vs with
        -- A type with an invariant needs no check: the proof of the library is about that.
        | some v => if f.result.plain → f.result.check v then some (t.push (some (f.result, v))) else none
        | none => none
      | none => none
    | _, _ => none
  | .delete i => match fetch t i with
    | some _ => some (t.setIfInBounds i none)
    | none => none

def run (lib : Library) (C : Calls) : List Cmd → Table → Option Table
  | [], t => some t
  | c :: cs, t => match step lib C t c with
    | some t => run lib C cs t
    | none => none

/-- The answer for `input`, if the last entry is the pair of `input` and an answer. -/
def answer (lib : Library) (t : Table) (input : Value) : Option Value :=
  match fetch t (t.size - 1) with
  | some (k, .list ⟨[i, answer]⟩) => if k = lib.answer ∧ i = input then some answer else none
  | _ => none

def check (lib : Library) (cs : List Cmd) (input : Value) : Option Value :=
  match run lib lib.calls cs #[] with
  | some t => answer lib t input
  | none => none

/-! What a library has to prove -/

/-- The arguments have their types, and the invariants in them hold. -/
def Promised (C : Calls) : List Ty → List Value → Prop
  | [], [] => True
  | t :: ts, v :: vs => t.Ok C v ∧ Promised C ts vs
  | _, _ => False

/-- If the invariants hold for the arguments, they hold for the result, which has the form of its type. -/
def Keeps (C : Calls) (f : Fn) (run : List Value → Option Value) : Prop :=
  ∀ args v, Promised C f.params args → run args = some v → f.result.Ok C v

/-- Only functions that return a type with an invariant need a proof. For the others, `step` checks the form of the result. -/
def Library.Admitted (lib : Library) : Prop :=
  ∀ (i : Nat) f run, lib.fns[i]? = some f → lib.calls[i]? = some run → f.result.plain = false → Keeps lib.calls f run

/-! Why that is enough -/

def Table.Ok (C : Calls) (t : Table) : Prop := ∀ i (k : Ty) v, fetch t i = some (k, v) → k.Ok C v

theorem fetchArgs_ok {C : Calls} {t : Table} (ht : t.Ok C) :
    ∀ {ks is vs}, fetchArgs t ks is = some vs → Promised C ks vs
  | [], [], _, h => by cases h; trivial
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | k :: ks, .entry i :: is, vs, h => by
    unfold fetchArgs at h
    split at h <;> try contradiction
    rename_i k' v vs' h1 h2
    split at h <;> try contradiction
    rename_i e
    cases h
    subst e
    exact ⟨ht _ _ _ h1, fetchArgs_ok ht h2⟩
  | k :: ks, .data v :: is, vs, h => by
    unfold fetchArgs at h
    split at h <;> try contradiction
    rename_i vs' h2
    split at h <;> try contradiction
    rename_i hc
    cases h
    exact ⟨Ty.check_ok hc, fetchArgs_ok ht h2⟩

theorem push_ok {C : Calls} {t : Table} (ht : t.Ok C) {k : Ty} {v} (h : k.Ok C v) :
    Table.Ok C (t.push (some (k, v))) := by
  intro i k' v' hi
  unfold fetch at hi
  rw [Array.getElem?_push] at hi
  split at hi
  · cases hi; exact h
  · exact ht i k' v' hi

theorem step_ok {lib : Library} (hl : lib.Admitted) {t t' : Table} (ht : t.Ok lib.calls)
    {c : Cmd} (h : step lib lib.calls t c = some t') : t'.Ok lib.calls := by
  unfold step at h
  split at h
  · split at h <;> try contradiction
    rename_i hc
    cases h
    exact push_ok ht (Ty.check_ok hc)
  · split at h <;> try contradiction
    rename_i f run hf hr
    split at h <;> try contradiction
    rename_i vs hv
    split at h <;> try contradiction
    rename_i v hc
    split at h <;> try contradiction
    rename_i hp
    cases h
    cases hq : f.result.plain with
    | true => exact push_ok ht (Ty.check_ok (hp hq))
    | false => exact push_ok ht (hl _ f run hf hr hq vs v (fetchArgs_ok ht hv) hc)
  · split at h <;> try contradiction
    cases h
    intro i k v hi
    unfold fetch at hi
    rw [Array.getElem?_setIfInBounds] at hi
    split at hi
    · split at hi <;> simp at hi
    · exact ht i k v hi

theorem run_ok {lib : Library} (hl : lib.Admitted) :
    ∀ {cs t t'}, Table.Ok lib.calls t → run lib lib.calls cs t = some t' → Table.Ok lib.calls t'
  | [], _, _, ht, h => by cases h; exact ht
  | c :: cs, t, _, ht, h => by
    unfold run at h
    split at h
    · rename_i hs; exact run_ok hl (step_ok hl ht hs) h
    · cases h

/-- For an accepted answer, the invariant of the library's answer type holds. -/
theorem check_sound {lib : Library} (hl : lib.Admitted) {cs input a}
    (h : check lib cs input = some a) : lib.answer.Ok lib.calls (.list #[input, a]) := by
  unfold check at h
  split at h <;> try contradiction
  rename_i t ht
  have ok := run_ok hl (t := #[]) (by intro i k v h; simp [fetch] at h) ht
  unfold answer at h
  split at h <;> try contradiction
  rename_i k i a hf
  split at h <;> try contradiction
  rename_i e
  cases h
  have := ok _ _ _ hf
  rwa [e.1, e.2] at this

end Cert
