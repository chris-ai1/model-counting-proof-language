import Checker.Core
/-
The proof of a library also holds where the library is imported.

A library that is imported first, or alone, keeps the numbers of its functions, so its proof applies as it is. Otherwise its
functions come later, behind other libraries, and all numbers of functions in them are moved: in calls, and in the invariants of
types. `Imports lib big at` says that `big` has the functions of `lib` in this way, function `i` at place `at i`. Then a function
of `lib` does the same in `big` (`Imports.calls`), and keeps the invariants there if it does in `lib` (`Imports.admitted`).
So `big.Admitted` follows from that of the libraries it imports, and from proofs for its own functions.
-/
namespace Cert

/-! Moving the numbers of functions -/

def Expr.move (ρ : Nat → Nat) : Expr → Expr
  | .const v => .const v
  | .var s => .var s
  | .op1 o a => .op1 o (a.move ρ)
  | .op2 o a b => .op2 o (a.move ρ) (b.move ρ)
  | .call f args => .call (ρ f) (args.move ρ)

def Stmt.move (ρ : Nat → Nat) : Stmt → Stmt
  | .skip => .skip
  | .seq a b => .seq (a.move ρ) (b.move ρ)
  | .set s p e => .set s (p.move ρ) (e.move ρ)
  | .require e => .require (e.move ρ)
  | .ite c a b => .ite (c.move ρ) (a.move ρ) (b.move ρ)
  | .loop s b t => .loop s (b.move ρ) (t.move ρ)

def Ty.move (ρ : Nat → Nat) : Ty → Ty
  | .int => .int
  | .bool => .bool
  | .list t => .list (t.move ρ)
  | .record n fs inv => .record n (fs.move ρ) (inv.map ρ)
  | .nil => .nil
  | .cons t ts => .cons (t.move ρ) (ts.move ρ)

def Fn.move (ρ : Nat → Nat) (f : Fn) : Fn :=
  ⟨f.name, f.params.map (Ty.move ρ), f.result.move ρ, f.locals, f.body.move ρ, f.ret.move ρ⟩

/-! Only functions before `n` are used -/

def Expr.within (n : Nat) : Expr → Bool
  | .const _ | .var _ => true
  | .op1 _ a => a.within n
  | .op2 _ a b => a.within n && b.within n
  | .call f args => decide (f < n) && args.within n

def Stmt.within (n : Nat) : Stmt → Bool
  | .skip => true
  | .seq a b => a.within n && b.within n
  | .set _ p e => p.within n && e.within n
  | .require e => e.within n
  | .ite c a b => c.within n && a.within n && b.within n
  | .loop _ b t => b.within n && t.within n

def Ty.within (n : Nat) : Ty → Bool
  | .int | .bool | .nil => true
  | .list t => t.within n
  | .record _ fs none => fs.within n
  | .record _ fs (some i) => decide (i < n) && fs.within n
  | .cons t ts => t.within n && ts.within n

/-- The body of a function only calls earlier ones. Its types may also name its own number: an invariant comes before all functions that
return its record, but it is itself a function, whose result is plain. -/
def Fn.within (n : Nat) (f : Fn) : Bool :=
  f.params.all (Ty.within (n + 1)) && f.result.within (n + 1) && f.body.within n && f.ret.within n

/-- `C'` has function `i` of `C` at `ρ i`, for those before `n`. -/
def Moved (ρ : Nat → Nat) (n : Nat) (C C' : Calls) : Prop := ∀ i, i < n → C'[ρ i]? = C[i]?

variable {ρ : Nat → Nat} {n : Nat} {C C' : Calls}

theorem Moved.mono {m : Nat} (h : Moved ρ n C C') (hm : m ≤ n) : Moved ρ m C C' :=
  fun i hi => h i (Nat.lt_of_lt_of_le hi hm)

theorem Expr.eval_move (h : Moved ρ n C C') (env : Env) : ∀ {e : Expr}, e.within n = true → (e.move ρ).eval C' env = e.eval C env
  | .const _, _ => rfl
  | .var _, _ => rfl
  | .op1 _ a, hb => by simp only [Expr.move, Expr.eval, Expr.eval_move h env (e := a) hb]
  | .op2 _ a b, hb => by
    simp only [Expr.within, Bool.and_eq_true] at hb
    simp only [Expr.move, Expr.eval, Expr.eval_move h env hb.1, Expr.eval_move h env hb.2]
  | .call f a, hb => by
    simp only [Expr.within, Bool.and_eq_true, decide_eq_true_eq] at hb
    simp only [Expr.move, Expr.eval, Expr.eval_move h env hb.2, h f hb.1]

theorem Stmt.exec_move (h : Moved ρ n C C') : ∀ {s : Stmt} (env : Env), s.within n = true → (s.move ρ).exec C' env = s.exec C env
  | .skip, _, _ => rfl
  | .seq a b, env, hb => by
    simp only [Stmt.within, Bool.and_eq_true] at hb
    simp only [Stmt.move, Stmt.exec, Stmt.exec_move h env hb.1]
    cases a.exec C env with
    | none => rfl
    | some env' => exact Stmt.exec_move h env' hb.2
  | .set _ p e, env, hb => by
    simp only [Stmt.within, Bool.and_eq_true] at hb
    simp only [Stmt.move, Stmt.exec, Expr.eval_move h env hb.1, Expr.eval_move h env hb.2]
  | .require e, env, hb => by
    simp only [Stmt.move, Stmt.exec, Expr.eval_move h env (e := e) hb]
  | .ite c a b, env, hb => by
    simp only [Stmt.within, Bool.and_eq_true] at hb
    simp only [Stmt.move, Stmt.exec, Expr.eval_move h env hb.1.1, Stmt.exec_move h env hb.1.2, Stmt.exec_move h env hb.2]
  | .loop x b t, env, hb => by
    simp only [Stmt.within, Bool.and_eq_true] at hb
    have : (fun (i : Nat) (env : Env) => (t.move ρ).exec C' (env.set x (.int i))) = fun (i : Nat) (env : Env) => t.exec C (env.set x (.int i)) := by
      funext i env; exact Stmt.exec_move h _ hb.2
    simp only [Stmt.move, Stmt.exec, Expr.eval_move h env hb.1, this]

theorem Ty.plain_move : ∀ {t : Ty}, (t.move ρ).plain = t.plain
  | .int | .bool | .nil => rfl
  | .list t => by simp only [Ty.move, Ty.plain, Ty.plain_move (t := t)]
  | .record _ fs inv => by cases inv <;> simp [Ty.move, Ty.plain, Ty.plain_move (t := fs)]
  | .cons t ts => by simp only [Ty.move, Ty.plain, Ty.plain_move (t := t), Ty.plain_move (t := ts)]

theorem Ty.ok_move (h : Moved ρ n C C') : ∀ {t : Ty} {v : Value}, t.within n = true → ((t.move ρ).Ok C' v ↔ t.Ok C v)
  | .int, _, _ => Iff.rfl
  | .bool, _, _ => Iff.rfl
  | .nil, _, _ => Iff.rfl
  | .list t, v, hb => by
    simp only [Ty.move, Ty.Ok]
    exact ⟨fun ⟨xs, e, hx⟩ => ⟨xs, e, fun x m => (Ty.ok_move h (t := t) hb).mp (hx x m)⟩,
      fun ⟨xs, e, hx⟩ => ⟨xs, e, fun x m => (Ty.ok_move h (t := t) hb).mpr (hx x m)⟩⟩
  | .record _ fs none, v, hb => by
    simp only [Ty.move, Option.map, Ty.Ok]
    exact Ty.ok_move h (t := fs) hb
  | .record _ fs (some i), v, hb => by
    simp only [Ty.within, Bool.and_eq_true, decide_eq_true_eq] at hb
    simp only [Ty.move, Option.map, Ty.Ok, Ty.ok_move h (t := fs) hb.2, h i hb.1]
  | .cons t ts, v, hb => by
    simp only [Ty.within, Bool.and_eq_true] at hb
    simp only [Ty.move, Ty.Ok]
    exact ⟨fun ⟨x, xs, e, h1, h2⟩ => ⟨x, xs, e, (Ty.ok_move h hb.1).mp h1, (Ty.ok_move h hb.2).mp h2⟩,
      fun ⟨x, xs, e, h1, h2⟩ => ⟨x, xs, e, (Ty.ok_move h hb.1).mpr h1, (Ty.ok_move h hb.2).mpr h2⟩⟩

theorem Promised.move (h : Moved ρ n C C') : ∀ {ts : List Ty} {vs : List Value}, ts.all (Ty.within n) = true →
    Promised C' (ts.map (Ty.move ρ)) vs → Promised C ts vs
  | [], [], _, _ => trivial
  | [], _ :: _, _, hp => hp
  | _ :: _, [], _, hp => hp
  | t :: ts, v :: vs, hb, hp => by
    simp only [List.all_cons, Bool.and_eq_true] at hb
    exact ⟨(Ty.ok_move h hb.1).mp hp.1, Promised.move h hb.2 hp.2⟩

theorem Fn.run_move {f : Fn} (h : Moved ρ n C C') (hb : f.within n = true) : (f.move ρ).run C' = f.run C := by
  simp only [Fn.within, Bool.and_eq_true] at hb
  funext args
  simp only [Fn.run, Fn.move, Stmt.exec_move h _ hb.1.2]
  cases f.body.exec C (args ++ List.replicate f.locals (.int 0)) with
  | none => rfl
  | some env => exact Expr.eval_move h env hb.2

/-- `h`: the functions before `f`, and `f` itself, are at their new places. -/
theorem Keeps.move {f : Fn} {run : List Value → Option Value} (h : Moved ρ (n + 1) C C') (hb : f.within n = true)
    (hk : Keeps C f run) : Keeps C' (f.move ρ) run := by
  simp only [Fn.within, Bool.and_eq_true] at hb
  intro args v hp hr
  exact (Ty.ok_move h hb.1.1.2).mpr (hk args v (Promised.move h hb.1.1.1 hp) hr)

/-! Libraries -/

def callsOf (fns : List Fn) : Calls := fns.foldl (fun C f => C.push (f.run C)) #[]

theorem callsFrom_size : ∀ (fs : List Fn) (C : Calls), (fs.foldl (fun C f => C.push (f.run C)) C).size = C.size + fs.length
  | [], _ => rfl
  | f :: fs, C => by rw [List.foldl_cons, callsFrom_size fs, Array.size_push, List.length_cons]; omega

theorem callsFrom_get : ∀ (fs : List Fn) (C : Calls) {i : Nat}, i < C.size → (fs.foldl (fun C f => C.push (f.run C)) C)[i]? = C[i]?
  | [], _, _, _ => rfl
  | f :: fs, C, i, h => by
    rw [List.foldl_cons, callsFrom_get fs _ (by rw [Array.size_push]; omega), Array.getElem?_push, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

theorem callsOf_size (fs : List Fn) : (callsOf fs).size = fs.length := by
  simp [callsOf, callsFrom_size]

/-- What a function does depends only on those before it. -/
theorem callsOf_get (fs : List Fn) (i : Nat) (hi : i < fs.length) : (callsOf fs)[i]? = some (fs[i].run (callsOf (fs.take i))) := by
  have hs : (callsOf (fs.take i)).size = i := by rw [callsOf_size, List.length_take]; omega
  have e : fs = fs.take i ++ fs[i] :: fs.drop (i + 1) := by simp
  have : callsOf fs = (fs.drop (i + 1)).foldl (fun C f => C.push (f.run C)) ((callsOf (fs.take i)).push (fs[i].run (callsOf (fs.take i)))) := by
    conv => lhs; rw [e]
    simp only [callsOf, List.foldl_append, List.foldl_cons]
  rw [this, callsFrom_get _ _ (by rw [Array.size_push]; omega), Array.getElem?_push, ite_eq_left_of_eq_true _ _ (eq_true hs.symm)]

theorem callsOf_take (fs : List Fn) {i j : Nat} (hj : j < i) (hi : i ≤ fs.length) : (callsOf (fs.take i))[j]? = (callsOf fs)[j]? := by
  have h1 : j < (fs.take i).length := by rw [List.length_take]; omega
  rw [callsOf_get _ j h1, callsOf_get fs j (by omega), List.take_take, Nat.min_eq_left (Nat.le_of_lt hj), List.getElem_take]

/-- `big` has the functions of `lib`: function `i` at place `at i`, in the same order, with all numbers of functions moved in this way. -/
structure Imports (lib big : Library) («at» : Nat → Nat) : Prop where
  order : ∀ i, i + 1 < lib.fns.length → «at» i < «at» (i + 1)
  fns : ∀ i (h : i < lib.fns.length), big.fns[«at» i]? = some (lib.fns[i].move «at»)
  within : ∀ i (h : i < lib.fns.length), lib.fns[i].within i = true

/-- The same, as something to compute. -/
def Library.imports (lib big : Library) («at» : Nat → Nat) : Bool :=
  (List.range lib.fns.length).all fun i =>
    match lib.fns[i]? with
    | some f => decide (big.fns[«at» i]? = some (f.move «at»)) && f.within i && decide (i + 1 < lib.fns.length → «at» i < «at» (i + 1))
    | none => false

theorem Library.imports_ok {lib big : Library} {ρ : Nat → Nat} (h : lib.imports big ρ = true) : Imports lib big ρ := by
  have h' : ∀ i (hi : i < lib.fns.length), big.fns[ρ i]? = some (lib.fns[i].move ρ) ∧ lib.fns[i].within i = true ∧
      (i + 1 < lib.fns.length → ρ i < ρ (i + 1)) := by
    intro i hi
    have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    simp only [List.getElem?_eq_getElem hi, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  exact ⟨fun i hi => (h' i (by omega)).2.2 hi, fun i hi => (h' i hi).1, fun i hi => (h' i hi).2.1⟩

namespace Imports
variable {lib big : Library} {ρ : Nat → Nat}

theorem lt (h : Imports lib big ρ) : ∀ {i j : Nat}, i < j → j < lib.fns.length → ρ i < ρ j := by
  intro i j hij
  induction j with
  | zero => cases hij
  | succ j ih =>
    intro hj
    by_cases e : i = j
    · subst e; exact h.order i hj
    · exact Nat.lt_trans (ih (by omega) (by omega)) (h.order j hj)

theorem inside (h : Imports lib big ρ) {i : Nat} (hi : i < lib.fns.length) : ρ i < big.fns.length := by
  have := h.fns i hi
  by_cases hl : ρ i < big.fns.length
  · exact hl
  · rw [List.getElem?_eq_none (by omega)] at this; cases this

/-- A function of `lib` does the same in `big`. -/
theorem calls (h : Imports lib big ρ) : ∀ i, i < lib.fns.length → big.calls[ρ i]? = lib.calls[i]? := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    have hρ := h.inside hi
    have m : Moved ρ i (callsOf (lib.fns.take i)) (callsOf (big.fns.take (ρ i))) := by
      intro j hj
      rw [callsOf_take _ (h.lt hj hi) (Nat.le_of_lt hρ), callsOf_take _ hj (Nat.le_of_lt hi)]
      exact ih j hj (by omega)
    show (callsOf big.fns)[ρ i]? = (callsOf lib.fns)[i]?
    rw [callsOf_get _ _ hρ, callsOf_get _ _ hi]
    have e : big.fns[ρ i] = lib.fns[i].move ρ := by
      have := h.fns i hi
      rw [List.getElem?_eq_getElem hρ] at this
      exact Option.some.inj this
    rw [e, Fn.run_move m (h.within i hi)]

/-- What `Library.Admitted` asks of one function. -/
def _root_.Cert.Library.AdmittedAt (lib : Library) (i : Nat) : Prop :=
  ∀ f run, lib.fns[i]? = some f → lib.calls[i]? = some run → f.result.plain = false → Keeps lib.calls f run

/-- The proof of `lib` is one for its functions in `big`. -/
theorem admitted (h : Imports lib big ρ) (hl : lib.Admitted) {i : Nat} (hi : i < lib.fns.length) : big.AdmittedAt (ρ i) := by
  intro f run hf hr hp
  rw [h.fns i hi] at hf
  cases hf
  rw [h.calls i hi] at hr
  have hp : lib.fns[i].result.plain = false := by rw [← Ty.plain_move (ρ := ρ)]; exact hp
  have m : Moved ρ (i + 1) lib.calls big.calls := fun j hj => h.calls j (by omega)
  exact Keeps.move m (h.within i hi) (hl i _ run (List.getElem?_eq_getElem hi) hr hp)

/-- The first `shared` functions are already in place. The rest start at `start`. -/
def appendAt (shared start i : Nat) : Nat :=
  if i < shared then i else start + (i - shared)

/-- Extend a proof for a prefix by the new functions of an imported library.
The import proof checks the renumbering of all calls, including those to the shared prefix. -/
theorem append {shared start : Nat} (h : Imports lib big (appendAt shared start)) (ok : lib.Admitted)
    (prior : ∀ i, i < start → big.AdmittedAt i) :
    ∀ i, i < start + (lib.fns.length - shared) → big.AdmittedAt i := by
  intro i hi
  by_cases old : i < start
  · exact prior i old
  · have eq : appendAt shared start (shared + (i - start)) = i := by
      unfold appendAt
      split <;> omega
    exact eq ▸ h.admitted ok (i := shared + (i - start)) (by omega)

end Imports

theorem Library.admitted_of_all {lib : Library} (h : ∀ i, i < lib.fns.length → lib.AdmittedAt i) : lib.Admitted := by
  intro i f run hf hr hp
  have hi : i < lib.fns.length := by
    by_cases hl : i < lib.fns.length
    · exact hl
    · rw [List.getElem?_eq_none (by omega)] at hf; cases hf
  exact h i hi f run hf hr hp

end Cert
