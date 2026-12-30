import Checker.Lang
/-
A faster way to run functions, for the compiled program only. A function is turned into closures once, and its
variables are in an array. `Fn.run_eq`: it gives the same as `Fn.run`, which is what all proofs are about.
-/
namespace Cert

set_option linter.unusedSimpArgs false

abbrev Vars := Array Value

/-- Structures, so that the compiler makes the closures once, and not again in each run. -/
structure ExprCode where
  run : Vars → Option Value
structure StmtCode where
  run : Vars → Option Vars

/-! The parts of the code. Not inlined: the compiler would move the work into the closures, to be done in each run. -/

@[noinline] def ExprCode.const (r : Option Value) : ExprCode := ⟨fun _ => r⟩
@[noinline] def ExprCode.var (s : Nat) : ExprCode := ⟨fun env => env[s]?⟩
@[noinline] def ExprCode.op1 (o : Op1) (a : ExprCode) : ExprCode := ⟨fun env => match a.run env with
  | some x => o.eval x
  | none => none⟩
@[noinline] def ExprCode.op2 (o : Op2) (a b : ExprCode) : ExprCode := ⟨fun env => match a.run env with
  | some x => match b.run env with
    | some y => o.eval x y
    | none => none
  | none => none⟩
/- The same for the most frequent operators, which then need not be looked at in each run. -/
@[noinline] def ExprCode.add (a b : ExprCode) : ExprCode := ⟨fun env => match a.run env with
  | some x => match b.run env with
    | some y => Op2.add.eval x y
    | none => none
  | none => none⟩
@[noinline] def ExprCode.mul (a b : ExprCode) : ExprCode := ⟨fun env => match a.run env with
  | some x => match b.run env with
    | some y => Op2.mul.eval x y
    | none => none
  | none => none⟩
@[noinline] def ExprCode.get (a b : ExprCode) : ExprCode := ⟨fun env => match a.run env with
  | some x => match b.run env with
    | some y => Op2.get.eval x y
    | none => none
  | none => none⟩
@[noinline] def ExprCode.eq (a b : ExprCode) : ExprCode := ⟨fun env => match a.run env with
  | some x => match b.run env with
    | some y => Op2.eq.eval x y
    | none => none
  | none => none⟩
@[noinline] def ExprCode.call (f : List Value → Option Value) (args : ExprCode) : ExprCode :=
  ⟨fun env => match args.run env with
    | some (.list vs) => f vs.toList
    | _ => none⟩

def Expr.fast (C : Calls) : Expr → ExprCode
  | .const v => .const (some v)
  | .var s => .var s
  | .op1 o a => .op1 o (a.fast C)
  | .op2 .add a b => .add (a.fast C) (b.fast C)
  | .op2 .mul a b => .mul (a.fast C) (b.fast C)
  | .op2 .get a b => .get (a.fast C) (b.fast C)
  | .op2 .eq a b => .eq (a.fast C) (b.fast C)
  | .op2 o a b => .op2 o (a.fast C) (b.fast C)
  | .call f args => match C[f]? with
    | some run => .call run (args.fast C)
    | none => .const none

theorem Expr.fast_eq (C : Calls) (env : Vars) : ∀ e : Expr, (e.fast C).run env = e.eval C env.toList
  | .const _ => rfl
  | .var s => by simp [Expr.fast, ExprCode.var, Expr.eval]
  | .op1 o a => by
    simp only [Expr.fast, ExprCode.op1, Expr.eval, Expr.fast_eq C env a]
    cases a.eval C env.toList <;> rfl
  | .op2 o a b => by
    cases o <;> simp only [Expr.fast, ExprCode.op2, ExprCode.add, ExprCode.mul, ExprCode.get, ExprCode.eq, Expr.eval,
      Expr.fast_eq C env a, Expr.fast_eq C env b] <;>
      cases a.eval C env.toList <;> (try rfl) <;> cases b.eval C env.toList <;> rfl
  | .call f args => by
    simp only [Expr.fast, Expr.eval]
    cases C[f]? with
    | none => rfl
    | some run =>
      simp only [ExprCode.call, Expr.fast_eq C env args]
      cases args.eval C env.toList with
      | none => rfl
      | some v => cases v <;> rfl

/-- `x[path] := v` -/
def updateFast (env : Vars) (s : Nat) (path : List Value) (v : Value) : Option Vars :=
  match path with
  | [] => if s < env.size then some (env.setIfInBounds s v) else none
  | path => match takeAt env s with
    | some (old, env) => match Value.put v path old with
      | some new => some (env.setIfInBounds s new)
      | none => none
    | none => none

theorem updateFast_eq (env : Vars) (s path v) :
    (updateFast env s path v).map (·.toList) = update env.toList s path v := by
  unfold updateFast update takeAt
  cases path with
  | nil =>
    by_cases h : s < env.size
    · simp [h, Value.put]
    · simp [h]
  | cons p ps =>
    simp only [Array.getElem?_toList]
    cases env[s]? with
    | none => rfl
    | some old =>
      simp only []
      cases Value.put v (p :: ps) old <;> simp

/-- `x := push(x, v)`. The list is changed in place. -/
def pushFast (env : Vars) (s : Nat) (v : Value) : Option Vars :=
  match takeAt env s with
  | some (.list a, env) => some (env.setIfInBounds s (.list (a.push v)))
  | _ => none

theorem pushFast_eq (env : Vars) (s v) : (pushFast env s v).map (·.toList) =
    match env.toList[s]? with
    | some x => match Op2.push.eval x v with
      | some x => update env.toList s [] x
      | none => none
    | none => none := by
  unfold pushFast takeAt update
  simp only [Array.getElem?_toList]
  cases h : env[s]? with
  | none => rfl
  | some x => cases x <;> cases v <;> simp [Op2.eval, Value.put]

def roundsFast (f : Vars → Option Vars) (s : Nat) : (k i : Nat) → Vars → Option Vars
  | 0, _, env => some env
  | k + 1, i, env => match f (env.setIfInBounds s (.int i)) with
    | some env => roundsFast f s k (i + 1) env
    | none => none

@[noinline] def StmtCode.skip : StmtCode := ⟨some⟩
@[noinline] def StmtCode.seq (a b : StmtCode) : StmtCode := ⟨fun env => match a.run env with
  | some env => b.run env
  | none => none⟩
@[noinline] def StmtCode.set (s : Nat) (path e : ExprCode) : StmtCode := ⟨fun env => match e.run env with
  | some v => match path.run env with
    | some (.list is) => updateFast env s is.toList v
    | _ => none
  | none => none⟩
@[noinline] def StmtCode.push (s : Nat) (e : ExprCode) : StmtCode := ⟨fun env => match e.run env with
  | some v => pushFast env s v
  | none => none⟩
@[noinline] def StmtCode.require (e : ExprCode) : StmtCode := ⟨fun env => match e.run env with
  | some (.bool true) => some env
  | _ => none⟩
@[noinline] def StmtCode.ite (c : ExprCode) (a b : StmtCode) : StmtCode := ⟨fun env => match c.run env with
  | some (.bool true) => a.run env
  | some (.bool false) => b.run env
  | _ => none⟩
@[noinline] def StmtCode.loop (s : Nat) (bound : ExprCode) (body : StmtCode) : StmtCode :=
  ⟨fun env => match bound.run env with
    | some (.int n) => roundsFast body.run s n.toNat 0 env
    | _ => none⟩

/-- The `e` of `x := push(x, e)` -/
def pushes (s : Nat) : (path e : Expr) → Option Expr
  | .const (.list ⟨[]⟩), .op2 .push (.var t) e => if s = t then some e else none
  | _, _ => none

theorem pushes_eq {s path e e'} (h : pushes s path e = some e') : path = .const (.list #[]) ∧ e = .op2 .push (.var s) e' := by
  unfold pushes at h
  split at h
  · split at h
    · rename_i t _ e; cases h; subst e; exact ⟨rfl, rfl⟩
    · cases h
  · cases h

def Stmt.fast (C : Calls) : Stmt → StmtCode
  | .skip => .skip
  | .seq a b => .seq (a.fast C) (b.fast C)
  | .set s path e => match pushes s path e with
    | some e => .push s (e.fast C)
    | none => .set s (path.fast C) (e.fast C)
  | .require e => .require (e.fast C)
  | .ite c a b => .ite (c.fast C) (a.fast C) (b.fast C)
  | .loop s bound body => .loop s (bound.fast C) (body.fast C)

theorem roundsFast_eq {f : Vars → Option Vars} {g : Env → Option Env}
    (h : ∀ env, (f env).map (·.toList) = g env.toList) (s : Nat) : ∀ k i env,
    (roundsFast f s k i env).map (·.toList) = rounds (fun i env => g (env.set s (.int i))) k i env.toList
  | 0, _, _ => rfl
  | k + 1, i, env => by
    unfold roundsFast rounds
    have := h (env.setIfInBounds s (.int i))
    rw [Array.toList_setIfInBounds] at this
    rw [← this]
    cases f (env.setIfInBounds s (.int i)) with
    | none => rfl
    | some e => exact roundsFast_eq h s k (i + 1) e

theorem Stmt.fast_eq (C : Calls) : ∀ (s : Stmt) (env : Vars), ((s.fast C).run env).map (·.toList) = s.exec C env.toList
  | .skip, _ => rfl
  | .seq a b, env => by
    simp only [Stmt.fast, StmtCode.seq, StmtCode.set, StmtCode.require, StmtCode.ite, StmtCode.loop, Stmt.exec, ← Stmt.fast_eq C a env]
    cases (a.fast C).run env with
    | none => rfl
    | some e => exact Stmt.fast_eq C b e
  | .set s path e, env => by
    unfold Stmt.fast
    split
    · rename_i e' h
      obtain ⟨rfl, rfl⟩ := pushes_eq h
      simp only [StmtCode.push, Stmt.exec, Expr.eval, Expr.fast_eq]
      cases e'.eval C env.toList with
      | none => cases env.toList[s]? <;> rfl
      | some v =>
        refine (pushFast_eq env s v).trans ?_
        cases env.toList[s]? with
        | none => rfl
        | some x => dsimp only; cases Op2.push.eval x v <;> rfl
    simp only [Stmt.fast, StmtCode.seq, StmtCode.set, StmtCode.require, StmtCode.ite, StmtCode.loop, Stmt.exec, Expr.fast_eq]
    cases e.eval C env.toList with
    | none => rfl
    | some v =>
      cases path.eval C env.toList with
      | none => rfl
      | some p => cases p with
        | list is => exact updateFast_eq env s is.toList v
        | _ => rfl
  | .require e, env => by
    simp only [Stmt.fast, StmtCode.seq, StmtCode.set, StmtCode.require, StmtCode.ite, StmtCode.loop, Stmt.exec, Expr.fast_eq]
    match e.eval C env.toList with
    | none | some (.int _) | some (.list _) | some (.bool false) | some (.bool true) => rfl
  | .ite c a b, env => by
    simp only [Stmt.fast, StmtCode.seq, StmtCode.set, StmtCode.require, StmtCode.ite, StmtCode.loop, Stmt.exec, Expr.fast_eq]
    match c.eval C env.toList with
    | none | some (.int _) | some (.list _) => rfl
    | some (.bool true) => exact Stmt.fast_eq C a env
    | some (.bool false) => exact Stmt.fast_eq C b env
  | .loop s bound body, env => by
    simp only [Stmt.fast, StmtCode.seq, StmtCode.set, StmtCode.require, StmtCode.ite, StmtCode.loop, Stmt.exec, Expr.fast_eq]
    match bound.eval C env.toList with
    | none | some (.bool _) | some (.list _) => rfl
    | some (.int n) => exact roundsFast_eq (g := fun env => body.exec C env) (Stmt.fast_eq C body) s n.toNat 0 env

structure FnCode where
  run : List Value → Option Value

@[noinline] def FnCode.make (body : StmtCode) (ret : ExprCode) (zeros : List Value) : FnCode :=
  ⟨fun args => match body.run (args ++ zeros).toArray with
    | some env => ret.run env
    | none => none⟩

def Fn.fast (f : Fn) (C : Calls) : FnCode :=
  .make (f.body.fast C) (f.ret.fast C) (List.replicate f.locals (.int 0))

theorem Fn.fast_eq (f : Fn) (C : Calls) : (f.fast C).run = f.run C := by
  funext args
  unfold Fn.run Fn.fast FnCode.make
  have := Stmt.fast_eq C f.body (args ++ List.replicate f.locals (Value.int 0)).toArray
  rw [List.toList_toArray] at this
  rw [← this]
  dsimp only
  cases (f.body.fast C).run (args ++ List.replicate f.locals (Value.int 0)).toArray with
  | none => rfl
  | some env => exact Expr.fast_eq C env f.ret

def Library.callsFast (lib : Library) : Calls := lib.fns.foldl (fun C f => C.push (f.fast C).run) #[]

@[csimp] theorem Library.calls_eq : @Library.calls = @Library.callsFast := by
  funext lib
  simp only [Library.calls, Library.callsFast, Fn.fast_eq]

end Cert
