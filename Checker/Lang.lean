/-
The language of libraries: data, expressions, statements, and what they mean.
It knows nothing about variables, clauses or counts.
-/
namespace Cert

inductive Value where
  | int (i : Int)
  | bool (b : Bool)
  | list (a : Array Value)
deriving Repr, Inhabited

mutual
def Value.decEq : (a b : Value) → Decidable (a = b)
  | .int a, .int b => if h : a = b then isTrue (h ▸ rfl) else isFalse (by simpa using h)
  | .bool a, .bool b => if h : a = b then isTrue (h ▸ rfl) else isFalse (by simpa using h)
  | .list ⟨a⟩, .list ⟨b⟩ => match Value.decEqs a b with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (by simpa using h)
  | .int _, .bool _ | .int _, .list _ | .bool _, .int _ | .bool _, .list _
  | .list _, .int _ | .list _, .bool _ => isFalse (by simp)
def Value.decEqs : (a b : List Value) → Decidable (a = b)
  | [], [] => isTrue rfl
  | a :: as, b :: bs => match Value.decEq a b with
    | isTrue h => match Value.decEqs as bs with
      | isTrue h' => isTrue (h ▸ h' ▸ rfl)
      | isFalse h' => isFalse (by simp [h'])
    | isFalse h => isFalse (by simp [h])
  | [], _ :: _ | _ :: _, [] => isFalse (by simp)
end

/-- For the compiled program: the same object is equal without a look inside. -/
def Value.decEqFast (a b : Value) : Decidable (a = b) :=
  have h : withPtrEq a b (fun _ => @decide _ (Value.decEq a b)) (fun h => by simp [h]) = @decide _ (Value.decEq a b) := rfl
  match e : withPtrEq a b (fun _ => @decide _ (Value.decEq a b)) (fun h => by simp [h]) with
  | true => isTrue (by simpa [e] using h.symm)
  | false => isFalse (by simpa [e] using h.symm)

@[csimp] theorem Value.decEq_eq : @Value.decEq = @Value.decEqFast := by
  funext a b; exact Subsingleton.elim _ _

instance : DecidableEq Value := Value.decEq

inductive Op1 where | not | len | bit
deriving Repr, DecidableEq

inductive Op2 where | add | mul | eq | lt | and | or | get | push | cat | fill
deriving Repr, DecidableEq

/-- Reads one element. An index outside the list refuses. -/
def Value.get (a : Array Value) (i : Int) : Option Value :=
  if i < 0 then none else a[i.toNat]?

def Op1.eval : Op1 → Value → Option Value
  | .not, .bool b => some (.bool !b)
  | .len, .list a => some (.int a.size)
  | .bit, .int i => if i < 0 then none else some (.int (1 <<< i.toNat : Nat))
  | _, _ => none

def Op2.eval : Op2 → Value → Value → Option Value
  | .add, .int a, .int b => some (.int (a + b))
  | .mul, .int a, .int b => some (.int (a * b))
  | .lt, .int a, .int b => some (.bool (decide (a < b)))
  | .eq, a, b => some (.bool (decide (a = b)))
  | .and, .bool a, .bool b => some (.bool (a && b))
  | .or, .bool a, .bool b => some (.bool (a || b))
  | .and, .int a, .int b => if a < 0 ∨ b < 0 then none else some (.int (a.toNat &&& b.toNat : Nat))
  | .or, .int a, .int b => if a < 0 ∨ b < 0 then none else some (.int (a.toNat ||| b.toNat : Nat))
  | .get, .list a, .int i => Value.get a i
  | .push, .list a, v => some (.list (a.push v))
  | .cat, .list a, .list b => some (.list (a ++ b))
  | .fill, .int n, v => if n < 0 then none else some (.list (Array.replicate n.toNat v))
  | _, _, _ => none

inductive Expr where
  | const (v : Value)
  | var (slot : Nat)
  | op1 (o : Op1) (a : Expr)
  | op2 (o : Op2) (a b : Expr)
  /-- Function number `fn` of the library, for the list of arguments that `args` evaluates to. -/
  | call (fn : Nat) (args : Expr)
deriving DecidableEq

inductive Stmt where
  | skip
  | seq (a b : Stmt)
  /-- `x[i][j].. := e`, where `path` evaluates to the list of the indices, the empty one for `x := e`. -/
  | set (slot : Nat) (path e : Expr)
  | require (e : Expr)
  | ite (c : Expr) (yes no : Stmt)
  /-- `for i < bound:`, where the bound is computed once, before the first round. -/
  | loop (slot : Nat) (bound : Expr) (body : Stmt)
deriving DecidableEq

/-- The local variables of a function. The parser turns their names into numbers. -/
abbrev Env := List Value

/-- Replaces the element that a list of indices leads to. -/
def Value.put (new : Value) : List Value → Value → Option Value
  | [], _ => some new
  | .int i :: path, .list a =>
    if i < 0 then none
    else match a[i.toNat]? with
      | some old => match Value.put new path old with
        | some v => some (.list (a.setIfInBounds i.toNat v))
        | none => none
      | none => none
  | _, _ => none

/-!
Updates in place. The compiled program uses these two in place of `List.set` and `Value.put`. They
give the same (`csimp` needs that proof), but nothing else refers to an array while it changes, so it is not copied.
-/

def setInPlace {α} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, i + 1, v => x :: setInPlace xs i v

@[csimp] theorem set_eq : @List.set = @setInPlace := by
  funext α xs i v
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => cases i with
    | zero => rfl
    | succ i => simp [setInPlace, ih]

/-- An element, and the array without it. Not inlined: the compiler would move the change of the array to after the
use of the element, which would then still be shared, and copied. -/
@[noinline] def takeAt (a : Array Value) (i : Nat) : Option (Value × Array Value) :=
  match a[i]? with
  | some v => some (v, a.setIfInBounds i (.int 0))
  | none => none

@[noinline] def takeVar (env : Env) (s : Nat) : Option (Value × Env) :=
  match env[s]? with
  | some v => some (v, env.set s (.int 0))
  | none => none

def Value.putInPlace (new : Value) : List Value → Value → Option Value
  | [], _ => some new
  | .int i :: path, .list a =>
    if i < 0 then none
    else match takeAt a i.toNat with
      | some (old, a) => match Value.putInPlace new path old with
        | some v => some (.list (a.setIfInBounds i.toNat v))
        | none => none
      | none => none
  | _, _ => none

@[csimp] theorem Value.put_eq : @Value.put = @Value.putInPlace := by
  funext new path v
  induction path generalizing v with
  | nil => simp [Value.put, Value.putInPlace]
  | cons p path ih =>
    unfold Value.put Value.putInPlace takeAt
    split
    · contradiction
    · rename_i i path' a e
      cases e
      simp only [ih]
      cases a[i.toNat]? <;> simp
    · rfl

/-- `x[path] := v` -/
def update (env : Env) (s : Nat) (path : List Value) (v : Value) : Option Env :=
  match env[s]? with
  | some old => match Value.put v path old with
    | some new => some (env.set s new)
    | none => none
  | none => none

def updateInPlace (env : Env) (s : Nat) (path : List Value) (v : Value) : Option Env :=
  match takeVar env s with
  | some (old, env) => match Value.put v path old with
    | some new => some (env.set s new)
    | none => none
  | none => none

@[csimp] theorem update_eq : @update = @updateInPlace := by
  funext env s path v
  unfold update updateInPlace takeVar
  cases env[s]? <;> simp

/-- Rounds `i`, `i+1`, .., `k` of them. -/
def rounds (f : Nat → Env → Option Env) : (k i : Nat) → Env → Option Env
  | 0, _, env => some env
  | k + 1, i, env => match f i env with
    | some env => rounds f k (i + 1) env
    | none => none

/-- What the functions with the numbers 0, 1, .. do. -/
abbrev Calls := Array (List Value → Option Value)

def Expr.eval (C : Calls) (env : Env) : Expr → Option Value
  | .const v => some v
  | .var s => env[s]?
  | .op1 o a => match a.eval C env with
    | some x => o.eval x
    | none => none
  | .op2 o a b => match a.eval C env with
    | some x => match b.eval C env with
      | some y => o.eval x y
      | none => none
    | none => none
  | .call f args => match C[f]?, args.eval C env with
    | some run, some (.list vs) => run vs.toList
    | _, _ => none

def Stmt.exec (C : Calls) (env : Env) : Stmt → Option Env
  | .skip => some env
  | .seq a b => match a.exec C env with
    | some env => b.exec C env
    | none => none
  | .set s path e => match e.eval C env, path.eval C env with
    | some v, some (.list is) => update env s is.toList v
    | _, _ => none
  | .require e => match e.eval C env with
    | some (.bool true) => some env
    | _ => none
  | .ite c a b => match c.eval C env with
    | some (.bool true) => a.exec C env
    | some (.bool false) => b.exec C env
    | _ => none
  | .loop s bound body => match bound.eval C env with
    | some (.int n) => rounds (fun i env => body.exec C (env.set s (.int i))) n.toNat 0 env
    | _ => none

/-! Types -/

inductive Ty where
  | int
  | bool
  | list (t : Ty)
  /-- `fields` is made of `cons` and `nil`. `inv` is the number of the function that is the invariant: it takes
  the fields and says if they are right. The evaluator never runs it. -/
  | record (name : String) (fields : Ty) (inv : Option Nat)
  | nil
  | cons (t rest : Ty)
deriving DecidableEq

/-- For the compiled program: the same object is equal without a look inside. -/
def Ty.decEqFast (a b : Ty) : Decidable (a = b) :=
  have h : withPtrEq a b (fun _ => @decide _ (instDecidableEqTy.decEq a b)) (fun h => by simp [h]) = @decide _ (instDecidableEqTy.decEq a b) := rfl
  match e : withPtrEq a b (fun _ => @decide _ (instDecidableEqTy.decEq a b)) (fun h => by simp [h]) with
  | true => isTrue (by simpa [e] using h.symm)
  | false => isFalse (by simpa [e] using h.symm)

@[csimp] theorem Ty.decEq_eq : @instDecidableEqTy = @Ty.decEqFast := by
  funext a b; exact Subsingleton.elim _ _

/-- Checks data that a certificate writes down. Types with invariants are refused: only functions can give those. -/
def Ty.check : Ty → Value → Bool
  | .int, .int _ => true
  | .bool, .bool _ => true
  | .list t, .list xs => xs.all t.check
  | .record _ fields none, v => fields.check v
  | .nil, .list ⟨[]⟩ => true
  | .cons t rest, .list ⟨x :: xs⟩ => t.check x && rest.check (.list ⟨xs⟩)
  | _, _ => false

/-- No invariant anywhere inside: `check` can tell if data has this type. -/
def Ty.plain : Ty → Bool
  | .list t => t.plain
  | .record _ fields inv => inv.isNone && fields.plain
  | .cons t rest => t.plain && rest.plain
  | _ => true

/-- What is promised about data of a type: it has that form, and all invariants in it hold. -/
def Ty.Ok (C : Calls) : Ty → Value → Prop
  | .int, v => ∃ i, v = .int i
  | .bool, v => ∃ b, v = .bool b
  | .list t, v => ∃ xs, v = .list xs ∧ ∀ x ∈ xs, t.Ok C x
  | .record _ fields none, v => fields.Ok C v
  | .record _ fields (some i), v => fields.Ok C v ∧ ∃ run xs, C[i]? = some run ∧ v = .list xs ∧ run xs.toList = some (.bool true)
  | .nil, v => v = .list #[]
  | .cons t rest, v => ∃ x xs, v = .list ⟨x :: xs⟩ ∧ t.Ok C x ∧ rest.Ok C (.list ⟨xs⟩)

theorem Ty.check_ok {C : Calls} : ∀ {t : Ty} {v : Value}, t.check v = true → t.Ok C v
  | .int, .int i, _ => ⟨i, rfl⟩
  | .bool, .bool b, _ => ⟨b, rfl⟩
  | .list t, .list xs, h => ⟨xs, rfl, fun x hx => check_ok (Array.all_eq_true_iff_forall_mem.mp h x hx)⟩
  | .record _ fields none, v, h => check_ok (t := fields) h
  | .nil, .list ⟨[]⟩, _ => rfl
  | .cons t rest, .list ⟨x :: xs⟩, h => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    exact ⟨x, xs, rfl, check_ok h1, check_ok h2⟩

/-- It takes and gives data of certain types, and may refuse. -/
structure Fn where
  name : String
  params : List Ty
  result : Ty
  /-- How many variables it has besides the parameters. -/
  locals : Nat
  body : Stmt
  ret : Expr
deriving DecidableEq

def Fn.run (f : Fn) (C : Calls) (args : List Value) : Option Value :=
  match f.body.exec C (args ++ List.replicate f.locals (.int 0)) with
  | some env => f.ret.eval C env
  | none => none

structure Library where
  /-- Each one can call those before it, so nothing runs forever. -/
  fns : List Fn
  /-- The type of the last entry of a certificate: a record of the input and the answer. -/
  answer : Ty
deriving DecidableEq

def Library.calls (lib : Library) : Calls := lib.fns.foldl (fun C f => C.push (f.run C)) #[]

end Cert
