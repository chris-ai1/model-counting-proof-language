import Checker.Fast
import Checker.Stream
/-
What compiled functions are made of, for `compile_library`. Variables are Lean variables of the types `Int`, `Nat`, `Bool`, `Array Value`,
or `Value`. Compiled code may give up (`none`) at any time: then the function is evaluated as usual. So all that has to be proven is that a
result of the code is the one of the function.
-/
namespace Cert.Compiled

set_option linter.unusedSimpArgs false

/-! The code -/

@[inline] def bindO {α β : Type} (x : Option α) (k : α → Option β) : Option β := match x with
  | some a => k a
  | none => none

@[inline] def asInt : Value → Option Int | .int i => some i | _ => none
@[inline] def toNat (i : Int) : Option Nat := if i < 0 then none else some i.toNat
@[inline] def asNat : Value → Option Nat | .int i => toNat i | _ => none
@[inline] def asBool : Value → Option Bool | .bool b => some b | _ => none
@[inline] def asList : Value → Option (Array Value) | .list a => some a | _ => none
@[inline] def natInt (n : Nat) : Option Int := some (Int.ofNat n)

/-- How a natural number is written as data -/
abbrev natV (n : Nat) : Value := .int (Int.ofNat n)
abbrev same (v : Value) : Value := v

@[inline] def boxInt (i : Int) : Option Value := some (.int i)
@[inline] def boxNat (n : Nat) : Option Value := some (natV n)
@[inline] def boxBool (b : Bool) : Option Value := some (.bool b)
@[inline] def boxList (a : Array Value) : Option Value := some (.list a)

@[inline] def addI (a b : Int) : Option Int := some (a + b)
@[inline] def subI (a b : Int) : Option Int := some (a - b)
@[inline] def addN (a b : Nat) : Option Nat := some (a + b)
@[inline] def mulI (a b : Int) : Option Int := some (a * b)
@[inline] def mulN (a b : Nat) : Option Nat := some (a * b)
@[inline] def shlN (a b : Nat) : Option Nat := some (a <<< b)
@[inline] def shlI (a : Int) (b : Nat) : Option Int :=
  some (if a < 0 then -((((-a).toNat <<< b : Nat)) : Int) else ((a.toNat <<< b : Nat) : Int))
@[inline] def ltI (a b : Int) : Option Bool := some (decide (a < b))
@[inline] def ltN (a b : Nat) : Option Bool := some (decide (a < b))
@[inline] def eqI (a b : Int) : Option Bool := some (decide (a = b))
@[inline] def eqN (a b : Nat) : Option Bool := some (decide (a = b))
@[inline] def eqB (a b : Bool) : Option Bool := some (decide (a = b))
@[inline] def eqV (a b : Value) : Option Bool := some (decide (a = b))
/-- The same array is equal without a look inside. -/
@[noinline] def sameList (a b : Array Value) : Bool :=
  withPtrEq a b (fun _ => decide (Value.list a = Value.list b)) (fun h => by simp [h])
@[inline] def eqL (a b : Array Value) : Option Bool := some (sameList a b)
@[inline] def andB (a b : Bool) : Option Bool := some (a && b)
@[inline] def orB (a b : Bool) : Option Bool := some (a || b)
@[inline] def andN (a b : Nat) : Option Nat := some (a &&& b)
@[inline] def orN (a b : Nat) : Option Nat := some (a ||| b)
@[inline] def notB (a : Bool) : Option Bool := some !a
@[inline] def lenL (a : Array Value) : Option Nat := some a.size
@[inline] def bitN (i : Nat) : Option Nat := some (1 <<< i)
@[inline] def getN (a : Array Value) (i : Nat) : Option Value := if h : i < a.size then some a[i] else none
@[inline] def getI (a : Array Value) (i : Int) : Option Value := if i < 0 then none else getN a i.toNat
@[inline] def pushL (a : Array Value) (v : Value) : Option (Array Value) := some (a.push v)
@[inline] def catL (a b : Array Value) : Option (Array Value) := some (a ++ b)
@[inline] def fillN (n : Nat) (v : Value) : Option (Array Value) := some (Array.replicate n v)
@[inline] def putN (a : Array Value) (i : Nat) (v : Value) : Option (Array Value) :=
  if h : i < a.size then some (a.set i v) else none
@[inline] def putI (a : Array Value) (i : Int) (v : Value) : Option (Array Value) := if i < 0 then none else putN a i.toNat v

/-- For nested assignments, reuse the evaluator's bounds checks and verified in-place update. -/
@[inline] def putPath (a path : Array Value) (v : Value) : Option (Array Value) :=
  bindO (Value.put v path.toList (.list a)) asList

/- What comes after a condition is a function, so that it does not run before. -/
@[inline] def guardB {β : Type} (b : Bool) (k : Unit → Option β) : Option β := match b with
  | true => k ()
  | false => none
@[inline] def iteB {β : Type} (b : Bool) (x y : Unit → Option β) : Option β := match b with
  | true => x ()
  | false => y ()
@[specialize] def iter {σ : Type} (f : Nat → σ → Option σ) : (k i : Nat) → σ → Option σ
  | 0, _, s => some s
  | k + 1, i, s => match f i s with
    | some s => iter f k (i + 1) s
    | none => none

/-! Expressions -/

/-- If the code `x` has a result, then `y` is the same as data. -/
def Gives {α : Type} (x : Option α) (i : α → Value) (y : Option Value) : Prop := ∀ a, x = some a → y = some (i a)

theorem Gives.pure {α : Type} {t : α} {i : α → Value} {y} (h : y = some (i t)) : Gives (some t) i y := by
  intro a e; cases e; exact h

theorem bindO_some {α β : Type} {x : Option α} {k : α → Option β} {r} (h : bindO x k = some r) : ∃ a, x = some a ∧ k a = some r := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

theorem Gives.bind {α β : Type} {x : Option α} {i : α → Value} {y} {k : α → Option β} {j : β → Value} {z}
    (hx : Gives x i y) (hk : ∀ a, y = some (i a) → Gives (k a) j z) : Gives (bindO x k) j z := by
  intro r h
  obtain ⟨a, h1, h2⟩ := bindO_some h
  exact hk a (hx a h1) r h2

/-- The same data, as a Lean value of another type -/
theorem Gives.as {α β : Type} {x : Option α} {i : α → Value} {y} {k : α → Option β} {j : β → Value}
    (hx : Gives x i y) (hk : ∀ a, Gives (k a) j (some (i a))) : Gives (bindO x k) j y :=
  hx.bind fun a h => by rw [h]; exact hk a

variable {C : Calls} {env : Env}

theorem Gives.op1 {α β : Type} {x : Option α} {i : α → Value} {f : α → Option β} {j : β → Value} {o e}
    (hx : Gives x i (e.eval C env)) (h : ∀ a, Gives (f a) j (Op1.eval o (i a))) :
    Gives (bindO x f) j ((Expr.op1 o e).eval C env) :=
  hx.bind fun a e => by simp only [Expr.eval, e]; exact h a

theorem Gives.op2 {α β γ : Type} {x : Option α} {y : Option β} {i : α → Value} {j : β → Value} {f : α → β → Option γ} {k : γ → Value} {o a b}
    (hx : Gives x i (a.eval C env)) (hy : Gives y j (b.eval C env)) (h : ∀ a b, Gives (f a b) k (Op2.eval o (i a) (j b))) :
    Gives (bindO x fun a => bindO y fun b => f a b) k ((Expr.op2 o a b).eval C env) :=
  hx.bind fun u e => hy.bind fun v e' => by simp only [Expr.eval, e, e']; exact h u v

/-- `a - b` is written `a + -1 * b`. -/
theorem Gives.sub {x y : Option Int} {a b}
    (hx : Gives x .int (a.eval C env)) (hy : Gives y .int (b.eval C env)) :
    Gives (bindO x fun a => bindO y fun b => subI a b) .int
      ((Expr.op2 .add a (.op2 .mul (.const (.int (-1))) b)).eval C env) :=
  hx.bind fun u e => hy.bind fun v e' => by
    simp only [Expr.eval, e, e', Op2.eval]
    exact .pure (by congr 2; omega)

/-- `a * bit(b)` is a shift, which takes time for the size of the result, where a product of big numbers takes more. -/
theorem Gives.shl {x y : Option Nat} {a b}
    (hx : Gives x natV (a.eval C env)) (hy : Gives y natV (b.eval C env)) :
    Gives (bindO x fun a => bindO y fun b => shlN a b) natV ((Expr.op2 .mul a (.op1 .bit b)).eval C env) :=
  hx.bind fun u e => hy.bind fun v e' => by
    simp only [Expr.eval, e, e']
    have hb : Op1.eval .bit (natV v) = some (.int (2 ^ v : Nat)) := by
      simp [Op1.eval, natV, show ¬ ((v : Nat) : Int) < 0 by omega, Nat.one_shiftLeft]
    rw [hb]
    exact .pure (by simp [Op2.eval, natV, shlN, Nat.shiftLeft_eq])

theorem Gives.shlI {x : Option Int} {y : Option Nat} {a b}
    (hx : Gives x .int (a.eval C env)) (hy : Gives y natV (b.eval C env)) :
    Gives (bindO x fun a => bindO y fun b => shlI a b) .int ((Expr.op2 .mul a (.op1 .bit b)).eval C env) :=
  hx.bind fun u e => hy.bind fun v e' => by
    simp only [Expr.eval, e, e']
    have hb : Op1.eval .bit (natV v) = some (.int (2 ^ v : Nat)) := by
      simp [Op1.eval, natV, show ¬ ((v : Nat) : Int) < 0 by omega, Nat.one_shiftLeft]
    rw [hb]
    refine .pure ?_
    simp only [Op2.eval, shlI, Nat.shiftLeft_eq]
    split
    · have : ((-u).toNat : Int) = -u := Int.toNat_of_nonneg (by omega)
      push_cast [this]; rw [Int.neg_mul, Int.neg_neg]
    · have : (u.toNat : Int) = u := Int.toNat_of_nonneg (by omega)
      push_cast [this]; rfl

theorem push_eval {a b : Expr} {xs v} (h : a.eval C env = some (.list xs)) (h' : b.eval C env = some v) :
    (Expr.op2 .push a b).eval C env = some (.list (xs.push v)) := by
  simp only [Expr.eval, h, h']; cases v <;> rfl

theorem Gives.call {β : Type} {x : Option β} {j : β → Value} {f args run xs} (hc : C[f]? = some run)
    (ha : args.eval C env = some (.list xs)) (h : Gives x j (run xs.toList)) : Gives x j ((Expr.call f args).eval C env) := by
  simp only [Expr.eval, hc, ha]; exact h

/-! Each operator -/

theorem asInt_ok (v) : Gives (asInt v) .int (some (same v)) := by cases v <;> intro a h <;> cases h; rfl
theorem toNat_ok (i) : Gives (toNat i) natV (some (.int i)) := by
  intro a h; unfold toNat at h; split at h <;> cases h
  simp only [natV, Int.ofNat_eq_natCast, Option.some.injEq, Value.int.injEq]; omega
theorem asNat_ok (v) : Gives (asNat v) natV (some (same v)) := by cases v with
  | int i => exact toNat_ok i
  | _ => intro a h; cases h
theorem asBool_ok (v) : Gives (asBool v) .bool (some (same v)) := by cases v <;> intro a h <;> cases h; rfl
theorem asList_ok (v) : Gives (asList v) .list (some (same v)) := by cases v <;> intro a h <;> cases h; rfl
theorem natInt_ok (n) : Gives (natInt n) .int (some (natV n)) := .pure rfl
theorem boxInt_ok (i) : Gives (boxInt i) same (some (.int i)) := .pure rfl
theorem boxNat_ok (i) : Gives (boxNat i) same (some (natV i)) := .pure rfl
theorem boxBool_ok (i) : Gives (boxBool i) same (some (.bool i)) := .pure rfl
theorem boxList_ok (i) : Gives (boxList i) same (some (.list i)) := .pure rfl

theorem addI_ok (a b) : Gives (addI a b) .int (Op2.eval .add (.int a) (.int b)) := .pure rfl
theorem addN_ok (a b) : Gives (addN a b) natV (Op2.eval .add (natV a) (natV b)) := .pure rfl
theorem mulI_ok (a b) : Gives (mulI a b) .int (Op2.eval .mul (.int a) (.int b)) := .pure rfl
theorem mulN_ok (a b) : Gives (mulN a b) natV (Op2.eval .mul (natV a) (natV b)) := .pure rfl
theorem ltI_ok (a b) : Gives (ltI a b) .bool (Op2.eval .lt (.int a) (.int b)) := .pure rfl
theorem ltN_ok (a b) : Gives (ltN a b) .bool (Op2.eval .lt (natV a) (natV b)) := .pure (by simp [Op2.eval])
theorem eqI_ok (a b) : Gives (eqI a b) .bool (Op2.eval .eq (.int a) (.int b)) := .pure (by simp [Op2.eval])
theorem eqN_ok (a b) : Gives (eqN a b) .bool (Op2.eval .eq (natV a) (natV b)) := .pure (by simp [Op2.eval, Int.ofNat_inj])
theorem eqB_ok (a b) : Gives (eqB a b) .bool (Op2.eval .eq (.bool a) (.bool b)) := .pure (by simp [Op2.eval])
theorem eqL_ok (a b) : Gives (eqL a b) .bool (Op2.eval .eq (.list a) (.list b)) := .pure rfl
theorem eqV_ok (a b) : Gives (eqV a b) .bool (Op2.eval .eq (same a) (same b)) := .pure (by cases a <;> cases b <;> rfl)
theorem andB_ok (a b) : Gives (andB a b) .bool (Op2.eval .and (.bool a) (.bool b)) := .pure rfl
theorem orB_ok (a b) : Gives (orB a b) .bool (Op2.eval .or (.bool a) (.bool b)) := .pure rfl
theorem andN_ok (a b) : Gives (andN a b) natV (Op2.eval .and (natV a) (natV b)) := .pure (by
  simp [Op2.eval, natV, show ¬ (a : Int) < 0 by omega, show ¬ (b : Int) < 0 by omega])
theorem orN_ok (a b) : Gives (orN a b) natV (Op2.eval .or (natV a) (natV b)) := .pure (by
  simp [Op2.eval, natV, show ¬ (a : Int) < 0 by omega, show ¬ (b : Int) < 0 by omega])
theorem notB_ok (a) : Gives (notB a) .bool (Op1.eval .not (.bool a)) := .pure rfl
theorem lenL_ok (a) : Gives (lenL a) natV (Op1.eval .len (.list a)) := .pure rfl
theorem bitN_ok (a) : Gives (bitN a) natV (Op1.eval .bit (natV a)) := .pure (by
  simp [Op1.eval, natV, show ¬ (a : Int) < 0 by omega])
theorem getI_ok (a i) : Gives (getI a i) same (Op2.eval .get (.list a) (.int i)) := by
  intro v h
  unfold getI at h
  split at h <;> try contradiction
  unfold getN at h
  split at h <;> cases h
  rename_i h0 h1
  simp [Op2.eval, Value.get, h0, h1]
theorem getN_ok (a i) : Gives (getN a i) same (Op2.eval .get (.list a) (natV i)) := by
  intro v h
  unfold getN at h
  split at h <;> cases h
  rename_i h1
  simp [Op2.eval, Value.get, natV, h1, show ¬ (i : Int) < 0 by omega]
theorem pushL_ok (a v) : Gives (pushL a v) .list (Op2.eval .push (.list a) (same v)) := .pure (by cases v <;> rfl)
theorem catL_ok (a b) : Gives (catL a b) .list (Op2.eval .cat (.list a) (.list b)) := .pure rfl
theorem fillN_ok (n v) : Gives (fillN n v) .list (Op2.eval .fill (natV n) (same v)) := .pure (by
  simp [Op2.eval, natV, show ¬ (n : Int) < 0 by omega])

/-! Statements -/

/-- If the code `x` has a result `r`, then the statement whose result is `m` does not refuse, and leads to variables with `Q r`. -/
def Good {β : Type} (x : Option β) (m : Option Env) (Q : β → Env → Prop) : Prop := ∀ r, x = some r → ∃ e, m = some e ∧ Q r e

/-- The same for the rest of the code, from the variables `env` on -/
def Rest {β : Type} (x : Option β) (env : Env) (Q : β → Env → Prop) : Prop := ∀ r, x = some r → Q r env

theorem Good.skip {β : Type} {x : Option β} {Q} (h : Rest x env Q) : Good x (Stmt.skip.exec C env) Q := fun r e => ⟨env, rfl, h r e⟩

theorem Good.seq {β : Type} {x : Option β} {Q} {a b : Stmt} (h : Good x (a.exec C env) (fun r e => ∃ e', b.exec C e = some e' ∧ Q r e')) :
    Good x ((Stmt.seq a b).exec C env) Q := by
  intro r e
  obtain ⟨e1, h1, h2⟩ := h r e
  simpa only [Stmt.exec, h1] using h2

theorem Good.set {α β : Type} {x : Option α} {i : α → Value} {K : α → Option β} {Q} {s e} (old : Value) (hs : env[s]? = some old)
    (hx : Gives x i (e.eval C env)) (hk : ∀ a, Rest (K a) (env.set s (i a)) Q) :
    Good (bindO x K) ((Stmt.set s (.const (.list #[])) e).exec C env) Q := by
  intro r h
  obtain ⟨a, h1, h2⟩ := bindO_some h
  refine ⟨_, ?_, hk a r h2⟩
  simp only [Stmt.exec, hx a h1, Expr.eval, update, hs, Value.put]

theorem Good.putPath {ι β : Type} {x : Option Value} {y : Option ι} {path : ι → Array Value} {a : Array Value}
    {put : Array Value → ι → Value → Option (Array Value)} {K : Array Value → Option β} {Q} {s p e}
    (hput : ∀ a j v b, put a j v = some b → Value.put v (path j).toList (.list a) = some (.list b))
    (hs : env[s]? = some (.list a)) (hx : Gives x same (e.eval C env))
    (hy : Gives y (fun j => .list (path j)) (p.eval C env))
    (hk : ∀ b, Rest (K b) (env.set s (.list b)) Q) :
    Good (bindO x fun v => bindO y fun j => bindO (put a j v) K) ((Stmt.set s p e).exec C env) Q := by
  intro r h
  obtain ⟨v, h1, h⟩ := bindO_some h
  obtain ⟨j, h2, h⟩ := bindO_some h
  obtain ⟨b, h3, h⟩ := bindO_some h
  refine ⟨_, ?_, hk b r h⟩
  simp only [Stmt.exec, hx v h1, hy j h2, update, hs, hput _ _ _ _ h3]

theorem putPath_ok (a path : Array Value) (v : Value) (b) (h : putPath a path v = some b) :
    Value.put v path.toList (.list a) = some (.list b) := by
  obtain ⟨w, hw, h⟩ := bindO_some h
  cases w <;> simp_all [asList]

/-- A single index needs no path allocation. -/
theorem Good.put {ι β : Type} {x : Option Value} {y : Option ι} {i : ι → Value} {a : Array Value} {put : Array Value → ι → Value → Option (Array Value)}
    {K : Array Value → Option β} {Q} {s p e}
    (hput : ∀ a j v b, put a j v = some b → Value.put v [i j] (.list a) = some (.list b))
    (hs : env[s]? = some (.list a)) (hx : Gives x same (e.eval C env)) (hy : Gives y i (p.eval C env))
    (hk : ∀ b, Rest (K b) (env.set s (.list b)) Q) :
    Good (bindO x fun v => bindO y fun j => bindO (put a j v) K) ((Stmt.set s (.op2 .push (.const (.list #[])) p) e).exec C env) Q :=
  Good.putPath (path := fun j => #[i j]) hput hs hx
    (fun j h => (push_eval (xs := #[]) rfl (hy j h)).trans rfl) hk

theorem putI_ok (a : Array Value) (i : Int) (v : Value) (b) (h : putI a i v = some b) :
    Value.put v [.int i] (.list a) = some (.list b) := by
  unfold putI at h
  split at h <;> try contradiction
  unfold putN at h
  split at h <;> cases h
  rename_i h0 h1
  simp [Value.put, h0, h1, Array.setIfInBounds]
theorem putN_ok (a : Array Value) (i : Nat) (v : Value) (b) (h : putN a i v = some b) :
    Value.put v [natV i] (.list a) = some (.list b) :=
  putI_ok a i v b (by simpa [putI, show ¬ (i : Int) < 0 by omega] using h)

theorem Good.require {β : Type} {x : Option Bool} {K : Option β} {Q} {e} (hx : Gives x .bool (e.eval C env)) (hk : Rest K env Q) :
    Good (bindO x fun b => guardB b fun _ => K) ((Stmt.require e).exec C env) Q := by
  intro r h
  obtain ⟨a, h1, h2⟩ := bindO_some h
  cases a with
  | false => cases h2
  | true => exact ⟨env, by simp only [Stmt.exec, hx _ h1], hk r h2⟩

/-- What is known about the variables after a branch or a round: `s` has some of them, and `w` those that nothing is known about. -/
def Known {σ : Type} (E : σ → Env → Env) (s : σ) (e : Env) : Prop := ∃ w, e = E s w

theorem Good.ite {σ β : Type} {x : Option Bool} {A B : Option σ} {K : σ → Option β} {Q} {c a b} (E : σ → Env → Env)
    (hx : Gives x .bool (c.eval C env)) (ha : Good A (a.exec C env) (Known E)) (hb : Good B (b.exec C env) (Known E))
    (hk : ∀ s w, Rest (K s) (E s w) Q) :
    Good (bindO x fun c => bindO (iteB c (fun _ => A) fun _ => B) K) ((Stmt.ite c a b).exec C env) Q := by
  intro r h
  obtain ⟨t, h1, h'⟩ := bindO_some h
  obtain ⟨s, h2, h3⟩ := bindO_some h'
  cases t with
  | true =>
    obtain ⟨_, he, w, rfl⟩ := ha s h2
    exact ⟨_, by simp only [Stmt.exec, hx _ h1, he], hk s w r h3⟩
  | false =>
    obtain ⟨_, he, w, rfl⟩ := hb s h2
    exact ⟨_, by simp only [Stmt.exec, hx _ h1, he], hk s w r h3⟩

theorem iter_good {σ : Type} {f : Nat → σ → Option σ} {g : Nat → Env → Option Env} (E : σ → Env → Env)
    (h : ∀ i s w, Good (f i s) (g i (E s w)) (Known E)) :
    ∀ k i s w, Good (iter f k i s) (rounds g k i (E s w)) (Known E)
  | 0, _, s, w => fun r e => by cases e; exact ⟨_, rfl, w, rfl⟩
  | k + 1, i, s, w => fun r e => by
    unfold iter at e
    split at e <;> try contradiction
    rename_i s' hs
    obtain ⟨_, he, w', rfl⟩ := h i s w s' hs
    obtain ⟨e', h1, h2⟩ := iter_good E h k (i + 1) s' w' r e
    exact ⟨e', by simp only [rounds, he, h1], h2⟩

theorem Good.loop {σ β : Type} {x : Option Nat} {f : Nat → σ → Option σ} {s0 : σ} {K : σ → Option β} {Q} {v b t} (E : σ → Env → Env)
    (h0 : env = E s0 env) (hx : Gives x natV (b.eval C env))
    (hf : ∀ i s w, Good (f i s) (t.exec C ((E s w).set v (natV i))) (Known E)) (hk : ∀ s w, Rest (K s) (E s w) Q) :
    Good (bindO x fun n => bindO (iter f n 0 s0) K) ((Stmt.loop v b t).exec C env) Q := by
  intro r h
  obtain ⟨n, h1, h⟩ := bindO_some h
  obtain ⟨s, h2, h⟩ := bindO_some h
  obtain ⟨_, he, w, rfl⟩ := iter_good (g := fun i env => t.exec C (env.set v (.int i))) E hf n 0 s0 env s h2
  refine ⟨_, ?_, hk s w r h⟩
  rw [← h0] at he
  simp only [Stmt.exec, hx n h1]
  exact he

theorem leave_ok {σ : Type} {E : σ → Env → Env} {s : σ} {env : Env} {r : σ} (he : env = E s env) (h : some s = some r) : Known E r env := by
  cases h; exact ⟨env, he⟩

/-! Functions -/

@[inline] def some' (v : Value) : Option Value := some v
theorem some'_ok (v) : Gives (some' v) same (some (same v)) := .pure rfl

theorem Gives.none {β : Type} {j : β → Value} {y} : Gives (Option.none) j y := by intro a h; cases h

/-- An argument, as a Lean variable -/
theorem Gives.arg {α : Type} {x : Option α} {i : α → Value} {v : Value} {k : α → Option Value} {z : Value → Option Value}
    (hx : Gives x i (some v)) (hk : ∀ a, Gives (k a) same (z (i a))) : Gives (bindO x k) same (z v) := by
  intro r h
  obtain ⟨a, h1, h2⟩ := bindO_some h
  cases hx a h1
  exact hk a r h2

theorem cons_congr {α : Type} {a b : α} {as bs : List α} (h : a = b) (h' : as = bs) : a :: as = b :: bs := by rw [h, h']

theorem Gives.fn {β : Type} {x : Option β} {j : β → Value} {f : Fn} {args : List Value}
    (h : Good x (f.body.exec C (args ++ List.replicate f.locals (.int 0))) (fun r e => f.ret.eval C e = some (j r))) :
    Gives x j (f.run C args) := by
  intro r e
  obtain ⟨e', h1, h2⟩ := h r e
  simp only [Fn.run, h1, h2]

/-- The compiled code, and the evaluator if it gives up. -/
@[inline] def orElse (code slow : List Value → Option Value) (args : List Value) : Option Value := match code args with
  | some v => some v
  | none => slow args

theorem orElse_eq {code slow : List Value → Option Value} {run} (hs : slow = run) (h : ∀ args, Gives (code args) same (run args)) :
    orElse code slow = run := by
  funext args
  unfold orElse
  split
  · rename_i v e; exact (h args v e).symm
  · rw [hs]

end Cert.Compiled
