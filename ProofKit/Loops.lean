import Checker.Lang
/-
How to prove things about functions of a library: the rule for loops, and facts about lists as data.
-/
namespace Cert

/-- If each round keeps `I`, it holds after the loop. -/
theorem rounds_inv {f : Nat → Env → Option Env} (I : Nat → Env → Prop) :
    ∀ {k i env env'}, rounds f k i env = some env' → I i env →
    (∀ j e e', i ≤ j → j < i + k → I j e → f j e = some e' → I (j + 1) e') → I (i + k) env'
  | 0, i, _, _, h, h0, _ => by cases h; exact h0
  | k + 1, i, env, env', h, h0, hs => by
    unfold rounds at h
    split at h
    · rename_i e1 h1
      have := rounds_inv I h (hs i env e1 (Nat.le_refl _) (by omega) h0 h1)
        fun j e e' h1 h2 => hs j e e' (by omega) (by omega)
      rwa [show i + (k + 1) = i + 1 + k by omega]
    · cases h

variable {C : Calls}

theorem loop_inv {s bound body env env'} (I : Nat → Env → Prop) {n : Nat}
    (h : Stmt.exec C env (.loop s bound body) = some env') (hb : bound.eval C env = some (.int n)) (h0 : I 0 env)
    (hs : ∀ j e e', j < n → I j e → body.exec C (e.set s (.int j)) = some e' → I (j + 1) e') : I n env' := by
  simp only [Stmt.exec, hb, Int.toNat_natCast] at h
  have := rounds_inv I h h0 fun j e e' _ h2 => hs j e e' (by omega)
  simpa using this

/-- As `loop_inv`, and the loop does not refuse, as no round does. -/
theorem loop_total {s bound body env} (I : Nat → Env → Prop) {n : Nat}
    (hb : bound.eval C env = some (.int n)) (h0 : I 0 env)
    (hs : ∀ j e, j < n → I j e → ∃ e', body.exec C (e.set s (.int j)) = some e' ∧ I (j + 1) e') :
    ∃ env', Stmt.exec C env (.loop s bound body) = some env' ∧ I n env' := by
  have go : ∀ k i env, i + k = n → I i env →
      ∃ env', rounds (fun i env => body.exec C (env.set s (.int i))) k i env = some env' ∧ I n env' := by
    intro k
    induction k with
    | zero => intro i env e h; exact ⟨env, rfl, by rwa [← e]⟩
    | succ k ih =>
      intro i env e h
      obtain ⟨e1, h1, h2⟩ := hs i env (by omega) h
      obtain ⟨e2, h3, h4⟩ := ih (i + 1) e1 (by omega) h2
      exact ⟨e2, by unfold rounds; simp only [h1, h3], h4⟩
  obtain ⟨e, h1, h2⟩ := go n 0 env (by omega) h0
  exact ⟨e, by simp only [Stmt.exec, hb, Int.toNat_natCast, h1], h2⟩

theorem seq_run {a b : Stmt} {env e e'} (h1 : a.exec C env = some e) (h2 : b.exec C e = some e') :
    (Stmt.seq a b).exec C env = some e' := by
  simp only [Stmt.exec, h1, h2]

theorem call_run {f : Fn} {args e v} (h1 : f.body.exec C (args ++ List.replicate f.locals (.int 0)) = some e)
    (h2 : f.ret.eval C e = some v) : f.run C args = some v := by
  simp only [Fn.run, h1, h2]

theorem seq_some {a b : Stmt} {env env'} (h : (Stmt.seq a b).exec C env = some env') :
    ∃ e, a.exec C env = some e ∧ b.exec C e = some env' := by
  unfold Stmt.exec at h
  split at h
  · exact ⟨_, by assumption, h⟩
  · cases h

theorem require_some {c : Expr} {env env'} (h : (Stmt.require c).exec C env = some env') :
    c.eval C env = some (.bool true) ∧ env' = env := by
  unfold Stmt.exec at h
  split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

theorem ite_some {c : Expr} {a b env env'} (h : (Stmt.ite c a b).exec C env = some env') :
    (c.eval C env = some (.bool true) ∧ a.exec C env = some env') ∨
      (c.eval C env = some (.bool false) ∧ b.exec C env = some env') := by
  unfold Stmt.exec at h
  split at h
  · exact .inl ⟨by assumption, h⟩
  · exact .inr ⟨by assumption, h⟩
  · cases h

/-- The path of `x := e`. -/
def noPath : Expr := .const (.list #[])

theorem set_some {s e env env'} (h : (Stmt.set s noPath e).exec C env = some env') :
    ∃ v, e.eval C env = some v ∧ env' = env.set s v := by
  simp only [Stmt.exec, noPath, Expr.eval, update] at h
  split at h
  · rename_i v _ hv he
    cases he
    split at h
    · cases h; exact ⟨v, hv, rfl⟩
    · cases h
  · cases h

theorem put_run {s path e env v} {is : List Value} (h1 : e.eval C env = some v)
    (h2 : path.eval C env = some (.list ⟨is⟩)) : (Stmt.set s path e).exec C env = update env s is v := by
  simp only [Stmt.exec, h1, h2]

theorem exec_set (env s e) : (Stmt.set s noPath e).exec C env =
    match e.eval C env, env[s]? with
    | some v, some _ => some (env.set s v)
    | _, _ => none := by
  simp only [Stmt.exec, noPath, Expr.eval, update]
  cases e.eval C env <;> cases env[s]? <;> rfl

/-- What it means to read element `i` of a list, for any data. -/
theorem get_some {a i v} (h : Op2.eval .get a i = some v) :
    ∃ xs n, a = .list xs ∧ i = .int (n : Nat) ∧ xs[n]? = some v := by
  match a, i with
  | .list xs, .int i =>
    simp only [Op2.eval, Value.get] at h
    split at h
    · cases h
    · exact ⟨xs, i.toNat, rfl, by congr 1; omega, h⟩
  | .list _, .bool _ => cases h
  | .list _, .list _ => cases h
  | .int _, _ => cases h
  | .bool _, _ => cases h

theorem call_some {f : Fn} {args v} (h : f.run C args = some v) :
    ∃ e, f.body.exec C (args ++ List.replicate f.locals (.int 0)) = some e ∧ f.ret.eval C e = some v := by
  unfold Fn.run at h
  split at h
  · exact ⟨_, by assumption, h⟩
  · cases h

theorem get_nat (a : Array Value) (i : Nat) : Value.get a (i : Int) = a[i]? := by
  unfold Value.get; simp [show ¬ (i : Int) < 0 by omega]

/-! How expressions are evaluated, one lemma for each kind, so that a call stays a call. -/

theorem eval_const (env v) : (Expr.const v).eval C env = some v := by rw [Expr.eval]
theorem eval_var (env s) : (Expr.var s).eval C env = env[s]? := by rw [Expr.eval]
theorem eval_op1 {env o a x} (h : a.eval C env = some x) : (Expr.op1 o a).eval C env = o.eval x := by rw [Expr.eval, h]
theorem eval_op2 {env o a b x y} (ha : a.eval C env = some x) (hb : b.eval C env = some y) :
    (Expr.op2 o a b).eval C env = o.eval x y := by rw [Expr.eval, ha]; simp only [hb]

/-- The value of an operand, if the whole has one. -/
theorem op1_some {env o a v} (h : (Expr.op1 o a).eval C env = some v) : ∃ x, a.eval C env = some x ∧ o.eval x = some v := by
  rw [Expr.eval] at h; split at h
  · exact ⟨_, by assumption, h⟩
  · cases h
theorem op2_some {env o a b v} (h : (Expr.op2 o a b).eval C env = some v) :
    ∃ x y, a.eval C env = some x ∧ b.eval C env = some y ∧ o.eval x y = some v := by
  rw [Expr.eval] at h; split at h
  · split at h
    · exact ⟨_, _, by assumption, by assumption, h⟩
    · cases h
  · cases h

/-- A call in an expression does what the function with that number does. -/
theorem eval_call {i : Nat} {run} (hr : C[i]? = some run) {env args} {vs : List Value}
    (h : args.eval C env = some (.list ⟨vs⟩)) : (Expr.call i args).eval C env = run vs := by
  rw [Expr.eval, hr, h]

/-- The first `k` elements changed by `f`. -/
def firsts {α} (f : α → α) (k : Nat) (xs : List α) : List α := (xs.take k).map f ++ xs.drop k

@[simp] theorem firsts_zero {α} (f : α → α) (xs : List α) : firsts f 0 xs = xs := by simp [firsts]
@[simp] theorem firsts_length {α} (f : α → α) (k : Nat) (xs : List α) : (firsts f k xs).length = xs.length := by
  simp [firsts]; omega
theorem firsts_all {α} (f : α → α) (xs : List α) : firsts f xs.length xs = xs.map f := by simp [firsts]

theorem firsts_get {α} (f : α → α) {k : Nat} {xs : List α} (h : k < xs.length) :
    (firsts f k xs)[k]? = some xs[k] := by
  have : ((xs.take k).map f).length = k := by simp; omega
  rw [firsts, List.getElem?_append_right (by omega), this]
  simp [List.getElem?_eq_getElem h]

theorem firsts_set {α} (f : α → α) {k : Nat} {xs : List α} (h : k < xs.length) :
    (firsts f k xs).set k (f xs[k]) = firsts f (k + 1) xs := by
  have : ((xs.take k).map f).length = k := by simp; omega
  rw [firsts, List.set_append_right _ _ (by omega), this, List.drop_eq_getElem_cons h, firsts,
    List.take_succ_eq_append_getElem h]
  simp only [List.set_cons_zero, Nat.sub_self, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
    List.singleton_append]

theorem get0 (a : Array Value) : Value.get a 0 = a[0]? := rfl
theorem get1 (a : Array Value) : Value.get a 1 = a[1]? := rfl

theorem get_map {α} (f : α → Value) (xs : List α) {i : Nat} (h : i < xs.length) :
    Value.get (xs.map f).toArray (i : Int) = some (f xs[i]) := by
  rw [get_nat]; simp [List.getElem?_eq_getElem h]

theorem put_map {α} (f : α → Value) (xs : List α) {i : Nat} (h : i < xs.length) {path : List Value} {new : Value} {y : α}
    (e : Value.put new path (f xs[i]) = some (f y)) :
    Value.put new (.int i :: path) (.list (xs.map f).toArray) = some (.list ((xs.set i y).map f).toArray) := by
  have h0 : ¬ (i : Int) < 0 := by omega
  have h1 : ¬ (path = [] ∧ i = (xs.map f).toArray.size) := by simp; omega
  simp only [Value.put, h0, h1, ite_false, Int.toNat_natCast, List.getElem?_toArray, List.getElem?_map,
    List.getElem?_eq_getElem h, Option.map_some, e]
  simp [List.map_set]

/-- An index just after the last one appends. -/
theorem put_end (a : Array Value) (v : Value) : Value.put v [.int a.size] (.list a) = some (.list (a.push v)) := by
  simp [Value.put, show ¬ (a.size : Int) < 0 by omega]

/-- `x := push(x, e)`, which is `x[len(x)] := e`. -/
theorem push_some {s e env env'} {a : Array Value}
    (h : (Stmt.set s (.op2 .push (.const (.list #[])) (.op1 .len (.var s))) e).exec C env = some env')
    (hs : env[s]? = some (.list a)) : ∃ v, e.eval C env = some v ∧ env' = env.set s (.list (a.push v)) := by
  simp only [Stmt.exec, Expr.eval, hs, Op1.eval, Op2.eval, update] at h
  split at h
  · rename_i v is hv he
    cases he
    have := put_end a v
    simp only [Array.toList_push, List.nil_append, this] at h
    cases h
    exact ⟨v, hv, rfl⟩
  · cases h

/-- `a <= b` is written `not (b < a)`. -/
theorem not_lt_some {a b : Expr} {env x y} (h : (Expr.op1 .not (.op2 .lt a b)).eval C env = some (.bool true))
    (ha : a.eval C env = some (.int x) := by rfl) (hb : b.eval C env = some (.int y) := by rfl) : y ≤ x := by
  simpa [Expr.eval, ha, hb, Op1.eval, Op2.eval] using h

end Cert
