import Parts.Proof.Search
/-
For functions with many variables: a statement changes only the variables that it writes, so what is known about the others stays.
The state is not written down; what is known about it is `env[s]? = some v`, for each variable `s` that matters.
-/
namespace Cert

/-! Parts of a function's body, by their place -/

/-- Without the first `k` statements. -/
def Stmt.drop : Nat → Stmt → Stmt
  | 0, s => s
  | k + 1, .seq _ b => b.drop k
  | _, s => s
def Stmt.nth (k : Nat) (s : Stmt) : Stmt := match s.drop k with
  | .seq a _ => a
  | s => s
/-- What a loop does in each round. -/
def Stmt.round : Stmt → Stmt
  | .loop _ _ b => b
  | s => s
def Stmt.yes : Stmt → Stmt
  | .ite _ a _ => a
  | s => s
def Stmt.no : Stmt → Stmt
  | .ite _ _ b => b
  | s => s

/-- It does not write variable `i`. -/
def Stmt.keeps (i : Nat) : Stmt → Bool
  | .skip | .require _ => true
  | .seq a b | .ite _ a b => a.keeps i && b.keeps i
  | .set s _ _ => !Nat.beq s i
  | .loop s _ b => !Nat.beq s i && b.keeps i

variable {C : Calls}

theorem update_keeps {env env' : Env} {s : Nat} {path v} (h : update env s path v = some env') :
    env'.length = env.length ∧ ∀ i, s ≠ i → env'[i]? = env[i]? := by
  unfold update at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact ⟨by simp, fun i hi => List.getElem?_set_ne hi⟩

/-- The variables that a statement does not write stay as they are. -/
theorem exec_keeps : ∀ {s : Stmt} {env env' : Env}, s.exec C env = some env' →
    env'.length = env.length ∧ ∀ i, s.keeps i = true → env'[i]? = env[i]?
  | .skip, _, _, h => by cases h; exact ⟨rfl, fun _ _ => rfl⟩
  | .require _, _, _, h => by obtain ⟨-, rfl⟩ := require_some h; exact ⟨rfl, fun _ _ => rfl⟩
  | .seq a b, _, _, h => by
    obtain ⟨e, h1, h2⟩ := seq_some h
    obtain ⟨l1, k1⟩ := exec_keeps h1
    obtain ⟨l2, k2⟩ := exec_keeps h2
    refine ⟨l2.trans l1, fun i hi => ?_⟩
    obtain ⟨i1, i2⟩ := (Bool.and_eq_true _ _).mp hi
    exact (k2 i i2).trans (k1 i i1)
  | .ite c a b, _, _, h => by
    rcases ite_some h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨l, k⟩ := exec_keeps h
      exact ⟨l, fun i hi => k i ((Bool.and_eq_true _ _).mp hi).1⟩
    · obtain ⟨l, k⟩ := exec_keeps h
      exact ⟨l, fun i hi => k i ((Bool.and_eq_true _ _).mp hi).2⟩
  | .set s p e, _, _, h => by
    unfold Stmt.exec at h
    split at h <;> try contradiction
    obtain ⟨l, k⟩ := update_keeps h
    exact ⟨l, fun i hi => k i fun e => by subst e; simp [Stmt.keeps] at hi⟩
  | .loop s b body, env, env', h => by
    unfold Stmt.exec at h
    split at h <;> try contradiction
    rename_i n _
    have := rounds_inv (fun _ e => e.length = env.length ∧ ∀ i, (Stmt.loop s b body).keeps i = true → e[i]? = env[i]?) h ⟨rfl, fun _ _ => rfl⟩
      fun j e e' _ _ ih h => by
        obtain ⟨l, k⟩ := exec_keeps h
        refine ⟨by rw [l, List.length_set]; exact ih.1, fun i hi => ?_⟩
        obtain ⟨i1, i2⟩ := (Bool.and_eq_true _ _).mp hi
        rw [k i i2, List.getElem?_set_ne fun e => by subst e; simp at i1]
        exact ih.2 i hi
    exact this

/-- As `loop_inv`, where each round knows that the variables that the loop does not write are as before it. The round starts with the
number of the round in the loop variable. -/
theorem loop_keeps {s : Nat} {bound body env env'} (I : Nat → Env → Prop) {n : Nat}
    (h : Stmt.exec C env (.loop s bound body) = some env') (hb : bound.eval C env = some (.int n)) (hs : s < env.length) (h0 : I 0 env)
    (hr : ∀ j e e', j < n → e.length = env.length → (∀ i, (Stmt.loop s bound body).keeps i = true → e[i]? = env[i]?) →
      e[s]? = some (.int j) → (∃ e0, I j e0 ∧ ∀ i, s ≠ i → e[i]? = e0[i]?) → body.exec C e = some e' → I (j + 1) e') :
    I n env' := by
  have := loop_inv (fun j e => (e.length = env.length ∧ ∀ i, (Stmt.loop s bound body).keeps i = true → e[i]? = env[i]?) ∧ I j e) h hb
    ⟨⟨rfl, fun _ _ => rfl⟩, h0⟩ (fun j e e' hj ih h => by
      obtain ⟨⟨hl, hk⟩, hi⟩ := ih
      have kk : ∀ i, (Stmt.loop s bound body).keeps i = true → (e.set s (.int j))[i]? = env[i]? := fun i hi => by
        rw [List.getElem?_set_ne fun e => by subst e; simp [Stmt.keeps] at hi]; exact hk i hi
      refine ⟨⟨by rw [(exec_keeps h).1, List.length_set]; exact hl, fun i hi => ?_⟩, ?_⟩
      · rw [(exec_keeps h).2 i ((Bool.and_eq_true _ _).mp hi).2]; exact kk i hi
      · exact hr j _ e' hj (by rw [List.length_set]; exact hl) kk (List.getElem?_set_self (by omega)) ⟨e, hi, fun i hi => List.getElem?_set_ne hi⟩ h)
  exact this.2

/-- As `put_some` for `x[i] := b`, where `x` is a list of truth values with a place `i`. -/
theorem flag_some {s : Nat} {p e : Expr} {env env'} {bs : List Bool} {i : Nat} {b : Bool}
    (h : (Stmt.set s (.op2 .push (.const (.list #[])) p) e).exec C env = some env') (hs : env[s]? = some (Count.rowValue bs))
    (hp : p.eval C env = some (.int i)) (he : e.eval C env = some (.bool b)) (hi : i < bs.length) :
    env' = env.set s (Count.rowValue (bs.set i b)) := by
  rw [put_run (is := [.int i]) he ((eval_op2 (eval_const _ _) hp).trans (op_push _ _)), update, hs] at h
  have : Value.put (.bool b) [.int i] (Count.rowValue bs) = some (Count.rowValue (bs.set i b)) := put_map Value.bool bs hi rfl
  simp only [this] at h
  exact (Option.some.inj h).symm

/-- Reading a list of truth values -/
theorem flag_get {bs : List Bool} {i v} (h : Op2.eval .get (Count.rowValue bs) i = some v) :
    ∃ m : Nat, i = .int m ∧ ∃ b, bs[m]? = some b ∧ v = .bool b := by
  obtain ⟨xs, m, e, rfl, h⟩ := get_some h
  cases e
  rw [List.getElem?_toArray, List.getElem?_map] at h
  cases hb : bs[m]? with
  | none => rw [hb] at h; cases h
  | some b => rw [hb] at h; cases h; exact ⟨m, rfl, b, hb, rfl⟩

theorem cls_get {cs : List (List Int)} {i v} (h : Op2.eval .get (Parts.cls cs) i = some v) :
    ∃ m : Nat, i = .int m ∧ ∃ c, cs[m]? = some c ∧ v = Parts.ints c := by
  obtain ⟨xs, m, e, rfl, h⟩ := get_some h
  cases e
  rw [List.getElem?_toArray, List.getElem?_map] at h
  cases hb : cs[m]? with
  | none => rw [hb] at h; cases h
  | some b => rw [hb] at h; cases h; exact ⟨m, rfl, b, hb, rfl⟩

theorem ints_get {c : List Int} {i v} (h : Op2.eval .get (Parts.ints c) i = some v) :
    ∃ m : Nat, i = .int m ∧ ∃ l, c[m]? = some l ∧ v = .int l := by
  obtain ⟨xs, m, e, rfl, h⟩ := get_some h
  cases e
  rw [List.getElem?_toArray, List.getElem?_map] at h
  cases hb : c[m]? with
  | none => rw [hb] at h; cases h
  | some b => rw [hb] at h; cases h; exact ⟨m, rfl, b, hb, rfl⟩

end Cert
