import ProofKit.Loops
/-
Rules for the four kinds of loops in definitions: is there one, are all, how many, and one more element in each round.
`E` gives the variables, with the values of the result and of the loop variable.
-/
namespace Cert

variable {C : Calls}

theorem get2 (a : Array Value) : Value.get a 2 = a[2]? := rfl
theorem get3 (a : Array Value) : Value.get a 3 = a[3]? := rfl
theorem get4 (a : Array Value) : Value.get a 4 = a[4]? := rfl

/-! The operators, one lemma for each, so that one with an operand that is not written down stays as it is. -/

theorem op_not (b) : Op1.eval .not (.bool b) = some (.bool !b) := rfl
theorem op_len (a) : Op1.eval .len (.list a) = some (.int a.size) := rfl
theorem op_bit (i : Nat) : Op1.eval .bit (.int i) = some (.int (2 ^ i : Nat)) := by
  simp [Op1.eval, show ¬ (i : Int) < 0 by omega, Nat.one_shiftLeft]
theorem op_add (a b) : Op2.eval .add (.int a) (.int b) = some (.int (a + b)) := rfl
theorem op_mul (a b) : Op2.eval .mul (.int a) (.int b) = some (.int (a * b)) := rfl
theorem op_lt (a b) : Op2.eval .lt (.int a) (.int b) = some (.bool (decide (a < b))) := rfl
theorem op_eq (a b) : Op2.eval .eq a b = some (.bool (decide (a = b))) := by cases a <;> cases b <;> rfl
theorem op_and (a b) : Op2.eval .and (.bool a) (.bool b) = some (.bool (a && b)) := rfl
theorem op_or (a b) : Op2.eval .or (.bool a) (.bool b) = some (.bool (a || b)) := rfl
theorem op_meet (a b : Nat) : Op2.eval .and (.int a) (.int b) = some (.int (a &&& b : Nat)) := by
  simp [Op2.eval, show ¬ (a : Int) < 0 by omega, show ¬ (b : Int) < 0 by omega]
theorem op_join (a b : Nat) : Op2.eval .or (.int a) (.int b) = some (.int (a ||| b : Nat)) := by
  simp [Op2.eval, show ¬ (a : Int) < 0 by omega, show ¬ (b : Int) < 0 by omega]
theorem op_get (a i) : Op2.eval .get (.list a) (.int i) = Value.get a i := rfl
theorem op_push (a v) : Op2.eval .push (.list a) v = some (.list (a.push v)) := by cases v <;> rfl
theorem op_cat (a b) : Op2.eval .cat (.list a) (.list b) = some (.list (a ++ b)) := rfl
theorem op_fill (n : Nat) (v) : Op2.eval .fill (.int n) v = some (.list (Array.replicate n v)) := by
  simp [Op2.eval, show ¬ (n : Int) < 0 by omega]

theorem exec_put (env : Env) (s e) : (Stmt.set s (.const (.list #[])) e).exec C env =
    match e.eval C env, env[s]? with
    | some v, some _ => some (env.set s v)
    | _, _ => none := exec_set env s e

/-- The places of the result and of the loop variable. -/
structure Places (E : Value → Value → Env) (s i : Nat) : Prop where
  setLoop : ∀ a w v, (E a w).set i v = E a v
  setResult : ∀ a w v, (E a w).set s v = E v w
  result : ∀ a w, (E a w)[s]? = some a

theorem fold_loop {α β} (xs : List α) (f : β → α → β) (V : β → Value) {s i bound e} {E : Value → Value → Env} (p : Places E s i)
    {b : β} {w : Value} (hb : bound.eval C (E (V b) w) = some (.int xs.length))
    (he : ∀ k (h : k < xs.length) b, e.eval C (E (V b) (.int k)) = some (V (f b xs[k]))) :
    ∃ w', (Stmt.loop i bound (.set s noPath e)).exec C (E (V b) w) = some (E (V (xs.foldl f b)) w') := by
  obtain ⟨env, h, w', rfl⟩ := loop_total (C := C) (n := xs.length) (body := .set s noPath e) (s := i)
    (fun k env => ∃ w, env = E (V ((xs.take k).foldl f b)) w) hb ⟨w, rfl⟩ (by
      rintro k env hk ⟨w, rfl⟩
      refine ⟨_, ?_, .int k, rfl⟩
      rw [p.setLoop, exec_set, he k hk, p.result]
      simp only [p.setResult, List.take_succ_eq_append_getElem hk, List.foldl_append, List.foldl_cons, List.foldl_nil])
  rw [List.take_length] at h
  exact ⟨w', h⟩

theorem any_loop {α} (xs : List α) (g : α → Bool) {s i bound e} {E : Value → Value → Env} (p : Places E s i) {w : Value}
    (hb : bound.eval C (E (.bool false) w) = some (.int xs.length))
    (he : ∀ k (h : k < xs.length) b, e.eval C (E (.bool b) (.int k)) = some (.bool (g xs[k]))) :
    ∃ w', (Stmt.loop i bound (.set s noPath (.op2 .or (.var s) e))).exec C (E (.bool false) w) = some (E (.bool (xs.any g)) w') := by
  obtain ⟨w', h⟩ := fold_loop (C := C) xs (fun b x => b || g x) Value.bool p (b := false) (e := .op2 .or (.var s) e) hb
    (fun k h b => by rw [eval_op2 ((eval_var _ _).trans (p.result _ _)) (he k h b)]; rfl)
  refine ⟨w', h.trans ?_⟩
  have : ∀ (ys : List α) b, ys.foldl (fun b x => b || g x) b = (b || ys.any g) := by
    intro ys; induction ys with
    | nil => simp
    | cons y ys ih => intro b; simp [ih, Bool.or_assoc]
  rw [this, Bool.false_or]

theorem all_loop {α} (xs : List α) (g : α → Bool) {s i bound e} {E : Value → Value → Env} (p : Places E s i) {b : Bool} {w : Value}
    (hb : bound.eval C (E (.bool b) w) = some (.int xs.length))
    (he : ∀ k (h : k < xs.length) b, e.eval C (E (.bool b) (.int k)) = some (.bool (g xs[k]))) :
    ∃ w', (Stmt.loop i bound (.set s noPath (.op2 .and (.var s) e))).exec C (E (.bool b) w) = some (E (.bool (b && xs.all g)) w') := by
  obtain ⟨w', h⟩ := fold_loop (C := C) xs (fun b x => b && g x) Value.bool p (b := b) (e := .op2 .and (.var s) e) hb
    (fun k h b => by rw [eval_op2 ((eval_var _ _).trans (p.result _ _)) (he k h b)]; rfl)
  refine ⟨w', h.trans ?_⟩
  have : ∀ (ys : List α) b, ys.foldl (fun b x => b && g x) b = (b && ys.all g) := by
    intro ys; induction ys with
    | nil => simp
    | cons y ys ih => intro b; simp [ih, Bool.and_assoc]
  rw [this]

theorem count_loop {α} (xs : List α) (g : α → Bool) {s i bound c} {E : Value → Value → Env} (p : Places E s i) {w : Value}
    (hb : bound.eval C (E (.int 0) w) = some (.int xs.length))
    (he : ∀ k (h : k < xs.length) a, c.eval C (E a (.int k)) = some (.bool (g xs[k]))) :
    ∃ w', (Stmt.loop i bound (.ite c (.set s noPath (.op2 .add (.var s) (.const (.int 1)))) .skip)).exec C (E (.int 0) w) =
      some (E (.int (xs.countP g)) w') := by
  obtain ⟨env, h, w', rfl⟩ := loop_total (C := C) (n := xs.length) (s := i)
    (body := .ite c (.set s noPath (.op2 .add (.var s) (.const (.int 1)))) .skip)
    (fun k env => ∃ w, env = E (.int ((xs.take k).countP g)) w) hb ⟨w, rfl⟩ (by
      rintro k env hk ⟨w, rfl⟩
      refine ⟨_, ?_, .int k, rfl⟩
      rw [p.setLoop, Stmt.exec, he k hk, List.take_succ_eq_append_getElem hk, List.countP_append]
      cases hg : g xs[k]
      · simp [Stmt.exec, hg]
      · simp [exec_set, eval_op2 ((eval_var _ _).trans (p.result _ _)) (eval_const _ _), Op2.eval, p.result, p.setResult, hg])
  rw [List.take_length] at h
  exact ⟨w', h⟩

/-- `s := push(s, e)` in each round. -/
theorem push_loop {α} (xs : List α) (g : α → Value) {s i bound e} {E : Value → Value → Env} (p : Places E s i) {w : Value}
    (hb : bound.eval C (E (.list #[]) w) = some (.int xs.length))
    (he : ∀ k (h : k < xs.length) a, e.eval C (E a (.int k)) = some (g xs[k])) :
    ∃ w', (Stmt.loop i bound (.set s (.op2 .push (.const (.list #[])) (.op1 .len (.var s))) e)).exec C (E (.list #[]) w) =
      some (E (.list (xs.map g).toArray) w') := by
  obtain ⟨env, h, w', rfl⟩ := loop_total (C := C) (n := xs.length) (s := i)
    (body := .set s (.op2 .push (.const (.list #[])) (.op1 .len (.var s))) e)
    (fun k env => ∃ w, env = E (.list ((xs.take k).map g).toArray) w) hb ⟨w, rfl⟩ (by
      rintro k env hk ⟨w, rfl⟩
      refine ⟨_, ?_, .int k, rfl⟩
      have hl : (Expr.op2 .push (.const (.list #[])) (.op1 .len (.var s))).eval C (E (.list ((xs.take k).map g).toArray) (.int k)) =
          some (.list ⟨[.int ((xs.take k).map g).toArray.size]⟩) := by
        rw [eval_op2 (eval_const _ _) (eval_op1 ((eval_var _ _).trans (p.result _ _)))]; rfl
      rw [p.setLoop, put_run (he k hk _) hl, update, p.result]
      simp only [put_end, p.setResult, List.take_succ_eq_append_getElem hk, List.map_append, List.map_cons, List.map_nil,
        List.push_toArray])
  rw [List.take_length] at h
  exact ⟨w', h⟩

/-- The places in a list of variables that is written down. -/
macro "places" : term => `(⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩)

theorem and_true {a b : Expr} {env} (h : (Expr.op2 .and a b).eval C env = some (.bool true)) :
    a.eval C env = some (.bool true) ∧ b.eval C env = some (.bool true) := by
  obtain ⟨x, y, hx, hy, h⟩ := op2_some h
  match x, y with
  | .bool x, .bool y =>
    have h : (x && y) = true := Value.bool.inj (Option.some.inj h)
    obtain ⟨rfl, rfl⟩ := (Bool.and_eq_true _ _).mp h
    exact ⟨hx, hy⟩
  | .int a, .int b =>
    have h : (if a < 0 ∨ b < 0 then none else some (Value.int (a.toNat &&& b.toNat : Nat))) = some (.bool true) := h
    split at h <;> cases h
  | .bool _, .int _ => cases h
  | .bool _, .list _ => cases h
  | .int _, .bool _ => cases h
  | .int _, .list _ => cases h
  | .list _, _ => cases h

theorem eq_true {a b : Expr} {env} (h : (Expr.op2 .eq a b).eval C env = some (.bool true)) :
    ∃ x, a.eval C env = some x ∧ b.eval C env = some x := by
  obtain ⟨x, y, hx, hy, h⟩ := op2_some h
  have : x = y := of_decide_eq_true (Value.bool.inj (Option.some.inj h))
  exact ⟨x, hx, this ▸ hy⟩

theorem not_true {a : Expr} {env} (h : (Expr.op1 .not a).eval C env = some (.bool true)) : a.eval C env = some (.bool false) := by
  obtain ⟨x, hx, h⟩ := op1_some h
  match x with
  | .bool false => exact hx
  | .bool true => cases h
  | .int _ => cases h
  | .list _ => cases h

theorem lt_eval {a b : Expr} {env} {r : Bool} (h : (Expr.op2 .lt a b).eval C env = some (.bool r)) :
    ∃ x y, a.eval C env = some (.int x) ∧ b.eval C env = some (.int y) ∧ (r = true ↔ x < y) := by
  obtain ⟨x, y, hx, hy, h⟩ := op2_some h
  match x, y with
  | .int x, .int y =>
    have h : decide (x < y) = r := Value.bool.inj (Option.some.inj h)
    exact ⟨x, y, hx, hy, by rw [← h]; simp⟩
  | .int _, .bool _ => cases h
  | .int _, .list _ => cases h
  | .bool _, _ => cases h
  | .list _, _ => cases h

/-- `y <= x` is written `not (x < y)`. -/
theorem le_eval {a b : Expr} {env} {x y : Int} (ha : a.eval C env = some (.int x)) (hb : b.eval C env = some (.int y)) (h : y ≤ x) :
    (Expr.op1 .not (.op2 .lt a b)).eval C env = some (.bool true) := by
  rw [eval_op1 ((eval_op2 ha hb).trans (op_lt x y)), op_not, decide_eq_false (by omega)]; rfl

/-! From a loop that did not refuse to what its rounds did -/

theorem all_some {s i bound e env'} {E : Value → Value → Env} (p : Places E s i) {n : Nat} {v w : Value}
    (h : (Stmt.loop i bound (.set s noPath (.op2 .and (.var s) e))).exec C (E v w) = some env')
    (hb : bound.eval C (E v w) = some (.int n)) :
    ∃ v' w', env' = E v' w' ∧
      (v' = .bool true → v = .bool true ∧ ∀ k, k < n → e.eval C (E (.bool true) (.int k)) = some (.bool true)) := by
  refine loop_inv (fun k env => ∃ v' w', env = E v' w' ∧
      (v' = .bool true → v = .bool true ∧ ∀ j, j < k → e.eval C (E (.bool true) (.int j)) = some (.bool true)))
    h hb ⟨v, w, rfl, fun h => ⟨h, fun j hj => absurd hj (Nat.not_lt_zero j)⟩⟩ ?_
  rintro k env env' hk ⟨v', w', rfl, ih⟩ h
  rw [p.setLoop] at h
  obtain ⟨x, hx, rfl⟩ := set_some h
  rw [p.setResult]
  refine ⟨x, _, rfl, ?_⟩
  rintro rfl
  obtain ⟨h1, h2⟩ := and_true hx
  rw [eval_var, p.result] at h1
  cases h1
  refine ⟨(ih rfl).1, fun j hj => ?_⟩
  by_cases e : j = k
  · subst e; exact h2
  · exact (ih rfl).2 j (by omega)

theorem or_true {a b : Expr} {env} (h : (Expr.op2 .or a b).eval C env = some (.bool true)) :
    a.eval C env = some (.bool true) ∨ b.eval C env = some (.bool true) := by
  obtain ⟨x, y, hx, hy, h⟩ := op2_some h
  match x, y with
  | .bool true, _ => exact .inl hx
  | .bool false, .bool true => exact .inr hy
  | .bool false, .bool false => cases h
  | .int a, .int b =>
    have h : (if a < 0 ∨ b < 0 then none else some (Value.int (a.toNat ||| b.toNat : Nat))) = some (.bool true) := h
    split at h <;> cases h
  | .bool false, .int _ => cases h
  | .bool false, .list _ => cases h
  | .int _, .bool _ => cases h
  | .int _, .list _ => cases h
  | .list _, _ => cases h

theorem any_some {s i bound e env'} {E : Value → Value → Env} (p : Places E s i) {n : Nat} {v w : Value}
    (h : (Stmt.loop i bound (.set s noPath (.op2 .or (.var s) e))).exec C (E v w) = some env')
    (hb : bound.eval C (E v w) = some (.int n)) :
    ∃ v' w', env' = E v' w' ∧
      (v' = .bool true → v = .bool true ∨ ∃ k u, k < n ∧ e.eval C (E u (.int k)) = some (.bool true)) := by
  refine loop_inv (fun k env => ∃ v' w', env = E v' w' ∧
      (v' = .bool true → v = .bool true ∨ ∃ j u, j < n ∧ e.eval C (E u (.int j)) = some (.bool true)))
    h hb ⟨v, w, rfl, .inl⟩ ?_
  rintro k env env' hk ⟨v', w', rfl, ih⟩ h
  rw [p.setLoop] at h
  obtain ⟨x, hx, rfl⟩ := set_some h
  rw [p.setResult]
  refine ⟨x, _, rfl, ?_⟩
  rintro rfl
  rcases or_true hx with h | h
  · rw [eval_var, p.result] at h
    exact ih (Option.some.inj h)
  · exact .inr ⟨k, _, hk, h⟩

/-- `b` is `a` with `v` at place `i`, which may be the place just after the last one. -/
def Put (a : Array Value) (i : Int) (v : Value) (b : Array Value) : Prop :=
  0 ≤ i ∧ ∀ j, Value.get b j = if j = i then some v else Value.get a j

theorem put_some {p : Expr} {s e env env'} {a : Array Value}
    (h : (Stmt.set s (.op2 .push (.const (.list #[])) p) e).exec C env = some env') (hs : env[s]? = some (.list a)) :
    ∃ v i b, e.eval C env = some v ∧ p.eval C env = some (.int i) ∧ Put a i v b ∧ env' = env.set s (.list b) := by
  unfold Stmt.exec at h
  split at h <;> try contradiction
  rename_i v is hv hp
  obtain ⟨x, i, hx, hi, h1⟩ := op2_some hp
  cases hx
  rw [op_push] at h1
  cases h1
  simp only [update, hs] at h
  split at h <;> try contradiction
  rename_i new hn
  cases h
  refine ⟨v, ?_⟩
  match i with
  | .bool _ => cases hn
  | .list _ => cases hn
  | .int i =>
    have hn : Value.put v [.int i] (.list a) = some new := hn
    unfold Value.put at hn
    split at hn <;> try contradiction
    rename_i h0
    have h0 : 0 ≤ i := by omega
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rw [Int.toNat_natCast] at hn
    have neg {b : Array Value} {j : Int} (hj : j < 0) : Value.get b j = none := by simp [Value.get, hj]
    split at hn
    · rename_i hm
      cases hn
      refine ⟨_, _, hv, hi, ⟨h0, fun j => ?_⟩, rfl⟩
      by_cases hj : j < 0
      · rw [neg hj, neg hj, ite_eq_right (by omega)]
      · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j)
        rw [get_nat, get_nat, Array.getElem?_push]
        simp only [hm.2, Int.natCast_inj]
    · split at hn <;> try contradiction
      rename_i old ho
      have hl := (Array.getElem?_eq_some_iff.mp ho).1
      have hn : some (Value.list (a.setIfInBounds m v)) = some new := hn
      cases hn
      refine ⟨_, _, hv, hi, ⟨h0, fun j => ?_⟩, rfl⟩
      by_cases hj : j < 0
      · rw [neg hj, neg hj, ite_eq_right (by omega)]
      · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j)
        rw [get_nat, get_nat, Array.getElem?_setIfInBounds]
        by_cases e : m = j
        · subst e; simp [hl]
        · rw [ite_eq_right e, ite_eq_right (by omega)]

/-- A loop that changes one place of a list in each round. -/
theorem put_loop {s i bound e env'} {p : Expr} {E : Value → Value → Env} (hE : Places E s i) (I : Array Value → Prop) {n : Nat}
    {a : Array Value} {w : Value}
    (h : (Stmt.loop i bound (.set s (.op2 .push (.const (.list #[])) p) e)).exec C (E (.list a) w) = some env')
    (hb : bound.eval C (E (.list a) w) = some (.int n)) (h0 : I a)
    (hs : ∀ k a b v j, k < n → I a → e.eval C (E (.list a) (.int k)) = some v → p.eval C (E (.list a) (.int k)) = some (.int j) →
      Put a j v b → I b) : ∃ a' w', env' = E (.list a') w' ∧ I a' := by
  refine loop_inv (fun k env => ∃ a' w', env = E (.list a') w' ∧ I a') h hb ⟨a, w, rfl, h0⟩ ?_
  rintro k env env' hk ⟨a', w', rfl, ih⟩ h
  rw [hE.setLoop] at h
  obtain ⟨v, j, b, h1, h2, h3, rfl⟩ := put_some h (hE.result _ _)
  rw [hE.setResult]
  exact ⟨b, _, rfl, hs k a' b v j hk ih h1 h2 h3⟩

end Cert
