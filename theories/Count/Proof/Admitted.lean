import Count.Proof.Meaning
/-
The proof of `count.lib`: every function keeps the invariant `n == count(formula)`.
`empty`, `free` and `forced` just by running them, `merge` and `permute` with a loop invariant.
-/
namespace Cert.Count
open Cert

set_option linter.unusedSimpArgs false

/-! `C`: any library that starts with the functions of `count.lib`. -/
variable {C : Calls} (hC : C[4]? = some count.Counted.invariant.call)
include hC

theorem counted_arg {ks v vs} (h : Promised C (count.Counted :: ks) (v :: vs)) :
    IsCounted v ∧ Promised C ks vs :=
  ⟨(counted_iff hC).mp h.1, h.2⟩

theorem empty_ok : Keeps C count.empty count.empty.call := by
  intro args v ha h
  refine (counted_iff hC).mpr ?_
  match args, ha with
  | [], _ =>
    cases h
    exact ⟨⟨0, []⟩, by simp [Formula.InScope], rfl⟩

theorem free_ok : Keeps C count.free count.free.call := by
  intro args v ha h
  refine (counted_iff hC).mpr ?_
  match args, ha with
  | [x], ha =>
    obtain ⟨F, hF, rfl⟩ := (counted_arg hC ha).1
    cases h
    obtain ⟨hs, hc⟩ := count_free hF
    exact ⟨_, hs, by rw [hc]; rfl⟩

theorem forced_ok : Keeps C count.forced count.forced.call := by
  intro args v ha h
  refine (counted_iff hC).mpr ?_
  match args, ha with
  | [x, b], ha =>
    obtain ⟨F, hF, rfl⟩ := (counted_arg hC ha).1
    obtain ⟨b, rfl⟩ := ha.2.1
    obtain ⟨hs, hc⟩ := count_forced hF b
    refine ⟨_, hs, ?_⟩
    rw [hc]
    have : count.forced.call [.list #[F.value, .int F.count], .bool b] =
        some (.list #[Formula.value ⟨F.size + 1, [⟨F.size, b⟩] :: F.clauses⟩, .int F.count]) := by
      cases b <;>
        simp [count.forced.call, Fn.run, update, Value.put, count.forced, Stmt.exec, Expr.eval, Op1.eval, Op2.eval, get0, get1, Formula.value, clausesValue,
          clauseValue, Lit.value, List.replicate]
    rw [this] at h
    exact (Option.some.inj h).symm

omit hC in
/-- One of the two loops of `merge`: `out` gets the clauses `cs`, each with the literal `l` in front. -/
theorem gate_step {out cs : List (List Lit)} {l : Lit} {j : Nat} (hj : j < cs.length) :
    (out ++ (cs.take j).map (l :: ·)) ++ [l :: cs[j]] = out ++ (cs.take (j + 1)).map (l :: ·) := by
  rw [List.take_succ_eq_append_getElem hj]
  simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc]

theorem merge_ok : Keeps C count.merge count.merge.call := by
  intro args v ha h
  refine (counted_iff hC).mpr ?_
  match args, ha with
  | [x, y], ha =>
    obtain ⟨⟨F, hF, rfl⟩, hy⟩ := counted_arg hC ha
    obtain ⟨⟨G, hG, rfl⟩, -⟩ := counted_arg hC hy
    obtain ⟨env, h, hr⟩ := call_some h
    obtain ⟨e1, h1, h⟩ := seq_some h
    obtain ⟨e2, h2, h⟩ := seq_some h
    obtain ⟨e3, h3, h⟩ := seq_some h
    obtain ⟨e4, h4, h5⟩ := seq_some h
    cases h1
    obtain ⟨hn, rfl⟩ := require_some h2
    cases h3
    have hn : F.size = G.size := by
      apply Int.ofNat.inj
      simpa [count.merge, List.replicate, Expr.eval, Op2.eval, get0, Formula.value] using hn
    let X : Value := .list #[F.value, .int F.count]
    let Y : Value := .list #[G.value, .int G.count]
    let l : Lit := ⟨F.size, true⟩
    let r : Lit := ⟨F.size, false⟩
    have i1 := loop_inv (n := F.clauses.length)
      (fun j e => ∃ w, e = [X, Y, .int F.size, clausesValue ([] ++ (F.clauses.take j).map (l :: ·)), w])
      h4 (by simp [Expr.eval, Op1.eval, Op2.eval, get0, get1, Formula.value, clausesValue])
      ⟨.int 0, by simp [count.merge, X, Y, Formula.value, clausesValue, List.replicate]⟩
      (by
        rintro j e e' hj ⟨w, rfl⟩ he
        refine ⟨.int j, ?_⟩
        rw [← gate_step hj]
        obtain ⟨v, hv, rfl⟩ := push_some he rfl
        simp only [Expr.eval, Op2.eval, X, Y, Formula.value, clausesValue, List.set_cons_succ, List.set_cons_zero,
          List.getElem?_cons_succ, List.getElem?_cons_zero, get0, get1, List.getElem?_toArray, get_map _ _ hj] at hv
        cases hv
        simp [clauseValue, Lit.value, X, Y, Formula.value, clausesValue, l])
    obtain ⟨w, rfl⟩ := i1
    have i2 := loop_inv (n := G.clauses.length)
      (fun j e => ∃ w, e = [X, Y, .int F.size,
        clausesValue (F.clauses.map (l :: ·) ++ (G.clauses.take j).map (r :: ·)), w])
      h5 (by simp [Expr.eval, Op1.eval, Op2.eval, get0, get1, Formula.value, clausesValue, Y])
      ⟨w, by simp⟩
      (by
        rintro j e e' hj ⟨w, rfl⟩ he
        refine ⟨.int j, ?_⟩
        rw [← gate_step hj]
        obtain ⟨v, hv, rfl⟩ := push_some he rfl
        simp only [Expr.eval, Op2.eval, X, Y, Formula.value, clausesValue, List.set_cons_succ, List.set_cons_zero,
          List.getElem?_cons_succ, List.getElem?_cons_zero, get0, get1, List.getElem?_toArray, get_map _ _ hj] at hv
        cases hv
        simp [clauseValue, Lit.value, X, Y, Formula.value, clausesValue, r])
    obtain ⟨w, rfl⟩ := i2
    obtain ⟨hs, hc⟩ := count_merge hF hG hn
    refine ⟨_, hs, ?_⟩
    rw [hc]
    rw [List.take_length] at hr
    exact (Option.some.inj hr).symm

/-! `permute` -/

/-- After `j` rounds the first `j` entries of `p` are the numbers `q`, all different, and `seen` says which these are. -/
structure Seen (p : Array Value) (n j : Nat) (q : List Nat) (seen : Array Value) : Prop where
  length : q.length = j
  entries : ∀ i, (h : i < q.length) → p[i]? = some (.int q[i])
  nodup : q.Nodup
  bound : ∀ v ∈ q, v < n
  size : seen.size = n
  marks : ∀ v, v < n → seen[v]? = some (.bool (decide (v ∈ q)))

omit hC in
theorem Seen.step {p n j q seen} (s : Seen p n j q seen) {v : Nat} (hp : p[j]? = some (.int v))
    (hv : seen[v]? = some (.bool false)) : Seen p n (j + 1) (q ++ [v]) (seen.setIfInBounds v (.bool true)) := by
  have lt : v < n := by
    have := (Array.getElem?_eq_some_iff.mp hv).1; have := s.size; omega
  have new : v ∉ q := by have := s.marks v lt; rw [hv] at this; simpa using this
  refine ⟨by simp [s.length], ?_, ?_, ?_, by simp [s.size], ?_⟩
  · intro i h
    by_cases hi : i < q.length
    · rw [List.getElem_append_left hi]; exact s.entries i hi
    · have : i = j := by have := s.length; simp at h; omega
      subst this
      simp [s.length, hp]
  · rw [List.nodup_append]
    exact ⟨s.nodup, by simp, fun a ha b hb => by simp at hb; subst hb; exact fun e => new (e ▸ ha)⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact s.bound x hx
    · simp at hx; omega
  · intro x hx
    rw [Array.getElem?_setIfInBounds]
    by_cases e : v = x
    · subst e; simp [s.size, lt]
    · simp [e, s.marks x hx, Ne.symm e]

theorem permute_ok : Keeps C count.permute count.permute.call := by
  intro args v ha h
  refine (counted_iff hC).mpr ?_
  match args, ha with
  | [x, p], ha =>
    obtain ⟨F, hF, rfl⟩ := (counted_arg hC ha).1
    obtain ⟨env, h, hr⟩ := call_some h
    obtain ⟨e1, h1, h⟩ := seq_some h
    obtain ⟨e2, h2, h⟩ := seq_some h
    obtain ⟨e3, h3, h⟩ := seq_some h
    obtain ⟨e4, h4, h⟩ := seq_some h
    obtain ⟨e5, h5, h6⟩ := seq_some h
    cases h1
    obtain ⟨hn, rfl⟩ := require_some h2
    match p with
    | .int _ => cases hn
    | .bool _ => cases hn
    | .list p =>
    have hn : p.size = F.size := by
      apply Int.ofNat.inj
      simpa [count.permute, List.replicate, Expr.eval, Op1.eval, Op2.eval, get0, Formula.value] using hn
    let X : Value := .list #[F.value, .int F.count]
    let z : Value := .int 0
    have h3 : some e3 = some [X, .list p, .int F.size, .list (Array.replicate F.size (.bool false)), z, z, z, z] := by
      rw [← h3]
      simp [Stmt.exec, update, Value.put, Expr.eval, Op2.eval, show ¬ (F.size : Int) < 0 by omega, X, z, get0, Formula.value, List.replicate, count.permute]
    cases h3
    have i1 := loop_inv (n := F.size)
      (fun j e => ∃ q seen w, Seen p F.size j q seen ∧ e = [X, .list p, .int F.size, .list seen, w, z, z, z])
      h4 (by simp [Expr.eval])
      ⟨[], _, z, ⟨rfl, by simp, by simp, by simp, by simp, by simp +contextual [Array.getElem?_replicate]⟩, rfl⟩
      (by
        rintro j e e' hj ⟨q, seen, w, s, rfl⟩ he
        obtain ⟨e1, h1, h2⟩ := seq_some he
        obtain ⟨hc, rfl⟩ := require_some h1
        have hjp : j < p.size := by omega
        simp only [Expr.eval, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Op2.eval, get_nat, Array.getElem?_eq_getElem hjp] at hc
        simp only [Stmt.exec, update, Array.toList_push, Expr.eval, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Op2.eval, get_nat, Array.getElem?_eq_getElem hjp] at h2
        generalize hv : p[j] = v at hc h2
        match v with
        | .bool _ => cases hc
        | .list _ => cases hc
        | .int i =>
          by_cases hi : i < 0
          · simp [Op2.eval, Value.get, hi] at hc
          obtain ⟨v, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
          simp only [Op2.eval, get_nat] at hc
          have hsv : seen[v]? = some (.bool false) := by
            cases hs : seen[v]? with
            | none => simp [hs] at hc
            | some b =>
              rw [hs] at hc
              match b with
              | .bool false => rfl
              | .bool true => simp [Op1.eval] at hc
              | .int _ => simp [Op1.eval] at hc
              | .list _ => simp [Op1.eval] at hc
          change (match Value.put (.bool true) [.int v] (.list seen) with
            | some new => _ | none => none) = _ at h2
          have hv' : v ≠ seen.size := Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp hsv).1
          simp only [Value.put, hi, hv', and_false, ite_false, Int.toNat_natCast, hsv] at h2
          cases h2
          exact ⟨q ++ [v], _, _, s.step (by rw [Array.getElem?_eq_getElem hjp, hv]) hsv, rfl⟩)
    obtain ⟨q, seen, w, s, rfl⟩ := i1
    have h5 : some e5 = some [X, .list p, .int F.size, .list seen, w, clausesValue F.clauses, z, z] := by
      rw [← h5]
      simp [Stmt.exec, update, Value.put, Expr.eval, Op2.eval, X, get0, get1, Formula.value]
    cases h5
    let R := renameLit q
    have i2 := loop_inv (n := F.clauses.length)
      (fun c e => ∃ w1 w2, e = [X, .list p, .int F.size, .list seen, w,
        clausesValue (firsts (·.map R) c F.clauses), w1, w2])
      h6 (by simp [Expr.eval, Op1.eval, clausesValue])
      ⟨z, z, by simp⟩
      (by
        rintro c e e' hc ⟨w1, w2, rfl⟩ he
        have hc' : c < (firsts (·.map R) c F.clauses).length := by simpa using hc
        have i3 := loop_inv (n := F.clauses[c].length)
          (fun k e => ∃ w2, e = [X, .list p, .int F.size, .list seen, w,
            clausesValue ((firsts (·.map R) c F.clauses).set c (firsts R k F.clauses[c])), .int c, w2])
          he
          (by
            simp only [Expr.eval, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Op2.eval, clausesValue, get_map _ _ hc']
            have := firsts_get (·.map R) hc
            rw [List.getElem?_eq_getElem hc'] at this
            rw [Option.some.inj this]
            simp [Op1.eval, clauseValue])
          ⟨w2, by
            have := firsts_get (·.map R) hc
            rw [List.getElem?_eq_getElem hc'] at this
            simp only [firsts_zero, ← Option.some.inj this, List.set_getElem_self, List.set_cons_succ, List.set_cons_zero]⟩
          (by
            rintro k e e' hk ⟨w2, rfl⟩ he
            refine ⟨.int k, ?_⟩
            let cs := (firsts (·.map R) c F.clauses).set c (firsts R k F.clauses[c])
            have hcs : c < cs.length := by simpa [cs] using hc
            have hck : cs[c] = firsts R k F.clauses[c] := by simp [cs]
            have hk' : k < (firsts R k F.clauses[c]).length := by simpa using hk
            have hl : (firsts R k F.clauses[c])[k] = F.clauses[c][k] := by
              have := firsts_get R hk
              rw [List.getElem?_eq_getElem hk'] at this
              exact Option.some.inj this
            have hvar : F.clauses[c][k].var < q.length := by
              rw [s.length]; exact hF _ (List.getElem_mem hc) _ (List.getElem_mem hk)
            have hR : R F.clauses[c][k] = ⟨q[F.clauses[c][k].var], F.clauses[c][k].positive⟩ := by
              simp [R, renameLit, rename, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvar]
            have hput : Value.put (.int q[F.clauses[c][k].var]) [.int c, .int k, .int 0] (clausesValue cs) =
                some (clausesValue (cs.set c (firsts R (k + 1) F.clauses[c]))) := by
              apply put_map clauseValue cs hcs
              rw [hck, ← firsts_set R hk]
              apply put_map Lit.value _ hk'
              rw [hl, hR]
              rfl
            have h0 : (cs.set c (firsts R (k + 1) F.clauses[c])) =
                (firsts (·.map R) c F.clauses).set c (firsts R (k + 1) F.clauses[c]) := by simp [cs]
            have get1' : Value.get (cs.map clauseValue).toArray c =
                some (.list ((firsts R k F.clauses[c]).map Lit.value).toArray) := by
              rw [get_map _ _ hcs, hck]; rfl
            have hval : (Value.list #[.int F.clauses[c][k].var, .bool F.clauses[c][k].positive]) = Lit.value F.clauses[c][k] := rfl
            change Stmt.exec _ [X, .list p, .int F.size, .list seen, w, .list (cs.map clauseValue).toArray, .int c, .int k] _ = _ at he
            simp only [Stmt.exec, update, Array.toList_push, Expr.eval, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_succ,
              List.getElem?_cons_zero, Op2.eval, get1', get_map _ _ hk', hl, Lit.value, get0, List.getElem?_toArray,
              get_nat, s.entries _ hvar] at he
            change (match Value.put (.int q[F.clauses[c][k].var]) [.int c, .int k, .int 0] (clausesValue cs) with
              | some new => _ | none => none) = _ at he
            rw [hput, h0] at he
            exact (Option.some.inj he).symm)
        obtain ⟨w2, rfl⟩ := i3
        exact ⟨.int c, w2, by rw [firsts_all, ← firsts_set (·.map R) hc]⟩)
    obtain ⟨w1, w2, rfl⟩ := i2
    obtain ⟨hs, hc⟩ := count_rename hF s.length s.nodup s.bound
    refine ⟨_, hs, ?_⟩
    rw [hc]
    rw [firsts_all] at hr
    exact (Option.some.inj hr).symm

omit hC in
theorem admitted : count.lib.Admitted := by
  intro i f run hf hr hc
  match i with
  | 0 | 1 | 2 | 3 | 4 => cases hf; cases hc
  | 5 => cases hf; cases hr; exact empty_ok rfl
  | 6 => cases hf; cases hr; exact free_ok rfl
  | 7 => cases hf; cases hr; exact forced_ok rfl
  | 8 => cases hf; cases hr; exact merge_ok rfl
  | 9 => cases hf; cases hr; exact permute_ok rfl
  | _ + 10 => cases hf

end Cert.Count
