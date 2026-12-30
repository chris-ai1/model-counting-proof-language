import Components.Proof.Admitted
import Cnf.Proof.Final
/-
What Arjun does to a CNF, as mathematics. `models xs L` is the number of ways to set the variables `xs` that satisfy the clauses `L`.
Nothing here is about the language or the library.
-/
namespace Cert.Arjun
open Cert Cert.Count Cert.Cnf Cert.Components

/-! Counts over a list of variables -/

theorem countL_upd {x : Nat} (b : Bool) (f : Assignment → Bool) : ∀ {xs : List Nat}, x ∉ xs → ∀ σ,
    countL xs f (upd σ x b) = countL xs (fun τ => f (upd τ x b)) σ
  | [], _, σ => rfl
  | y :: xs, h, σ => by
    have hy : y ≠ x := fun e => h (by simp [e])
    have ih := countL_upd b f (xs := xs) fun h' => h (List.mem_cons_of_mem _ h')
    simp only [countL]
    rw [upd_comm hy.symm, upd_comm hy.symm, ih, ih]

theorem countL_add {f f' g : Assignment → Bool} {k : Nat} (h : ∀ σ, (f σ).toNat + (f' σ).toNat = k * (g σ).toNat) :
    ∀ (xs : List Nat) σ, countL xs f σ + countL xs f' σ = k * countL xs g σ
  | [], σ => by
    have e (b : Bool) : (if b then 1 else 0) = b.toNat := by cases b <;> rfl
    simp only [countL, e]; exact h σ
  | x :: xs, σ => by
    have h1 := countL_add h xs (upd σ x false)
    have h2 := countL_add h xs (upd σ x true)
    simp only [countL, Nat.mul_add]; omega

/-- One variable less, if for all values of the others the numbers of values that it can have are as `h` says. -/
theorem countL_less {x : Nat} {xs : List Nat} {f g : Assignment → Bool} {k : Nat} (hx : x ∉ xs)
    (h : ∀ σ, (f (upd σ x false)).toNat + (f (upd σ x true)).toNat = k * (g σ).toNat) (σ) :
    countL (x :: xs) f σ = k * countL xs g σ := by
  simp only [countL]
  rw [countL_upd _ _ hx, countL_upd _ _ hx]
  exact countL_add h xs σ

/-- Other names. -/
theorem countL_move {ρ : Nat → Nat} {all : List Nat} {f g : Assignment → Bool} (inj : ∀ x ∈ all, ∀ y ∈ all, ρ x = ρ y → x = y)
    (h : ∀ σ τ : Assignment, (∀ x ∈ all, σ x = τ (ρ x)) → f σ = g τ) : ∀ {xs : List Nat}, (∀ x ∈ xs, x ∈ all) →
    ∀ σ τ : Assignment, (∀ x ∈ all, x ∉ xs → σ x = τ (ρ x)) → countL xs f σ = countL (xs.map ρ) g τ
  | [], _, σ, τ, e => by simp only [countL, List.map_nil]; rw [h σ τ fun x hx => e x hx (by simp)]
  | x :: xs, hs, σ, τ, e => by
    have hx := hs x List.mem_cons_self
    have step (b : Bool) := countL_move inj h (xs := xs) (fun y hy => hs y (List.mem_cons_of_mem _ hy)) (upd σ x b) (upd τ (ρ x) b)
      (fun y hy hn => by
        by_cases e' : y = x
        · subst e'; simp [upd]
        · have : ρ y ≠ ρ x := fun e'' => e' (inj y hy x hx e'')
          simp only [upd, e', this, ite_false]
          exact e y hy (by simp [e', hn]))
    simp only [countL, List.map_cons, step]

theorem perm_iff {xs ys : List Nat} (hx : xs.Nodup) (hy : ys.Nodup) (h : ∀ v, v ∈ xs ↔ v ∈ ys) : xs.Perm ys :=
  perm_of_nodup hx (fun v hv => (h v).mp hv) (nodup_length hy fun v hv => (h v).mpr hv)

def models (xs : List Nat) (L : List (List Int)) : Nat := countL xs (fun σ => cnf σ L) (fun _ => false)

theorem models_perm {xs ys : List Nat} (h : xs.Perm ys) (L) : models xs L = models ys L := countL_perm h _ _

theorem models_same {xs : List Nat} {L L' : List (List Int)} (h : ∀ σ, cnf σ L = cnf σ L') : models xs L = models xs L' := by
  unfold models; rw [funext h]

/-- The count of `components.lib` -/
theorem table_models {n : Nat} {cs : List (List Int)} (hc : InScope n cs) {xs : List Nat} (hx : xs.Nodup)
    (h : ∀ v, v ∈ xs ↔ 1 ≤ v ∧ v ≤ n) : ((table n).countP fun r => cnf (ofRow r) cs) = models xs cs := by
  let shift (σ : Assignment) : Assignment := fun v => if v = 0 then false else σ (v - 1)
  have e (r : List Bool) : ofRow (false :: r) = shift (ofRow r) := by
    funext v; cases v <;> simp [ofRow, shift]
  rw [table, List.countP_map]
  have := count_rows n fun σ => cnf (shift σ) cs
  rw [show ((fun r => cnf (ofRow r) cs) ∘ fun x => false :: x) = fun r => cnf (shift (ofRow r)) cs from funext fun r => by
    simp only [Function.comp, e], this, count_eq]
  rw [countL_move (ρ := (· + 1)) (all := (List.range n).reverse) (g := fun σ => cnf σ cs) (fun x _ y _ e => by simpa using e)
    (fun σ τ h => cnf_agree hc fun v h1 h2 => by
      have := h (v - 1) (by simp; omega)
      simp only [shift, show v ≠ 0 by omega, ite_false, this]
      congr 1; omega) (fun _ h => h) (fun _ => false) (fun _ => false) (fun _ _ _ => rfl)]
  refine models_perm (perm_iff ?_ hx fun v => ?_) cs
  · unfold List.Nodup
    rw [List.pairwise_map]
    exact ((List.reverse_perm _).symm.nodup List.nodup_range).imp fun h e => h (by omega)
  · rw [h]
    simp only [List.mem_map, List.mem_reverse, List.mem_range]
    exact ⟨fun ⟨w, h1, h2⟩ => by omega, fun h => ⟨v - 1, by omega, by omega⟩⟩

/-! Clauses -/

theorem cnf_iff {σ : Assignment} {L : List (List Int)} : cnf σ L = true ↔ ∀ c ∈ L, clause σ c = true := List.all_eq_true
theorem clause_iff {σ : Assignment} {c : List Int} : clause σ c = true ↔ ∃ l ∈ c, lit σ l = true := List.any_eq_true

theorem cnf_perm {σ : Assignment} {L L' : List (List Int)} (h : L.Perm L') : cnf σ L = cnf σ L' :=
  Bool.eq_iff_iff.mpr (by simp only [cnf_iff, h.mem_iff])

theorem lit_upd {σ : Assignment} {x : Nat} {b : Bool} {l : Int} (h : l.natAbs ≠ x) : lit (upd σ x b) l = lit σ l :=
  lit_agree (by simp [upd, h])

theorem clause_upd {σ : Assignment} {x : Nat} {b : Bool} {c : List Int} (h : ∀ l ∈ c, l.natAbs ≠ x) :
    clause (upd σ x b) c = clause σ c :=
  Bool.eq_iff_iff.mpr (by
    simp only [clause_iff]
    exact ⟨fun ⟨l, hl, e⟩ => ⟨l, hl, lit_upd (h l hl) ▸ e⟩, fun ⟨l, hl, e⟩ => ⟨l, hl, (lit_upd (h l hl)).symm ▸ e⟩⟩)

/-- Is `l` true in `σ`, and not on `x`? -/
def litNot (x : Int) (σ : Assignment) (l : Int) : Bool := lit σ l && !decide (l = x) && !decide (l = -x)

theorem litNot_iff {x : Int} {σ : Assignment} {l : Int} : litNot x σ l = true ↔ lit σ l = true ∧ l ≠ x ∧ l ≠ -x := by
  simp [litNot, and_assoc]

theorem toNat_zero {b : Bool} (h : ¬ b = true) : b.toNat = 0 := by cases b <;> simp_all
theorem toNat_one {b : Bool} (h : b = true) : b.toNat = 1 := by rw [h]; rfl

/-- A variable goes that the others define. `Y`: the clauses with it. `N`: those with its negation. `R`: those that stay. -/
theorem models_elim {x : Nat} {xs : List Nat} {L Y N R : List (List Int)} (hx : x ∉ xs) (h0 : 1 ≤ x)
    (hL : ∀ c, c ∈ L ↔ c ∈ Y ∨ c ∈ N ∨ c ∈ R)
    (hY : ∀ c ∈ Y, (x : Int) ∈ c ∧ -(x : Int) ∉ c) (hN : ∀ c ∈ N, -(x : Int) ∈ c ∧ (x : Int) ∉ c)
    (hR : ∀ c ∈ R, (x : Int) ∉ c ∧ -(x : Int) ∉ c)
    (hd : ∀ σ, ¬ ∀ c ∈ L, ∃ l ∈ c, litNot x σ l = true)
    (hr : ∀ a ∈ Y, ∀ b ∈ N, ∀ σ, cnf σ R = true → (∃ l ∈ a, l ≠ x ∧ lit σ l = true) ∨ ∃ l ∈ b, l ≠ -(x : Int) ∧ lit σ l = true) :
    models (x :: xs) L = models xs R := by
  have key := countL_less (f := fun σ => cnf σ L) (g := fun σ => cnf σ R) (k := 1) hx (fun σ => ?_) (fun _ => false)
  · rw [Nat.one_mul] at key; exact key
  have stay (b) : ∀ c ∈ R, clause (upd σ x b) c = clause σ c := fun c hc => clause_upd fun l hl e => by
    have := hR c hc
    rcases (by omega : l = x ∨ l = -(x : Int)) with e | e <;> subst e
    · exact this.1 hl
    · exact this.2 hl
  have pos (b) : lit (upd σ x b) x = b := by simp [lit, upd]
  have neg (b) : lit (upd σ x b) (-(x : Int)) = !b := by rw [lit_neg (by omega), pos]
  have other {b l} (h1 : l ≠ (x : Int)) (h2 : l ≠ -(x : Int)) : lit (upd σ x b) l = lit σ l := lit_upd (by omega)
  -- Both values are not possible.
  have two : ¬ (cnf (upd σ x false) L = true ∧ cnf (upd σ x true) L = true) := by
    rintro ⟨h1, h2⟩
    refine hd σ fun c hc => ?_
    obtain ⟨l1, m1, e1⟩ := clause_iff.mp (cnf_iff.mp h1 c hc)
    obtain ⟨l2, m2, e2⟩ := clause_iff.mp (cnf_iff.mp h2 c hc)
    have n1 : l1 ≠ x := fun e => by rw [e, pos] at e1; cases e1
    have n2 : l2 ≠ -(x : Int) := fun e => by rw [e, neg] at e2; cases e2
    by_cases n3 : l1 = -(x : Int)
    · by_cases n4 : l2 = x
      · subst n3; subst n4
        rcases (hL c).mp hc with h | h | h
        · exact absurd m1 (hY c h).2
        · exact absurd m2 (hN c h).2
        · exact absurd m1 (hR c h).2
      · exact ⟨l2, m2, litNot_iff.mpr ⟨other n4 n2 ▸ e2, n4, n2⟩⟩
    · exact ⟨l1, m1, litNot_iff.mpr ⟨other n1 n3 ▸ e1, n1, n3⟩⟩
  by_cases hs : cnf σ R = true
  · -- One is.
    have one : cnf (upd σ x false) L = true ∨ cnf (upd σ x true) L = true := by
      by_cases hy : ∀ a ∈ Y, ∃ l ∈ a, l ≠ x ∧ lit σ l = true
      · left
        refine cnf_iff.mpr fun c hc => ?_
        rcases (hL c).mp hc with h | h | h
        · obtain ⟨l, m, n, e⟩ := hy c h
          exact clause_iff.mpr ⟨l, m, by rw [other n fun e => (hY c h).2 (e ▸ m), e]⟩
        · exact clause_iff.mpr ⟨_, (hN c h).1, neg _⟩
        · rw [stay _ c h]; exact cnf_iff.mp hs c h
      · right
        obtain ⟨a, ha⟩ := Classical.not_forall.mp hy
        obtain ⟨ha, hn⟩ := Classical.not_imp.mp ha
        refine cnf_iff.mpr fun c hc => ?_
        rcases (hL c).mp hc with h | h | h
        · exact clause_iff.mpr ⟨_, (hY c h).1, pos _⟩
        · obtain ⟨l, m, n, e⟩ := (hr a ha c h σ hs).resolve_left hn
          exact clause_iff.mpr ⟨l, m, by rw [other (fun e => (hN c h).2 (e ▸ m)) n, e]⟩
        · rw [stay _ c h]; exact cnf_iff.mp hs c h
    show _ + _ = _
    simp only [toNat_one hs]
    cases h1 : cnf (upd σ x false) L <;> cases h2 : cnf (upd σ x true) L <;> simp_all
  · have no (b) : ¬ cnf (upd σ x b) L = true := fun h => hs (cnf_iff.mpr fun c hc => by
      rw [← stay b c hc]; exact cnf_iff.mp h c ((hL c).mpr (.inr (.inr hc))))
    simp only [toNat_zero hs, toNat_zero (no _)]

/-- A variable goes that is in no clause. -/
theorem models_free {x : Nat} {xs : List Nat} {L : List (List Int)} (hx : x ∉ xs) (h : ∀ c ∈ L, ∀ l ∈ c, l.natAbs ≠ x) :
    models (x :: xs) L = 2 * models xs L := by
  refine countL_less hx (fun σ => ?_) _
  have same (b) : cnf (upd σ x b) L = cnf σ L := Bool.eq_iff_iff.mpr (by
    simp only [cnf_iff]
    exact forall_congr' fun c => forall_congr' fun hc => by rw [clause_upd (h c hc)])
  simp only [same]; omega

/-- The clauses that say that `on` is true if all of `ls` are. -/
def defines (on : Int) (ls : List Int) : List (List Int) := ls.map (fun l => [-on, l]) ++ [on :: ls.map (- ·)]

/-- A new variable, with its definition. -/
theorem models_gate {on : Int} {xs : List Nat} {ls : List Int} {L : List (List Int)} (h0 : on ≠ 0) (hx : on.natAbs ∉ xs)
    (hL : ∀ c ∈ L, ∀ l ∈ c, l.natAbs ∈ xs) (hl : ∀ l ∈ ls, l ≠ 0 ∧ l.natAbs ∈ xs) :
    models (on.natAbs :: xs) (L ++ defines on ls) = models xs L := by
  have key := countL_less (f := fun σ => cnf σ (L ++ defines on ls)) (g := fun σ => cnf σ L) (k := 1) hx (fun σ => ?_) (fun _ => false)
  · rw [Nat.one_mul] at key; exact key
  have same (b) : cnf (upd σ on.natAbs b) L = cnf σ L := Bool.eq_iff_iff.mpr (by
    simp only [cnf_iff]
    exact forall_congr' fun c => forall_congr' fun hc => by
      rw [clause_upd fun l hl e => hx (by rw [← e]; exact hL c hc l hl)])
  have son (b) : lit (upd σ on.natAbs b) on = (b == decide (0 < on)) := by
    unfold lit upd
    by_cases h : on < 0
    · simp [h, show ¬ 0 < on by omega]
    · simp [h, show 0 < on by omega]
  have other {b l} (h : l ∈ ls) : lit (upd σ on.natAbs b) l = lit σ l := lit_upd fun e => hx (by rw [← e]; exact (hl l h).2)
  have defs (b) : cnf (upd σ on.natAbs b) (defines on ls) = ((b == decide (0 < on)) == ls.all (lit σ)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [cnf_iff, defines, List.mem_append, List.mem_map, List.mem_singleton]
    constructor
    · intro h
      have long := clause_iff.mp (h _ (.inr rfl))
      rw [beq_iff_eq, ← son]
      cases e : lit (upd σ on.natAbs b) on
      · obtain ⟨l, m, hl'⟩ := long
        rcases List.mem_cons.mp m with rfl | m
        · rw [e] at hl'; cases hl'
        · obtain ⟨k, mk, rfl⟩ := List.mem_map.mp m
          rw [lit_neg (hl k mk).1, other mk] at hl'
          refine (List.all_eq_false.mpr ⟨k, mk, ?_⟩).symm
          simpa using hl'
      · refine (List.all_eq_true.mpr fun l m => ?_).symm
        obtain ⟨k, mk, ek⟩ := clause_iff.mp (h _ (.inl ⟨l, m, rfl⟩))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mk
        rcases mk with rfl | rfl
        · rw [lit_neg h0, e] at ek; cases ek
        · rwa [other m] at ek
    · intro h
      rw [beq_iff_eq, ← son] at h
      rintro c (⟨l, m, rfl⟩ | rfl)
      · cases e : lit (upd σ on.natAbs b) on
        · exact clause_iff.mpr ⟨_, List.mem_cons_self, by rw [lit_neg h0, e]; rfl⟩
        · rw [e] at h
          exact clause_iff.mpr ⟨l, by simp, by rw [other m]; exact List.all_eq_true.mp h.symm l m⟩
      · cases e : lit (upd σ on.natAbs b) on
        · rw [e] at h
          obtain ⟨l, m, hf⟩ := List.all_eq_false.mp h.symm
          exact clause_iff.mpr ⟨-l, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l, m, rfl⟩), by
            rw [lit_neg (hl l m).1, other m]; simpa using hf⟩
        · exact clause_iff.mpr ⟨on, List.mem_cons_self, e⟩
  have split (b) : cnf (upd σ on.natAbs b) (L ++ defines on ls) = (cnf σ L && ((b == decide (0 < on)) == ls.all (lit σ))) := by
    rw [← defs, ← same b, cnf, List.all_append]; rfl
  simp only [split]
  cases cnf σ L <;> cases ls.all (lit σ) <;> cases decide (0 < on) <;> rfl

/-- New names for the literals of a clause. -/
def renameWith (ρ : Nat → Nat) (l : Int) : Int := if l < 0 then -(ρ l.natAbs : Int) else ρ l.natAbs

theorem models_rename {ρ : Nat → Nat} {xs : List Nat} {L : List (List Int)} (inj : ∀ x ∈ xs, ∀ y ∈ xs, ρ x = ρ y → x = y)
    (hp : ∀ x ∈ xs, 1 ≤ ρ x) (hL : ∀ c ∈ L, ∀ l ∈ c, l.natAbs ∈ xs) :
    models (xs.map ρ) (L.map (·.map (renameWith ρ))) = models xs L := by
  refine (countL_move inj (fun σ τ h => ?_) (fun _ h => h) _ _ fun _ _ _ => rfl).symm
  have key (l : Int) (hl : l.natAbs ∈ xs) : lit τ (renameWith ρ l) = lit σ l := by
    have := hp _ hl
    unfold renameWith lit
    by_cases h1 : l < 0
    · simp [h1, h _ hl]; omega
    · simp only [h1, ite_false, Int.natAbs_natCast, h _ hl]
      rw [ite_eq_right (by omega)]
  apply Bool.eq_iff_iff.mpr
  simp only [cnf, clause, List.all_map, List.all_eq_true, Function.comp, List.any_map, List.any_eq_true]
  refine forall_congr' fun c => forall_congr' fun hc => exists_congr fun l => and_congr_right fun hl => ?_
  rw [key l (hL c hc l hl)]

/-! The clauses that are still there -/

def alive : List (List Int) → List Bool → List (List Int)
  | c :: cs, b :: bs => if b then c :: alive cs bs else alive cs bs
  | _, _ => []

theorem alive_all : ∀ cs : List (List Int), alive cs (List.replicate cs.length true) = cs
  | [] => rfl
  | c :: cs => by simp [alive, List.replicate_succ, alive_all cs]

theorem mem_alive {c : List Int} : ∀ {cs : List (List Int)} {bs : List Bool} {i : Nat}, cs[i]? = some c → bs[i]? = some true → c ∈ alive cs bs
  | [], _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | d :: cs, b :: bs, 0, h, h' => by simp at h h'; simp [alive, h, h']
  | d :: cs, b :: bs, i + 1, h, h' => by
    have := mem_alive (cs := cs) (bs := bs) (i := i) (by simpa using h) (by simpa using h')
    unfold alive
    split
    · exact List.mem_cons_of_mem _ this
    · exact this

theorem alive_append : ∀ {cs : List (List Int)} {bs : List Bool} (ds bs'), cs.length = bs.length →
    alive (cs ++ ds) (bs ++ bs') = alive cs bs ++ alive ds bs'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | c :: cs, b :: bs, ds, bs', h => by
    have := alive_append (cs := cs) (bs := bs) ds bs' (by simpa using h)
    cases b <;> simp [alive, this]

theorem alive_push {cs : List (List Int)} {bs : List Bool} (c) (h : cs.length = bs.length) :
    alive (cs ++ [c]) (bs ++ [true]) = alive cs bs ++ [c] := alive_append [c] [true] h

theorem alive_drop {c : List Int} : ∀ {cs : List (List Int)} {bs : List Bool} {i : Nat}, cs[i]? = some c → bs[i]? = some true →
    (alive cs bs).Perm (c :: alive cs (bs.set i false))
  | [], _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | d :: cs, b :: bs, 0, h, h' => by simp at h h'; simp [alive, h, h']
  | d :: cs, b :: bs, i + 1, h, h' => by
    have := alive_drop (cs := cs) (bs := bs) (i := i) (by simpa using h) (by simpa using h')
    cases b
    · simpa [alive] using this
    · simp only [alive, List.set_cons_succ, ite_true]
      exact (this.cons d).trans (.swap _ _ _)

/-- How often a literal is in these clauses. -/
def tally (L : List (List Int)) (l : Int) : Nat := (L.map (·.count l)).sum

@[simp] theorem tally_nil (l) : tally [] l = 0 := rfl
@[simp] theorem tally_cons (c L l) : tally (c :: L) l = c.count l + tally L l := by simp [tally]
@[simp] theorem tally_append (L M l) : tally (L ++ M) l = tally L l + tally M l := by simp [tally]
theorem tally_perm {L M : List (List Int)} (h : L.Perm M) (l) : tally L l = tally M l := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; omega
  | trans _ _ h1 h2 => rw [h1, h2]
theorem tally_zero {L : List (List Int)} {l : Int} (h : tally L l = 0) : ∀ c ∈ L, l ∉ c := by
  induction L with
  | nil => simp
  | cons d L ih =>
    simp only [tally_cons, Nat.add_eq_zero_iff] at h
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact List.count_eq_zero.mp h.1
    · exact ih h.2 c hc

theorem tally_defines (on l : Int) (ls : List Int) :
    tally (defines on ls) l = ls.count l + ls.length * [-on].count l + ([on].count l + (ls.map (- ·)).count l) := by
  have : tally (ls.map fun k => [-on, k]) l = ls.count l + ls.length * [-on].count l := by
    induction ls with
    | nil => simp
    | cons k ls ih =>
      simp only [List.map_cons, tally_cons, ih, List.length_cons, Nat.succ_mul, List.count_cons, List.count_nil]; omega
  simp only [defines, tally_append, this, tally_cons, tally_nil, List.count_cons, List.count_nil]; omega

end Cert.Arjun
