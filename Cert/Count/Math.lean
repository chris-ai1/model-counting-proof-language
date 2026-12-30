import Cert.Count.Model
/-
Facts about counting. Nothing here is about the language or a library.
-/
namespace Cert

theorem upd_comm {σ : Assignment} {x y : Nat} (h : x ≠ y) (a b : Bool) :
    upd (upd σ x a) y b = upd (upd σ y b) x a := by
  funext z; unfold upd; by_cases h1 : z = x <;> by_cases h2 : z = y <;> simp_all

theorem count_upd {n x : Nat} (h : n ≤ x) (f : Assignment → Bool) (b : Bool) :
    ∀ σ, count n f (upd σ x b) = count n (fun τ => f (upd τ x b)) σ := by
  induction n with
  | zero => intro σ; rfl
  | succ n ih =>
    intro σ
    have e : x ≠ n := by omega
    simp only [count, upd_comm e, ih (by omega)]

theorem count_succ (n : Nat) (f : Assignment → Bool) (σ : Assignment) :
    count (n + 1) f σ = count n (fun τ => f (upd τ n false)) σ + count n (fun τ => f (upd τ n true)) σ := by
  simp only [count, count_upd (Nat.le_refl n)]

theorem count_false (n : Nat) : ∀ σ, count n (fun _ => false) σ = 0 := by
  induction n with
  | zero => intro σ; rfl
  | succ n ih => intro σ; simp [count, ih]

theorem clauseHolds_agree {σ τ : Assignment} {c : List Lit} (h : ∀ l ∈ c, σ l.var = τ l.var) :
    clauseHolds σ c = clauseHolds τ c := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    have := ih fun m hm => h m (List.mem_cons_of_mem _ hm)
    simp only [clauseHolds, List.any_cons, Lit.holds] at *
    rw [h l List.mem_cons_self, this]

theorem all_agree {σ τ : Assignment} {cs : List (List Lit)} (h : ∀ c ∈ cs, ∀ l ∈ c, σ l.var = τ l.var) :
    cs.all (clauseHolds σ) = cs.all (clauseHolds τ) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.all_cons]
    rw [clauseHolds_agree (h c List.mem_cons_self), ih fun d hd => h d (List.mem_cons_of_mem _ hd)]

/-- A formula does not depend on a new variable. -/
theorem all_new {cs : List (List Lit)} {n : Nat} (h : ∀ c ∈ cs, ∀ l ∈ c, l.var < n) (σ : Assignment) (b : Bool) :
    cs.all (clauseHolds (upd σ n b)) = cs.all (clauseHolds σ) :=
  all_agree fun c hc l hl => by have := h c hc l hl; simp [upd, Nat.ne_of_lt this]

theorem all_gate (σ : Assignment) (l : Lit) (cs : List (List Lit)) :
    (cs.map (l :: ·)).all (clauseHolds σ) = (l.holds σ || cs.all (clauseHolds σ)) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.all_cons, ih]
    simp only [clauseHolds, List.any_cons]
    cases l.holds σ <;> simp

/-! Renaming -/

/-- `count`, for any list of variables. -/
def countL : List Nat → (Assignment → Bool) → Assignment → Nat
  | [], f, σ => if f σ then 1 else 0
  | x :: xs, f, σ => countL xs f (upd σ x false) + countL xs f (upd σ x true)

theorem count_eq (n : Nat) (f : Assignment → Bool) : ∀ σ, count n f σ = countL (List.range n).reverse f σ := by
  induction n with
  | zero => intro σ; rfl
  | succ n ih => intro σ; simp [count, List.range_succ, countL, ih]

theorem countL_perm {xs ys : List Nat} (h : xs.Perm ys) (f : Assignment → Bool) :
    ∀ σ, countL xs f σ = countL ys f σ := by
  induction h with
  | nil => intro σ; rfl
  | cons x _ ih => intro σ; simp [countL, ih]
  | swap x y l =>
    intro σ
    by_cases e : x = y
    · subst e; rfl
    · simp only [countL, upd_comm e]; omega
  | trans _ _ h1 h2 => intro σ; rw [h1, h2]

theorem countL_map {ρ : Nat → Nat} (inj : ∀ x y, ρ x = ρ y → x = y) (g : Assignment → Bool) (xs : List Nat) :
    ∀ σ, countL (xs.map ρ) (fun τ => g (τ ∘ ρ)) σ = countL xs g (σ ∘ ρ) := by
  induction xs with
  | nil => intro σ; rfl
  | cons x xs ih =>
    intro σ
    have e (b) : upd σ (ρ x) b ∘ ρ = upd (σ ∘ ρ) x b := by
      funext y
      by_cases h : y = x
      · simp [upd, h]
      · have : ρ y ≠ ρ x := fun e => h (inj _ _ e)
        simp [upd, h, this]
    simp [countL, ih, e]

/-- Distinct numbers below `n`, `n` of them, are all numbers below `n`. -/
theorem perm_of_nodup {xs : List Nat} : ∀ {ys : List Nat}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → ys.length ≤ xs.length →
    xs.Perm ys := by
  induction xs with
  | nil => intro ys _ _ h; cases ys with | nil => exact .nil | cons => simp at h
  | cons x xs ih =>
    intro ys hd hs hl
    have hx := hs x List.mem_cons_self
    have hd := List.nodup_cons.mp hd
    refine (List.Perm.cons x (ih hd.2 ?_ ?_)).trans (List.perm_cons_erase hx).symm
    · intro y hy
      exact (List.mem_erase_of_ne (fun e : y = x => hd.1 (e ▸ hy))).mpr (hs y (List.mem_cons_of_mem _ hy))
    · rw [List.length_erase_of_mem hx]; simp at hl; omega

def rename (p : List Nat) (v : Nat) : Nat := p.getD v v
def renameLit (p : List Nat) (l : Lit) : Lit := ⟨rename p l.var, l.positive⟩

theorem count_rename {F : Formula} {p : List Nat} (hs : F.InScope) (hl : p.length = F.size) (hd : p.Nodup)
    (hb : ∀ v ∈ p, v < F.size) :
    let G : Formula := ⟨F.size, F.clauses.map (·.map (renameLit p))⟩
    G.InScope ∧ G.count = F.count := by
  have lt {v} (h : v < F.size) : rename p v < F.size := by
    simp only [rename, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hl ▸ h), Option.getD_some]
    exact hb _ (List.getElem_mem _)
  have ge {v} (h : ¬ v < F.size) : rename p v = v := by
    simp [rename, List.getD_eq_getElem?_getD, List.getElem?_eq_none (show p.length ≤ v by omega)]
  have inj : ∀ x y, rename p x = rename p y → x = y := by
    intro x y h
    by_cases hx : x < F.size <;> by_cases hy : y < F.size
    · have hx' : x < p.length := by omega
      have hy' : y < p.length := by omega
      simp only [rename, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx', List.getElem?_eq_getElem hy',
        Option.getD_some] at h
      exact (List.Nodup.getElem?_inj hx' hd).mp (by rw [List.getElem?_eq_getElem hx', List.getElem?_eq_getElem hy', h])
    · have := lt hx; rw [h, ge hy] at this; exact absurd this hy
    · have := lt hy; rw [← h, ge hx] at this; exact absurd this hx
    · rwa [ge hx, ge hy] at h
  have map : (List.range F.size).map (rename p) = p := by
    apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    simp [rename, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  refine ⟨?_, ?_⟩
  · intro c hc l hl'
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    obtain ⟨l', hl'', rfl⟩ := List.mem_map.mp hl'
    exact lt (hs c' hc' l' hl'')
  · have holds : Formula.holds ⟨F.size, F.clauses.map (·.map (renameLit p))⟩ = fun τ => F.holds (τ ∘ rename p) := by
      funext τ
      simp only [Formula.holds, List.all_map]
      congr 1
      funext c
      simp only [Function.comp_apply, clauseHolds, List.any_map]
      rfl
    simp only [Formula.count, holds, count_eq]
    rw [← countL_perm (xs := ((List.range F.size).reverse.map (rename p))), countL_map inj]
    · rfl
    · rw [List.map_reverse, map]
      refine (List.reverse_perm p).trans (.trans ?_ (List.reverse_perm _).symm)
      exact perm_of_nodup hd (fun x hx => List.mem_range.mpr (hb x hx)) (by simp [hl])

/-! One more variable -/

theorem holds_eq (F : Formula) : F.holds = fun σ => F.clauses.all (clauseHolds σ) := rfl

theorem count_free {F : Formula} (hs : F.InScope) :
    let G : Formula := ⟨F.size + 1, F.clauses⟩
    G.InScope ∧ G.count = 2 * F.count := by
  refine ⟨fun c hc l hl => Nat.lt_succ_of_lt (hs c hc l hl), ?_⟩
  simp only [Formula.count, count_succ, holds_eq, all_new hs]
  omega

theorem count_forced {F : Formula} (hs : F.InScope) (b : Bool) :
    let G : Formula := ⟨F.size + 1, [⟨F.size, b⟩] :: F.clauses⟩
    G.InScope ∧ G.count = F.count := by
  refine ⟨?_, ?_⟩
  · intro c hc l hl
    rcases List.mem_cons.mp hc with rfl | hc
    · simp at hl; subst hl; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hs c hc l hl)
  · simp only [Formula.count, count_succ, holds_eq, List.all_cons, all_new hs]
    cases b <;> simp [clauseHolds, Lit.holds, upd, count_false]

theorem count_merge {F G : Formula} (hF : F.InScope) (hG : G.InScope) (e : F.size = G.size) :
    let H : Formula := ⟨F.size + 1, F.clauses.map (⟨F.size, true⟩ :: ·) ++ G.clauses.map (⟨F.size, false⟩ :: ·)⟩
    H.InScope ∧ H.count = F.count + G.count := by
  refine ⟨?_, ?_⟩
  · intro c hc l hl
    rcases List.mem_append.mp hc with hc | hc <;> obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc <;>
      rcases List.mem_cons.mp hl with rfl | hl
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hF d hd l hl)
    · exact Nat.lt_succ_self _
    · have := hG d hd l hl; show l.var < F.size + 1; omega
  · have hG' : ∀ c ∈ G.clauses, ∀ l ∈ c, l.var < F.size := fun c hc l hl => e ▸ hG c hc l hl
    simp only [Formula.count, count_succ, holds_eq, List.all_append, all_gate, all_new hF, all_new hG']
    simp [Lit.holds, upd, e]

end Cert
