import Diagrams.Proof.Math
import Components.Proof.Math
/-
What a `Relation` says, as mathematics, and why each function of `diagrams.lib` gives one: the diagram of a clause, `and`, `exists`,
and the count. Nothing here is about the language or the library.
-/
namespace Cert.Diagrams
open Cert Cert.Cnf Cert.Components

/-- A diagram over the variables 1 .. n. -/
def ShapedIn (n : Nat) (ns : List Nd) : Prop := Shaped ns ∧ ∀ i (h : i < ns.length), ns[i].1 ≤ n

/-- The value of a node depends only on the variables that the nodes test. -/
theorem ev_on {ns : List Nd} (hs : Shaped ns) {σ τ : Assignment} (h : ∀ i (hi : i < ns.length), 2 ≤ i → σ ns[i].1 = τ ns[i].1) :
    ∀ i, i < ns.length → ev ns σ i = ev ns τ i := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    by_cases h2 : 2 ≤ i
    · obtain ⟨-, hlo, hhi⟩ := (hs.2 i hi).2 h2
      rw [ev_node hs σ hi h2, ev_node hs τ hi h2, h i hi h2, ih _ hhi (by omega), ih _ hlo (by omega)]
    · have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · rw [ev_zero hs, ev_zero hs]
      · rw [ev_one hs, ev_one hs]

theorem ev_agree {n : Nat} {ns : List Nd} (hs : ShapedIn n ns) {σ τ : Assignment} (h : ∀ v, 1 ≤ v → v ≤ n → σ v = τ v) {i : Nat}
    (hi : i < ns.length) : ev ns σ i = ev ns τ i :=
  ev_on hs.1 (fun j hj h2 => h _ ((hs.1.2 j hj).2 h2).1 (hs.2 j hj)) i hi

/-! One more node -/

theorem vals_push (ns : List Nd) (d : Nd) (σ : Assignment) : vals (ns ++ [d]) σ = next σ (vals ns σ) d := by
  simp [vals, List.foldl_append]

theorem vals_length (ns : List Nd) (σ : Assignment) : (vals ns σ).length = ns.length := by
  simp [vals, foldl_length]

theorem ev_push_old (ns : List Nd) (d : Nd) (σ : Assignment) {i : Nat} (h : i < ns.length) : ev (ns ++ [d]) σ i = ev ns σ i := by
  simp only [ev, vals_push, next, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by rw [vals_length]; exact h)]

theorem shaped_push {ns : List Nd} (hs : Shaped ns) {d : Nd} (hv : 0 < d.1) (hlo : d.2.1 < ns.length) (hhi : d.2.2 < ns.length) :
    Shaped (ns ++ [d]) := by
  refine ⟨by simp; have := hs.1; omega, fun i hi => ?_⟩
  by_cases h : i < ns.length
  · rw [List.getElem_append_left h]; exact hs.2 i h
  · have e : i = ns.length := by simp at hi; omega
    subst e
    have := hs.1
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
    exact ⟨fun h => by omega, fun _ => ⟨hv, hlo, hhi⟩⟩

theorem shapedIn_push {n : Nat} {ns : List Nd} (hs : ShapedIn n ns) {d : Nd} (hv : 0 < d.1) (hn : d.1 ≤ n) (hlo : d.2.1 < ns.length)
    (hhi : d.2.2 < ns.length) : ShapedIn n (ns ++ [d]) := by
  refine ⟨shaped_push hs.1 hv hlo hhi, fun i hi => ?_⟩
  by_cases h : i < ns.length
  · rw [List.getElem_append_left h]; exact hs.2 i h
  · have e : i = ns.length := by simp at hi; omega
    subst e
    simpa [List.getElem_append_right (Nat.le_refl _)] using hn

theorem ev_push_new {ns : List Nd} (hs : Shaped ns) {d : Nd} (hv : 0 < d.1) (hlo : d.2.1 < ns.length) (hhi : d.2.2 < ns.length)
    (σ : Assignment) : ev (ns ++ [d]) σ ns.length = if σ d.1 then ev ns σ d.2.2 else ev ns σ d.2.1 := by
  have h2 := hs.1
  rw [ev_node (shaped_push hs hv hlo hhi) σ (by simp) h2]
  simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
  rw [ev_push_old ns d σ hhi, ev_push_old ns d σ hlo]

/-! The diagram of a clause: a chain -/

/-- The node for the literal `l`, above the node `under`. -/
def litNode (l : Int) (under : Nat) : Nd := if l < 0 then (l.natAbs, 1, under) else (l.natAbs, under, 1)

/-- One more literal on top: the new node is the root. -/
def grow (p : List Nd × Nat) (l : Int) : List Nd × Nat := (p.1 ++ [litNode l p.2], p.1.length)

def base : List Nd := [(0, 0, 0), (0, 0, 0)]

theorem base_shaped (n : Nat) : ShapedIn n base := by
  refine ⟨⟨by simp [base], fun i hi => ?_⟩, fun i hi => ?_⟩
  · have : i = 0 ∨ i = 1 := by simp [base] at hi; omega
    rcases this with rfl | rfl <;> exact ⟨fun _ => rfl, fun h => by omega⟩
  · have : i = 0 ∨ i = 1 := by simp [base] at hi; omega
    rcases this with rfl | rfl <;> simp [base]

theorem grow_ok {n : Nat} {p : List Nd × Nat} {l : Int} (hs : ShapedIn n p.1) (hr : p.2 < p.1.length) (h0 : l ≠ 0) (hn : l.natAbs ≤ n) :
    ShapedIn n (grow p l).1 ∧ (grow p l).2 < (grow p l).1.length ∧ (grow p l).1.length = p.1.length + 1 ∧
      ∀ σ, ev (grow p l).1 σ (grow p l).2 = (ev p.1 σ p.2 || lit σ l) := by
  have h2 := hs.1.1
  have hv : 0 < (litNode l p.2).1 := by unfold litNode; split <;> simp <;> omega
  have hvn : (litNode l p.2).1 ≤ n := by unfold litNode; split <;> simpa using hn
  have hlo : (litNode l p.2).2.1 < p.1.length := by unfold litNode; split <;> simp <;> omega
  have hhi : (litNode l p.2).2.2 < p.1.length := by unfold litNode; split <;> simp <;> omega
  refine ⟨shapedIn_push hs hv hvn hlo hhi, by simp [grow], by simp [grow], fun σ => ?_⟩
  show ev (p.1 ++ [litNode l p.2]) σ p.1.length = _
  rw [ev_push_new hs.1 hv hlo hhi]
  unfold litNode lit
  by_cases hl : l < 0
  · simp only [hl, ite_true, ev_one hs.1]
    cases σ l.natAbs <;> simp
  · simp only [hl, ite_false, ev_one hs.1]
    cases σ l.natAbs <;> simp

theorem chain_ok {n : Nat} : ∀ (ls : List Int) (p : List Nd × Nat), ShapedIn n p.1 → p.2 < p.1.length → (∀ l ∈ ls, l ≠ 0 ∧ l.natAbs ≤ n) →
    ShapedIn n (ls.foldl grow p).1 ∧ (ls.foldl grow p).2 < (ls.foldl grow p).1.length ∧
      ∀ σ, ev (ls.foldl grow p).1 σ (ls.foldl grow p).2 = (ev p.1 σ p.2 || ls.any (lit σ))
  | [], p, hs, hr, _ => ⟨hs, hr, fun σ => by simp⟩
  | l :: ls, p, hs, hr, hl => by
    obtain ⟨h1, h2, -, h4⟩ := grow_ok hs hr (hl l List.mem_cons_self).1 (hl l List.mem_cons_self).2
    obtain ⟨g1, g2, g3⟩ := chain_ok ls (grow p l) h1 h2 fun m hm => hl m (List.mem_cons_of_mem _ hm)
    exact ⟨g1, g2, fun σ => by rw [List.foldl_cons, g3, h4, List.any_cons, Bool.or_assoc]⟩

/-! Relations -/

/-- The node is true for every model. Where it is true, the variables in `H` can be set in another way so that the clauses in `K` are
true because of the variables in `V`. -/
structure RelOk (cs : List (List Int)) (n V K H : Nat) (ns : List Nd) (root : Nat) : Prop where
  models : ∀ σ, cnf σ cs = true → ev ns σ root = true
  ways : ∀ σ, ev ns σ root = true → ∃ τ, Settled cs n V K τ ∧ ∀ v, 1 ≤ v → v ≤ n → H.testBit v = false → τ v = σ v

theorem apart_bit {A B v : Nat} (h : A &&& B = 0) (ha : A.testBit v = true) (hb : B.testBit v = true) : False := by
  have := congrArg (·.testBit v) h
  simp [Nat.testBit_and, ha, hb] at this

/-- The diagram of one clause. `V` has its variables. -/
theorem RelOk.clause {cs : List (List Int)} {n V i : Nat} {c : List Int} {ns : List Nd} {root : Nat} (hc : cs[i]? = some c)
    (hV : ∀ l ∈ c, In n V l.natAbs) (he : ∀ σ, ev ns σ root = Cnf.clause σ c) : RelOk cs n V (2 ^ i) 0 ns root := by
  refine ⟨fun σ h => ?_, fun σ h => ⟨σ, fun j d hd hj => ?_, fun _ _ _ _ => rfl⟩⟩
  · rw [he]
    exact List.all_eq_true.mp h c (List.mem_of_getElem? hc)
  · rw [Nat.testBit_two_pow, decide_eq_true_eq] at hj
    subst hj
    cases hc.symm.trans hd
    rw [he, Cnf.clause, List.any_eq_true] at h
    obtain ⟨l, hl, e⟩ := h
    exact ⟨l, hl, hV l hl, e⟩

/-- The diagram that is always true says nothing about clauses. -/
theorem RelOk.top {cs : List (List Int)} {n V : Nat} {ns : List Nd} (hs : Shaped ns) : RelOk cs n V 0 0 ns 1 :=
  ⟨fun σ _ => ev_one hs σ, fun σ _ => ⟨σ, fun j d _ hj => by simp at hj, fun _ _ _ _ => rfl⟩⟩

/-- Both. A variable that is hidden in one is no variable of the other. -/
theorem RelOk.and {cs : List (List Int)} {n V W K K' H H' : Nat} {xs ys ns : List Nd} {rx ry root : Nat}
    (hx : RelOk cs n V K H xs rx) (hy : RelOk cs n W K' H' ys ry) (d1 : H &&& W = 0) (d2 : H' &&& V = 0)
    (he : ∀ σ, ev ns σ root = (ev xs σ rx && ev ys σ ry)) : RelOk cs n (V ||| W) (K ||| K') (H ||| H') ns root := by
  refine ⟨fun σ h => by rw [he, hx.models σ h, hy.models σ h]; rfl, fun σ h => ?_⟩
  rw [he, Bool.and_eq_true] at h
  obtain ⟨τ, sx, ax⟩ := hx.ways σ h.1
  obtain ⟨τ', sy, ay⟩ := hy.ways σ h.2
  refine ⟨fun v => if H.testBit v then τ v else if H'.testBit v then τ' v else σ v, ?_, fun v h1 h2 hv => ?_⟩
  · refine (sx.keep fun v hv => ⟨in_or.mpr (.inl hv), ?_⟩).or (sy.keep fun v hv => ⟨in_or.mpr (.inr hv), ?_⟩)
    · by_cases e : H.testBit v = true
      · simp [e]
      · have e' : H'.testBit v = false := by
          cases e' : H'.testBit v
          · rfl
          · exact (apart_bit d2 e' hv.2.2).elim
        simp only [e, e', Bool.false_eq_true, ite_false]
        exact (ax v hv.1 hv.2.1 (by simpa using e)).symm
    · have e : H.testBit v = false := by
        cases e : H.testBit v
        · rfl
        · exact (apart_bit d1 e hv.2.2).elim
      simp only [e, Bool.false_eq_true, ite_false]
      by_cases e' : H'.testBit v = true
      · simp [e']
      · simp only [e']
        exact (ay v hv.1 hv.2.1 (by simpa using e')).symm
  · rw [Nat.testBit_or, Bool.or_eq_false_iff] at hv
    simp [hv.1, hv.2]

/-- A variable is hidden now: the `or` of the two diagrams where it is false, and true. -/
theorem RelOk.hide {cs : List (List Int)} {n V K H v : Nat} {xs ns : List Nd} {rx root : Nat} (hx : RelOk cs n V K H xs rx)
    (he : ∀ σ, ev ns σ root = (ev xs (upd σ v false) rx || ev xs (upd σ v true) rx)) : RelOk cs n V K (H ||| 2 ^ v) ns root := by
  have same (σ : Assignment) : upd σ v (σ v) = σ := by
    funext w; unfold upd; split <;> simp_all
  refine ⟨fun σ h => ?_, fun σ h => ?_⟩
  · have := hx.models σ h
    have s := same σ
    rw [he]
    cases e : σ v
    · rw [e] at s; rw [s, this]; rfl
    · rw [e] at s; rw [s, this]; simp
  · rw [he, Bool.or_eq_true] at h
    have key (b : Bool) (h : ev xs (upd σ v b) rx = true) :
        ∃ τ, Settled cs n V K τ ∧ ∀ w, 1 ≤ w → w ≤ n → (H ||| 2 ^ v).testBit w = false → τ w = σ w := by
      obtain ⟨τ, s, a⟩ := hx.ways _ h
      refine ⟨τ, s, fun w h1 h2 hw => ?_⟩
      rw [Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_two_pow, decide_eq_false_iff_not] at hw
      rw [a w h1 h2 hw.1]
      have ne : w ≠ v := fun e => hw.2 e.symm
      simp [upd, ne]
    exact h.elim (key false) (key true)

/-! Counting -/

/-- All ways to set the variables `xs`; the others are as in `σ`. -/
def ways : List Nat → Assignment → List Assignment
  | [], σ => [σ]
  | x :: xs, σ => ways xs (upd σ x false) ++ ways xs (upd σ x true)

theorem ways_length : ∀ (xs : List Nat) (σ : Assignment), (ways xs σ).length = 2 ^ xs.length
  | [], _ => rfl
  | x :: xs, σ => by simp [ways, ways_length xs, Nat.pow_succ]; omega

theorem ways_out : ∀ {xs : List Nat} {σ τ : Assignment}, τ ∈ ways xs σ → ∀ v, v ∉ xs → τ v = σ v
  | [], σ, τ, h, v, _ => by simp [ways] at h; rw [h]
  | x :: xs, σ, τ, h, v, hv => by
    simp only [List.mem_cons, not_or] at hv
    rcases List.mem_append.mp h with h | h <;> rw [ways_out h v hv.2] <;> simp [upd, hv.1]

theorem ways_all : ∀ {xs : List Nat} {σ τ : Assignment}, (∀ v, v ∉ xs → τ v = σ v) → τ ∈ ways xs σ
  | [], σ, τ, h => by
    have : τ = σ := funext fun v => h v (by simp)
    simp [ways, this]
  | x :: xs, σ, τ, h => by
    have key : τ ∈ ways xs (upd σ x (τ x)) := ways_all fun v hv => by
      by_cases e : v = x
      · simp [upd, e]
      · simp only [upd, e, ite_false]; exact h v (by simp [e, hv])
    unfold ways
    cases e : τ x
    · exact List.mem_append_left _ (e ▸ key)
    · exact List.mem_append_right _ (e ▸ key)

theorem ways_distinct : ∀ {xs : List Nat} (σ : Assignment), xs.Nodup → (ways xs σ).Pairwise fun a b => ∃ x ∈ xs, a x ≠ b x
  | [], σ, _ => by simp [ways]
  | x :: xs, σ, hd => by
    obtain ⟨hx, hd⟩ := List.nodup_cons.mp hd
    unfold ways
    rw [List.pairwise_append]
    refine ⟨(ways_distinct _ hd).imp fun ⟨y, hy, e⟩ => ⟨y, List.mem_cons_of_mem _ hy, e⟩,
      (ways_distinct _ hd).imp fun ⟨y, hy, e⟩ => ⟨y, List.mem_cons_of_mem _ hy, e⟩, fun a ha b hb => ⟨x, List.mem_cons_self, ?_⟩⟩
    rw [ways_out ha x hx, ways_out hb x hx]
    simp [upd]

theorem ways_upd : ∀ {xs : List Nat} (σ : Assignment) {v : Nat} (b : Bool), v ∉ xs → ways xs (upd σ v b) = (ways xs σ).map (upd · v b)
  | [], σ, v, b, _ => rfl
  | x :: xs, σ, v, b, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [ways, List.map_append]
    rw [upd_comm h.1, upd_comm h.1, ways_upd _ b h.2, ways_upd _ b h.2]

/-- A function that tests `v`, and is then one of two functions that do not depend on `v`: half of the ways of each. -/
theorem count_node {f g h : Assignment → Bool} {v : Nat} (hf : ∀ τ, f τ = if τ v then g τ else h τ)
    (hg : ∀ τ b, g (upd τ v b) = g τ) (hh : ∀ τ b, h (upd τ v b) = h τ) :
    ∀ {xs : List Nat} (σ : Assignment), xs.Nodup → v ∈ xs →
      2 * (ways xs σ).countP f = (ways xs σ).countP g + (ways xs σ).countP h
  | [], _, _, hv => by simp at hv
  | x :: xs, σ, hd, hv => by
    obtain ⟨hx, hd⟩ := List.nodup_cons.mp hd
    simp only [ways, List.countP_append]
    by_cases e : x = v
    · subst e
      have indep (k : Assignment → Bool) (hk : ∀ τ b, k (upd τ x b) = k τ) (b : Bool) :
          (ways xs (upd σ x b)).countP k = (ways xs σ).countP k := by
        rw [ways_upd σ b hx, List.countP_map]
        exact List.countP_congr fun τ _ => by simp [hk]
      have e0 : (ways xs (upd σ x false)).countP f = (ways xs (upd σ x false)).countP h :=
        List.countP_congr fun τ hτ => by rw [hf, ways_out hτ x hx]; simp [upd]
      have e1 : (ways xs (upd σ x true)).countP f = (ways xs (upd σ x true)).countP g :=
        List.countP_congr fun τ hτ => by rw [hf, ways_out hτ x hx]; simp [upd]
      rw [e0, e1, indep h hh, indep g hg, indep g hg, indep h hh]
      omega
    · have hv : v ∈ xs := (List.mem_cons.mp hv).resolve_left fun e' => e e'.symm
      have := count_node hf hg hh (upd σ x false) hd hv
      have := count_node hf hg hh (upd σ x true) hd hv
      omega

/-- The value of a node does not depend on a variable of lower rank than its own. -/
theorem ev_rank {ns : List Nd} (hs : Shaped ns) {rank : Nat → Int}
    (hr : ∀ i (h : i < ns.length), 2 ≤ i → (ns[i].2.1 < 2 ∨ rank ns[i].1 < rank (ns.getD ns[i].2.1 (0, 0, 0)).1) ∧
      (ns[i].2.2 < 2 ∨ rank ns[i].1 < rank (ns.getD ns[i].2.2 (0, 0, 0)).1)) :
    ∀ i (h : i < ns.length) (u : Nat), (i < 2 ∨ rank u < rank ns[i].1) → ∀ τ b, ev ns (upd τ u b) i = ev ns τ i := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi u hu τ b
    by_cases h2 : 2 ≤ i
    · have hu : rank u < rank ns[i].1 := hu.resolve_left (by omega)
      obtain ⟨-, hlo, hhi⟩ := (hs.2 i hi).2 h2
      obtain ⟨r1, r2⟩ := hr i hi h2
      have ne : ns[i].1 ≠ u := fun e => by rw [e] at hu; omega
      have get (j) (hj : j < ns.length) : ns.getD j (0, 0, 0) = ns[j] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      rw [get _ (by omega)] at r1 r2
      rw [ev_node hs _ hi h2, ev_node hs τ hi h2, ih _ hlo (by omega) u (r1.imp id fun r => by omega),
        ih _ hhi (by omega) u (r2.imp id fun r => by omega)]
      simp [upd, ne]
    · have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · rw [ev_zero hs, ev_zero hs]
      · rw [ev_one hs, ev_one hs]

/-- The numbers that `ddCount` checks are the numbers of ways for which each node is true. -/
theorem counts_eq {ns : List Nd} (hs : Shaped ns) {xs : List Nat} (hd : xs.Nodup) {rank : Nat → Int} {cnt : Nat → Int} (σ : Assignment)
    (hv : ∀ i (h : i < ns.length), 2 ≤ i → ns[i].1 ∈ xs)
    (hr : ∀ i (h : i < ns.length), 2 ≤ i → (ns[i].2.1 < 2 ∨ rank ns[i].1 < rank (ns.getD ns[i].2.1 (0, 0, 0)).1) ∧
      (ns[i].2.2 < 2 ∨ rank ns[i].1 < rank (ns.getD ns[i].2.2 (0, 0, 0)).1))
    (h0 : cnt 0 = 0) (h1 : cnt 1 = (2 ^ xs.length : Nat))
    (hc : ∀ i (h : i < ns.length), 2 ≤ i → 2 * cnt i = cnt ns[i].2.1 + cnt ns[i].2.2) :
    ∀ i, i < ns.length → cnt i = ((ways xs σ).countP (fun τ => ev ns τ i) : Nat) := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    by_cases h2 : 2 ≤ i
    · obtain ⟨-, hlo, hhi⟩ := (hs.2 i hi).2 h2
      obtain ⟨r1, r2⟩ := hr i hi h2
      have get (j) (hj : j < ns.length) : ns.getD j (0, 0, 0) = ns[j] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      rw [get _ (by omega)] at r1 r2
      have := count_node (f := fun τ => ev ns τ i) (g := fun τ => ev ns τ ns[i].2.2) (h := fun τ => ev ns τ ns[i].2.1) (v := ns[i].1)
        (fun τ => ev_node hs τ hi h2) (fun τ b => ev_rank hs hr _ (by omega) _ r2 τ b) (fun τ b => ev_rank hs hr _ (by omega) _ r1 τ b)
        σ hd (hv i hi h2)
      have e1 := ih _ hlo (by omega)
      have e2 := ih _ hhi (by omega)
      have e3 := hc i hi h2
      omega
    · have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · rw [h0]
        have : (ways xs σ).countP (fun τ => ev ns τ 0) = 0 := by
          rw [List.countP_eq_zero]; intro τ _; simp [ev_zero hs]
        rw [this]; rfl
      · rw [h1]
        have : (ways xs σ).countP (fun τ => ev ns τ 1) = (ways xs σ).length := by
          rw [List.countP_eq_length]; intro τ _; exact ev_one hs τ
        rw [this, ways_length]

/-- The count of a relation whose hidden variables are not shown, and whose nodes test only shown variables of `V`. -/
theorem count_ok {cs : List (List Int)} {n S O V K H : Nat} {ns : List Nd} {root : Nat} (hx : RelOk cs n V K H ns root) (hs : Shaped ns)
    (hroot : root < ns.length) (hSO : S &&& O = S) (hH : H &&& (V &&& S) = 0) {xs : List Nat} (hxs : ∀ v, v ∈ xs ↔ In n (V &&& S) v)
    (hd : xs.Nodup) (hv : ∀ i (h : i < ns.length), 2 ≤ i → ns[i].1 ∈ xs) :
    ComponentOk cs n S O V [] K ((ways xs (fun _ => false)).countP (fun τ => ev ns τ root)) := by
  classical
  rw [List.countP_eq_length_filter]
  refine ⟨⟨_, rfl, fun σ hσ => ?_⟩, ?_⟩
  · refine ⟨fun v => if v ∈ xs then σ v else false, List.mem_filter.mpr ⟨ways_all fun v hv => by simp [hv], ?_⟩, fun v hv => ?_⟩
    · rw [← hx.models σ hσ.1]
      exact ev_on hs (fun i hi h2 => by simp [hv i hi h2]) root hroot
    · simp [(hxs v).mpr hv]
  · let g (a : Assignment) : Assignment :=
      if h : ev ns a root = true then (hx.ways a h).choose else a
    have hg {a} (h : a ∈ (ways xs (fun _ => false)).filter (fun τ => ev ns τ root)) :
        Settled cs n V K (g a) ∧ ∀ v, 1 ≤ v → v ≤ n → H.testBit v = false → g a v = a v := by
      have h := (List.mem_filter.mp h).2
      simp only [g, dite_eq_left h]
      exact (hx.ways a h).choose_spec
    refine ⟨((ways xs (fun _ => false)).filter (fun τ => ev ns τ root)).map g, by simp, ?_, fun τ hτ => ?_⟩
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ ((ways_distinct _ hd).sublist List.filter_sublist)
      rintro a b ha hb ⟨x, hx', ne⟩ agree
      have hin := (hxs x).mp hx'
      have hH' : H.testBit x = false := by
        cases e : H.testBit x
        · rfl
        · exact (apart_bit hH e hin.2.2).elim
      have hO : In n (V &&& O) x := by
        obtain ⟨h1, h2⟩ := in_and.mp hin
        refine in_and.mpr ⟨h1, ?_⟩
        have := congrArg (·.testBit x) hSO
        simp only [Nat.testBit_and, h2, Bool.true_and] at this
        exact this
      have := agree x hO
      rw [(hg ha).2 x hin.1 hin.2.1 hH', (hg hb).2 x hin.1 hin.2.1 hH'] at this
      exact ne this
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hτ
      exact ⟨(hg ha).1, by simp⟩

end Cert.Diagrams
