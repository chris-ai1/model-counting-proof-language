import Diagrams.Proof.Rel
import Components.Proof.Admitted
import ProofKit.Frame
/-
What the definitions in `diagrams.lib` compute.
-/
namespace Cert.Diagrams
open Cert Cert.Count Cert.Cnf Cert.Components

set_option linter.unusedSimpArgs false

load_library diagrams

/-! Data -/

/-- A node as it is written: three numbers. -/
abbrev Raw := Int × Int × Int

def nodeV (d : Raw) : Value := .list #[.int d.1, .int d.2.1, .int d.2.2]
def nodesV (ds : List Raw) : Value := .list (ds.map nodeV).toArray
def raw (d : Nd) : Raw := (d.1, d.2.1, d.2.2)
/-- A diagram as data -/
def ndsV (ns : List Nd) : Value := nodesV (ns.map raw)

theorem nodeV_inj {a b : Raw} (h : nodeV a = nodeV b) : a = b := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only [nodeV, Value.list.injEq, Array.mk.injEq, List.cons.injEq, Value.int.injEq, and_true] at h
  simp [h.1, h.2.1, h.2.2]

theorem raw_inj {a b : Nd} (h : raw a = raw b) : a = b := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only [raw, Prod.mk.injEq, Int.natCast_inj] at h
  simp [h.1, h.2.1, h.2.2]

theorem nodesV_inj {a b : List Raw} (h : nodesV a = nodesV b) : a = b := map_inj nodeV_inj (by simpa [nodesV] using h)
theorem raws_inj : ∀ {a b : List Nd}, a.map raw = b.map raw → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: _, _ :: _, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [raw_inj h.1, raws_inj h.2]

theorem ndsV_inj {a b : List Nd} (h : ndsV a = ndsV b) : a = b := raws_inj (nodesV_inj h)

theorem len_nodes (ds : List Raw) : Op1.eval .len (nodesV ds) = some (.int ds.length) := by simp [Op1.eval, nodesV]
theorem get_nodes {ds : List Raw} {k : Nat} (h : k < ds.length) : Op2.eval .get (nodesV ds) (.int k) = some (nodeV ds[k]) := get_map _ _ h
theorem len_nds (ns : List Nd) : Op1.eval .len (ndsV ns) = some (.int ns.length) := by simp [ndsV, len_nodes]
theorem get_nds {ns : List Nd} {k : Nat} (h : k < ns.length) : Op2.eval .get (ndsV ns) (.int k) = some (nodeV (raw ns[k])) := by
  rw [ndsV, get_nodes (by simpa using h)]; simp
theorem node0 (d : Raw) : Op2.eval .get (nodeV d) (.int 0) = some (.int d.1) := rfl
theorem node1 (d : Raw) : Op2.eval .get (nodeV d) (.int 1) = some (.int d.2.1) := rfl
theorem node2 (d : Raw) : Op2.eval .get (nodeV d) (.int 2) = some (.int d.2.2) := rfl

variable {C : Calls}

theorem node_ok (v : Value) : diagrams.Node.Ok C v ↔ ∃ d, v = nodeV d := by
  constructor
  · rintro ⟨x, _, rfl, ⟨a, rfl⟩, y, _, e, ⟨b, rfl⟩, z, _, e', ⟨c, rfl⟩, e''⟩
    cases e; cases e'; cases e''
    exact ⟨(a, b, c), rfl⟩
  · rintro ⟨⟨a, b, c⟩, rfl⟩
    exact ⟨_, _, rfl, ⟨a, rfl⟩, _, _, rfl, ⟨b, rfl⟩, _, _, rfl, ⟨c, rfl⟩, rfl⟩

theorem nodes_ok (v : Value) : (Ty.list diagrams.Node).Ok C v ↔ ∃ ds, v = nodesV ds := list_ok node_ok v

/-! `shaped` -/

def nodeB (n : Int) (i : Nat) (d : Raw) : Bool :=
  if i < 2 then decide (d.1 = 0)
  else decide (0 < d.1) && decide (d.1 ≤ n) && decide (0 ≤ d.2.1) && decide (d.2.1 < i) && decide (0 ≤ d.2.2) && decide (d.2.2 < i)

def shapedB (n : Int) (ds : List Raw) : Bool :=
  decide (2 ≤ ds.length) && (List.range ds.length).all fun i => nodeB n i (ds.getD i (0, 0, 0))

theorem all_take_succ (p : Nat → Bool) (k : Nat) : (List.range (k + 1)).all p = ((List.range k).all p && p k) := by
  simp [List.range_succ]

theorem shaped_run (n : Int) (ds : List Raw) : diagrams.shaped.call [.int n, nodesV ds] = some (.bool (shapedB n ds)) := by
  obtain ⟨env, h1, w1, w2, rfl⟩ := loop_total (C := diagrams.shaped.calls) (n := ds.length) (s := 3) (bound := .op1 .len (.var 1))
    (body := (diagrams.shaped.body.nth 1).round)
    (env := [.int n, nodesV ds, .bool (decide (2 ≤ ds.length)), .int 0, .int 0])
    (fun k e => ∃ w1 w2, e = [.int n, nodesV ds, .bool (decide (2 ≤ ds.length) && (List.range k).all fun i => nodeB n i (ds.getD i (0, 0, 0))), w1, w2])
    (by ev [len_nodes]) ⟨.int 0, .int 0, by simp⟩ (by
      rintro k e hk ⟨w1, w2, rfl⟩
      refine ⟨_, ?_, .int k, nodeV ds[k], rfl⟩
      have hg : ds.getD k (0, 0, 0) = ds[k] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      rw [all_take_succ, hg, ← Bool.and_assoc]
      generalize (decide (2 ≤ ds.length) && (List.range k).all fun i => nodeB n i (ds.getD i (0, 0, 0))) = acc
      by_cases h2 : k < 2
      · have h2' : (k : Int) < 2 := by omega
        ev [diagrams.shaped, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, update, Value.put, get_nodes hk, node0, node1, node2, h2, h2', nodeB]
      · have h2' : ¬ (k : Int) < 2 := by omega
        ev [diagrams.shaped, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, update, Value.put, get_nodes hk, node0, node1, node2, h2, h2', nodeB,
          Bool.and_assoc, ← decide_not, Int.not_lt])
  refine call_run (seq_run (e := [.int n, nodesV ds, .bool (decide (2 ≤ ds.length)), .int 0, .int 0]) ?_ h1) rfl
  rw [exec_put]
  ev [diagrams.shaped, List.replicate, len_nodes]
  rw [← decide_not]; congr 1; simp; omega

/-- The nodes as the proofs see them. Numbers below 0 become 0; a diagram that is shaped has none where it matters. -/
def nds (ds : List Raw) : List Nd := ds.map fun d => (d.1.toNat, d.2.1.toNat, d.2.2.toNat)

@[simp] theorem nds_length (ds : List Raw) : (nds ds).length = ds.length := by simp [nds]

theorem nds_get {ds : List Raw} {i : Nat} (h : i < ds.length) : (nds ds)[i]'(by simpa using h) = (ds[i].1.toNat, ds[i].2.1.toNat, ds[i].2.2.toNat) := by
  simp [nds]

theorem shapedB_node {n : Int} {ds : List Raw} (h : shapedB n ds = true) {i : Nat} (hi : i < ds.length) : nodeB n i ds[i] = true := by
  have := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp h).2 i (List.mem_range.mpr hi)
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using this

/-- What a node of a shaped diagram is, from node 2 on. -/
theorem shapedB_inner {n : Int} {ds : List Raw} (h : shapedB n ds = true) {i : Nat} (hi : i < ds.length) (h2 : 2 ≤ i) :
    ∃ v lo hi' : Nat, ds[i] = ((v : Int), (lo : Int), (hi' : Int)) ∧ 0 < v ∧ (v : Int) ≤ n ∧ lo < i ∧ hi' < i := by
  have := shapedB_node h hi
  simp only [nodeB, show ¬ i < 2 by omega, ite_false, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := this
  refine ⟨ds[i].1.toNat, ds[i].2.1.toNat, ds[i].2.2.toNat, ?_, by omega, by omega, by omega, by omega⟩
  rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg a3, Int.toNat_of_nonneg a5]

theorem shapedB_in {n : Nat} {ds : List Raw} (h : shapedB n ds = true) : ShapedIn n (nds ds) := by
  have hl : 2 ≤ ds.length := by simpa using ((Bool.and_eq_true _ _).mp h).1
  refine ⟨⟨by simpa using hl, fun i hi => ?_⟩, fun i hi => ?_⟩
  · have hi' : i < ds.length := by simpa using hi
    rw [nds_get hi']
    refine ⟨fun h2 => ?_, fun h2 => ?_⟩
    · have := shapedB_node h hi'
      simp only [nodeB, h2, ite_true, decide_eq_true_eq] at this
      simp [this]
    · obtain ⟨v, lo, hi'', e, h1, -, h3, h4⟩ := shapedB_inner h hi' h2
      simp [e, h1, h3, h4]
  · have hi' : i < ds.length := by simpa using hi
    rw [nds_get hi']
    by_cases h2 : 2 ≤ i
    · obtain ⟨v, lo, hi'', e, -, h2, -, -⟩ := shapedB_inner h hi' h2
      simp only [e, Int.toNat_natCast]
      omega
    · have := shapedB_node h hi'
      simp only [nodeB, show i < 2 by omega, ite_true, decide_eq_true_eq] at this
      simp [this]

theorem nds_raw (ns : List Nd) : nds (ns.map raw) = ns := by
  simp [nds, raw, List.map_map, Function.comp_def]

theorem shapedB_of {n : Nat} {ns : List Nd} (h : ShapedIn n ns) : shapedB n (ns.map raw) = true := by
  refine (Bool.and_eq_true _ _).mpr ⟨by simpa using h.1.1, List.all_eq_true.mpr fun i hi => ?_⟩
  have hi : i < ns.length := by simpa using hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, nodeB, raw]
  by_cases h2 : i < 2
  · simp [h2, (h.1.2 i hi).1 h2]
  · obtain ⟨a, b, c⟩ := (h.1.2 i hi).2 (by omega)
    have := h.2 i hi
    simp only [h2, ite_false, Bool.and_eq_true, decide_eq_true_eq]
    omega

/-! `values` -/

theorem row_snoc (acc : List Bool) (b : Bool) : rowValue (acc ++ [b]) = .list ((acc.map Value.bool).toArray.push (.bool b)) := by
  simp [rowValue]

theorem values_run {n : Nat} {ds : List Raw} {r : List Bool} (hs : shapedB n ds = true) (hr : r.length = n + 1) :
    diagrams.values.call [nodesV ds, rowValue r] = some (rowValue (vals (nds ds) (ofRow r))) := by
  obtain ⟨env, h1, w1, w2, rfl⟩ := loop_total (C := diagrams.values.calls) (n := ds.length) (s := 3) (bound := .op1 .len (.var 0))
    (body := (diagrams.values.body.nth 1).round)
    (env := [nodesV ds, rowValue r, rowValue [], .int 0, .int 0])
    (fun k e => ∃ w1 w2, e = [nodesV ds, rowValue r, rowValue (vals ((nds ds).take k) (ofRow r)), w1, w2])
    (by ev [len_nodes]) ⟨.int 0, .int 0, by simp [vals]⟩ (by
      rintro k e hk ⟨w1, w2, rfl⟩
      refine ⟨_, ?_, .int k, nodeV ds[k], rfl⟩
      have hk' : k < (nds ds).length := by simpa using hk
      have hlen : (vals ((nds ds).take k) (ofRow r)).length = k := by rw [vals_length, List.length_take]; omega
      rw [List.take_succ_eq_append_getElem hk', vals_push, next, hlen, row_snoc]
      generalize vals ((nds ds).take k) (ofRow r) = acc at hlen ⊢
      by_cases h2 : k < 2
      · have h2' : (k : Int) < 2 := by omega
        ev [diagrams.values, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, update, Value.put, get_nodes hk, node0, node1, node2, h2, h2', rowValue]
        omega
      · have h2' : ¬ (k : Int) < 2 := by omega
        obtain ⟨v, lo, hi, e, hv, hvn, hlo, hhi⟩ := shapedB_inner hs hk (by omega)
        have gv := row_get (r := r) (i := v) (by omega)
        have glo := row_get (r := acc) (i := lo) (by omega)
        have ghi := row_get (r := acc) (i := hi) (by omega)
        have elo : ofRow acc lo = acc.getD lo false := rfl
        have ehi : ofRow acc hi = acc.getD hi false := rfl
        rw [nds_get hk, e]
        cases hb : ofRow r v
        · rw [hb] at gv
          ev [diagrams.values, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, update, Value.put, get_nodes hk, node0, node1, node2, h2, h2', e, gv, glo,
            ghi, hb, elo, ehi, rowValue, List.getD_eq_getElem?_getD]
        · rw [hb] at gv
          ev [diagrams.values, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, update, Value.put, get_nodes hk, node0, node1, node2, h2, h2', e, gv, glo,
            ghi, hb, elo, ehi, rowValue, List.getD_eq_getElem?_getD])
  refine call_run (seq_run (e := [nodesV ds, rowValue r, rowValue [], .int 0, .int 0]) rfl h1) ?_
  have : (nds ds).take ds.length = nds ds := List.take_of_length_le (by simp)
  rw [this]
  rfl

theorem value_get {ns : List Nd} (σ : Assignment) {i : Nat} (h : i < ns.length) :
    Op2.eval .get (rowValue (vals ns σ)) (.int i) = some (.bool (ev ns σ i)) :=
  get_row (by rw [vals_length]; exact h)

/-! `completes` and `relates` -/

def completesB (cs : List (List Int)) (n V K W : Nat) (a : List Bool) : Bool :=
  (table n).any fun r => settledB cs V K (ofRow r) && decide (cut n W (ofRow r) = cut n W (ofRow a))

theorem completes_run {n : Nat} {cs : List (List Int)} {V K W : Nat} {a : List Bool} (hc : InScope n cs) (ha : a ∈ table n) :
    diagrams.completes.call [cnfValue n cs, .int V, .int K, .int W, rowsValue (table n), rowValue a] =
      some (.bool (completesB cs n V K W a)) := by
  refine (any_loop (table n) (fun r => settledB cs V K (ofRow r) && decide (cut n W (ofRow r) = cut n W (ofRow a)))
    (E := fun x w => [cnfValue n cs, .int V, .int K, .int W, rowsValue (table n), rowValue a, x, w])
    (w := .int 0) ?_ ?_ ?_).elim fun w h => call_run (seq_run rfl h) rfl
  · exact places
  · ev []
  · intro k h b
    have hm := List.getElem_mem h
    ev [get_rows h, show diagrams.completes.calls[components.settled.pos]? = some components.settled.call from rfl, settled_run (table_length hm) hc,
      show diagrams.completes.calls[components.restrict.pos]? = some components.restrict.call from rfl, restrict_run hm, restrict_run ha, row_inj]

/-- The variables 0 .. n that are not in `H`. -/
def others (n H : Nat) : Nat := 2 ^ (n + 1) - 1 - H

theorem others_bit {n H v : Nat} (hH : H < 2 ^ (n + 1)) (hv : v ≤ n) : (others n H).testBit v = !H.testBit v := by
  have : others n H = 2 ^ (n + 1) - (H + 1) := by unfold others; omega
  rw [this, Nat.testBit_two_pow_sub_succ hH]
  simp [show v < n + 1 by omega]

def relatesB (cs : List (List Int)) (n V K H : Nat) (ns : List Nd) (root : Nat) : Bool :=
  (table n).all fun r => (!cnf (ofRow r) cs || ev ns (ofRow r) root) && (!ev ns (ofRow r) root || completesB cs n V K (others n H) r)

theorem all_snoc {α} (p : α → Bool) {xs : List α} {k : Nat} (h : k < xs.length) : (xs.take (k + 1)).all p = ((xs.take k).all p && p xs[k]) := by
  rw [List.take_succ_eq_append_getElem h, List.all_append]; simp

theorem relates_run {n : Nat} {cs : List (List Int)} {V K H : Nat} {ds : List Raw} {root : Nat} (hc : InScope n cs) (hs : shapedB n ds = true)
    (hroot : root < ds.length) (hH : H < 2 ^ (n + 1)) :
    diagrams.relates.call [cnfValue n cs, .int V, .int K, .int H, nodesV ds, .int root] =
      some (.bool (relatesB cs n V K H (nds ds) root)) := by
  let g (r : List Bool) : Bool :=
    (!cnf (ofRow r) cs || ev (nds ds) (ofRow r) root) && (!ev (nds ds) (ofRow r) root || completesB cs n V K (others n H) r)
  obtain ⟨env, h1, w1, w2, rfl⟩ := loop_total (C := diagrams.relates.calls) (n := (table n).length) (s := 9) (bound := .op1 .len (.var 6))
    (body := (diagrams.relates.body.nth 3).round)
    (env := [cnfValue n cs, .int V, .int K, .int H, nodesV ds, .int root, rowsValue (table n), .int (others n H), .bool true, .int 0, .int 0])
    (fun k e => ∃ w1 w2, e = [cnfValue n cs, .int V, .int K, .int H, nodesV ds, .int root, rowsValue (table n), .int (others n H),
      .bool (((table n).take k).all g), w1, w2])
    (by ev []) ⟨.int 0, .int 0, by simp⟩ (by
      rintro k e hk ⟨w1, w2, rfl⟩
      have hm := List.getElem_mem hk
      refine ⟨_, ?_, .int k, .bool (ev (nds ds) (ofRow (table n)[k]) root), rfl⟩
      rw [all_snoc g hk]
      generalize ((table n).take k).all g = acc
      have hv := value_get (ns := nds ds) (ofRow (table n)[k]) (i := root) (by simpa using hroot)
      ev [diagrams.relates, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, update, Value.put, get_rows hk,
        show diagrams.relates.calls[diagrams.values.pos]? = some diagrams.values.call from rfl, values_run hs (table_length hm), hv,
        show diagrams.relates.calls[cnf.holds.pos]? = some cnf.holds.call from rfl, holds_run (table_length hm) hc,
        show diagrams.relates.calls[diagrams.completes.pos]? = some diagrams.completes.call from rfl, completes_run hc hm, g, Bool.and_assoc])
  have e : (table n).take (table n).length = table n := List.take_length
  rw [e] at h1
  have eW : (2 : Int) ^ (n + 1) + -1 + -(H : Int) = ((others n H : Nat) : Int) := by
    have : ((2 ^ (n + 1) : Nat) : Int) = (2 : Int) ^ (n + 1) := by simp
    unfold others; omega
  refine call_run (seq_run (e := [cnfValue n cs, .int V, .int K, .int H, nodesV ds, .int root, rowsValue (table n), .int 0, .int 0, .int 0, .int 0]) ?_
    (seq_run (e := [cnfValue n cs, .int V, .int K, .int H, nodesV ds, .int root, rowsValue (table n), .int (others n H), .int 0, .int 0, .int 0]) ?_
      (seq_run (e := [cnfValue n cs, .int V, .int K, .int H, nodesV ds, .int root, rowsValue (table n), .int (others n H), .bool true, .int 0, .int 0])
        rfl h1))) rfl
  · rw [exec_put]; ev [diagrams.relates, List.replicate, show diagrams.relates.calls[cnf.assignments.pos]? = some cnf.assignments.call from rfl, assignments_run]
  · have eb : Op1.eval .bit (.int ((n : Int) + 1)) = some (.int ((2 : Int) ^ (n + 1))) := by
      have := op_bit (n + 1)
      simpa using this
    rw [exec_put]; ev [eb, eW]

theorem relates_iff {n : Nat} {cs : List (List Int)} {V K H : Nat} {ns : List Nd} {root : Nat} (hc : InScope n cs) (hs : ShapedIn n ns)
    (hroot : root < ns.length) (hH : H < 2 ^ (n + 1)) : relatesB cs n V K H ns root = true ↔ RelOk cs n V K H ns root := by
  have free {v : Nat} (h1 : 1 ≤ v) (hv : v ≤ n) : In n (others n H) v ↔ H.testBit v = false := by
    simp [In, h1, hv, others_bit hH hv]
  simp only [relatesB, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', completesB, List.any_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨fun σ hσ => ?_, fun σ hσ => ?_⟩
    · obtain ⟨r, hr, e⟩ := table_all n σ
      rw [← ev_agree hs e hroot]
      exact ((h r hr).1).resolve_left (by rw [cnf_agree hc e, hσ]; simp)
    · obtain ⟨r, hr, e⟩ := table_all n σ
      obtain ⟨s, -, h1, h2⟩ := ((h r hr).2).resolve_left (by rw [ev_agree hs e hroot, hσ]; simp)
      refine ⟨ofRow s, (settledB_iff hc).mp h1, fun v hv1 hvn hv => ?_⟩
      rw [agree_of_cut h2 v ((free hv1 hvn).mpr hv), e v hv1 hvn]
  · intro h r hr
    refine ⟨?_, ?_⟩
    · cases e : cnf (ofRow r) cs
      · exact .inl rfl
      · exact .inr (h.models _ e)
    · cases e : ev ns (ofRow r) root
      · exact .inl rfl
      · obtain ⟨τ, hτ, a⟩ := h.ways _ e
        obtain ⟨s, hs', es⟩ := table_all n τ
        refine .inr ⟨s, hs', (settledB_iff hc).mpr (hτ.keep fun v hv => ⟨hv, es v hv.1 hv.2.1⟩), cut_agree fun v hv => ?_⟩
        rw [es v hv.1 hv.2.1, a v hv.1 hv.2.1 ((free hv.1 hv.2.1).mp hv)]

/-! `cofactors` -/

def cofactorsB (n : Nat) (xs : List Nd) (at_ v : Nat) (b : Bool) (ns : List Nd) (root : Nat) : Bool :=
  (table n).all fun r => decide (ev ns (ofRow r) root = ev xs (upd (ofRow r) v b) at_)

theorem row_put {r : List Bool} {v : Nat} (b : Bool) (h : v < r.length) :
    Value.put (.bool b) [.int v] (rowValue r) = some (rowValue (r.set v b)) := put_map Value.bool r h rfl

theorem ofRow_set (r : List Bool) (v : Nat) (b : Bool) (h : v < r.length) : ofRow (r.set v b) = upd (ofRow r) v b := by
  funext i
  simp only [ofRow, upd, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases e : v = i
  · subst e; simp [h]
  · have e' : ¬ i = v := fun h => e h.symm
    simp [e, e']

theorem cofactors_run {n : Nat} {xs ds : List Raw} {at_ v root : Nat} {b : Bool} (hx : shapedB n xs = true) (hs : shapedB n ds = true)
    (hat : at_ < xs.length) (hroot : root < ds.length) (hvn : v ≤ n) :
    diagrams.cofactors.call [.int n, nodesV xs, .int at_, .int v, .bool b, nodesV ds, .int root] =
      some (.bool (cofactorsB n (nds xs) at_ v b (nds ds) root)) := by
  let g (r : List Bool) : Bool := decide (ev (nds ds) (ofRow r) root = ev (nds xs) (upd (ofRow r) v b) at_)
  obtain ⟨env, h1, w1, w2, rfl⟩ := loop_total (C := diagrams.cofactors.calls) (n := (table n).length) (s := 9) (bound := .op1 .len (.var 7))
    (body := (diagrams.cofactors.body.nth 2).round)
    (env := [.int n, nodesV xs, .int at_, .int v, .bool b, nodesV ds, .int root, rowsValue (table n), .bool true, .int 0, .int 0])
    (fun k e => ∃ w1 w2, e = [.int n, nodesV xs, .int at_, .int v, .bool b, nodesV ds, .int root, rowsValue (table n),
      .bool (((table n).take k).all g), w1, w2])
    (by ev []) ⟨.int 0, .int 0, by simp⟩ (by
      rintro k e hk ⟨w1, w2, rfl⟩
      have hm := List.getElem_mem hk
      have hl := table_length hm
      refine ⟨_, ?_, .int k, rowValue ((table n)[k].set v b), rfl⟩
      rw [all_snoc g hk]
      generalize ((table n).take k).all g = acc
      have hv := value_get (ns := nds ds) (ofRow (table n)[k]) (i := root) (by simpa using hroot)
      have hv' := value_get (ns := nds xs) (upd (ofRow (table n)[k]) v b) (i := at_) (by simpa using hat)
      have hp := row_put (r := (table n)[k]) b (show v < (table n)[k].length by omega)
      have hl' : ((table n)[k].set v b).length = n + 1 := by simpa using hl
      have hval := values_run (r := (table n)[k].set v b) hx hl'
      rw [ofRow_set _ _ _ (by omega)] at hval
      ev [diagrams.cofactors, Stmt.nth, Stmt.drop, Stmt.round, Stmt.exec, update, Value.put, get_rows hk, hp,
        show diagrams.cofactors.calls[diagrams.values.pos]? = some diagrams.values.call from rfl, values_run hs hl, hval, hv, hv', g])
  have e : (table n).take (table n).length = table n := List.take_length
  rw [e] at h1
  refine call_run (seq_run (e := [.int n, nodesV xs, .int at_, .int v, .bool b, nodesV ds, .int root, rowsValue (table n), .int 0, .int 0, .int 0]) ?_
    (seq_run (e := [.int n, nodesV xs, .int at_, .int v, .bool b, nodesV ds, .int root, rowsValue (table n), .bool true, .int 0, .int 0]) rfl h1)) rfl
  rw [exec_put]; ev [diagrams.cofactors, List.replicate, show diagrams.cofactors.calls[cnf.assignments.pos]? = some cnf.assignments.call from rfl, assignments_run]

theorem cofactors_iff {n : Nat} {xs ns : List Nd} {at_ v root : Nat} {b : Bool} (hx : ShapedIn n xs) (hs : ShapedIn n ns) (hat : at_ < xs.length)
    (hroot : root < ns.length) : cofactorsB n xs at_ v b ns root = true ↔ ∀ σ, ev ns σ root = ev xs (upd σ v b) at_ := by
  simp only [cofactorsB, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h σ
    obtain ⟨r, hr, e⟩ := table_all n σ
    rw [← ev_agree hs e hroot, h r hr]
    exact ev_agree hx (fun w h1 h2 => by unfold upd; split <;> simp [e w h1 h2]) hat
  · intro h r _
    exact h _

end Cert.Diagrams
