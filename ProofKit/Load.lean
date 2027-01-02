import Lean
import Checker.Parse
/-
`load_library count` reads `theories/Count/count.lib` and defines `count.lib`, the library, and constants for its parts,
which the proofs are about: `count.Counted` is a record, `count.free` a function, `count.free.call` what it does, and
`count.free.calls` what those before it do. `count.Counted.invariant` is the function that is the invariant.
`count.free.pos` is the number of `count.free`. The functions are written with these names in place of their numbers, so proofs
refer to them by name and stay the same when functions are added before them.
-/
namespace Cert
open Lean

partial def Value.quote : Value → Lean.Expr
  | .int i => mkApp (mkConst ``Value.int) (toExpr i)
  | .bool b => mkApp (mkConst ``Value.bool) (toExpr b)
  | .list a => mkApp (mkConst ``Value.list) <|
    mkApp2 (mkConst ``List.toArray [0]) (mkConst ``Value) (listExpr (mkConst ``Value) (a.toList.map quote))
where
  listExpr (t : Lean.Expr) (es : List Lean.Expr) : Lean.Expr :=
    es.foldr (mkApp3 (mkConst ``List.cons [0]) t) (mkApp (mkConst ``List.nil [0]) t)

def quoteList (t : Name) (es : List Lean.Expr) : Lean.Expr := Value.quote.listExpr (mkConst t) es

def Op1.quote : Op1 → Lean.Expr
  | .not => mkConst ``Op1.not | .len => mkConst ``Op1.len | .bit => mkConst ``Op1.bit

def Op2.quote : Op2 → Lean.Expr
  | .add => mkConst ``Op2.add | .mul => mkConst ``Op2.mul
  | .eq => mkConst ``Op2.eq | .lt => mkConst ``Op2.lt
  | .and => mkConst ``Op2.and | .or => mkConst ``Op2.or | .get => mkConst ``Op2.get
  | .push => mkConst ``Op2.push | .cat => mkConst ``Op2.cat | .fill => mkConst ``Op2.fill

/-- The number of a function: `f.pos` of its constant, if `pos` has one, so that proofs name it and not its number. -/
def posOf (pos : Array Name) (f : Nat) : Lean.Expr := match pos[f]? with
  | some c => mkConst (c ++ `pos)
  | none => toExpr f

def Expr.quote (pos : Array Name := #[]) : Cert.Expr → Lean.Expr
  | .const v => mkApp (mkConst ``Expr.const) v.quote
  | .var s => mkApp (mkConst ``Expr.var) (toExpr s)
  | .op1 o a => mkApp2 (mkConst ``Expr.op1) o.quote (a.quote pos)
  | .op2 o a b => mkApp3 (mkConst ``Expr.op2) o.quote (a.quote pos) (b.quote pos)
  | .call f args => mkApp2 (mkConst ``Expr.call) (posOf pos f) (args.quote pos)

def Stmt.quote (pos : Array Name := #[]) : Stmt → Lean.Expr
  | .skip => mkConst ``Stmt.skip
  | .seq a b => mkApp2 (mkConst ``Stmt.seq) (a.quote pos) (b.quote pos)
  | .set s p e => mkApp3 (mkConst ``Stmt.set) (toExpr s) (p.quote pos) (e.quote pos)
  | .require e => mkApp (mkConst ``Stmt.require) (e.quote pos)
  | .ite c a b => mkApp3 (mkConst ``Stmt.ite) (c.quote pos) (a.quote pos) (b.quote pos)
  | .loop s b t => mkApp3 (mkConst ``Stmt.loop) (toExpr s) (b.quote pos) (t.quote pos)

/-- `k`: the constants for records. -/
def Ty.quote (k : List (Ty × Name)) (t : Ty) (pos : Array Name := #[]) : Lean.Expr :=
  match k.lookup t with
  | some c => mkConst c
  | none => match t with
    | .int => mkConst ``Ty.int
    | .bool => mkConst ``Ty.bool
    | .list t => mkApp (mkConst ``Ty.list) (Ty.quote k t pos)
    | .record n fs inv =>
      let i := match inv with
        | some i => mkApp2 (mkConst ``Option.some [0]) (mkConst ``Nat) (posOf pos i)
        | none => mkApp (mkConst ``Option.none [0]) (mkConst ``Nat)
      mkApp3 (mkConst ``Ty.record) (toExpr n) (Ty.quote k fs pos) i
    | .nil => mkConst ``Ty.nil
    | .cons t ts => mkApp2 (mkConst ``Ty.cons) (Ty.quote k t pos) (Ty.quote k ts pos)

def Fn.quote (k : List (Ty × Name)) (f : Fn) (pos : Array Name := #[]) : Lean.Expr :=
  mkAppN (mkConst ``Fn.mk)
    #[toExpr f.name, quoteList ``Ty (f.params.map (Ty.quote k · pos)), f.result.quote k pos, toExpr f.locals,
      f.body.quote pos, f.ret.quote pos]

open Elab Command in
elab "load_library " n:ident : command => do
  let name := n.getId
  let d ← match ← (Parse.libraryFile ["theories"] name.toString).run with
    | .ok d => pure d
    | .error e => throwError e
  let define (x : Name) (t e : Lean.Expr) : CommandElabM Unit := liftCoreM do
    addAndCompile <| .defnDecl {
      name := x, levelParams := [], type := t, value := e
      hints := .abbrev, safety := .safe }
    enableRealizationsForConst x
  -- `f.pos`: the number of each function. Proofs use these names, so they do not change when functions are added before.
  let pos : Array Name := (d.names.fns.map fun f => name ++ f.name.toName).toArray
  for h : i in [0:pos.size] do
    define (pos[i] ++ `pos) (mkConst ``Nat) (toExpr i)
    liftCoreM <| setReducibleAttribute (pos[i] ++ `pos)
  let mut k : List (Ty × Name) := []
  for (r, _, t) in d.names.records.reverse do
    let c := name ++ .mkSimple r
    define c (mkConst ``Ty) (t.quote k pos)
    k := (t, c) :: k
  let run := mkForall `args .default (mkApp (mkConst ``List [0]) (mkConst ``Value)) (mkApp (mkConst ``Option [0]) (mkConst ``Value))
  let mut fns : List Name := []
  for f in d.names.fns do
    let c := name ++ f.name.toName
    define c (mkConst ``Fn) (f.quote k pos)
    define (c ++ `calls) (mkConst ``Calls) <| mkApp2 (mkConst ``List.toArray [0]) run
      (Value.quote.listExpr run (fns.map fun g => mkConst (g ++ `call)))
    define (c ++ `call) run (mkApp2 (mkConst ``Fn.run) (mkConst c) (mkConst (c ++ `calls)))
    fns := fns ++ [c]
  define (name ++ `lib) (mkConst ``Library) <|
    mkApp2 (mkConst ``Library.mk) (quoteList ``Fn (fns.map (mkConst ·))) (d.lib.answer.quote k pos)

end Cert
