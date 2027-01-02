import ProofKit.Load
import ProofKit.Compiled
/-
`compile_library arjun` turns each function of a library that `load_library` has read into Lean code, which Lean compiles, together with
a proof that it gives the same: `arjun.f.code` is the code for typed arguments, and `arjun.compiled` is `arjun.lib.calls`, by
`arjun.compiled_eq`. Nothing here is trusted: Lean checks the proofs. Unsupported functions stay interpreted unless the command specifies `strict`, which makes them build errors.
-/
namespace Cert.Compile
open Lean Meta Elab Command Cert.Compiled

/-- What a Lean variable for some data is. `int` and `nat` are both for whole numbers; the choice is only about speed. -/
inductive Kind where | int | nat | bool | list | val
deriving BEq, Inhabited, Repr

def Kind.type : Kind → Lean.Expr
  | .int => mkConst ``Int | .nat => mkConst ``Nat | .bool => mkConst ``Bool
  | .list => mkApp (mkConst ``Array [0]) (mkConst ``Value) | .val => mkConst ``Value
/-- From such a variable to data -/
def Kind.toValue : Kind → Lean.Expr
  | .int => mkConst ``Value.int | .nat => mkConst ``natV | .bool => mkConst ``Value.bool
  | .list => mkConst ``Value.list | .val => mkConst ``same

/-! What types the variables have. A guess is enough. `none`: unknown; the elements of `nil` are unknown. -/

def join : Ty → Ty → Option Ty
  | .nil, t | t, .nil => some t
  | .list a, .list b => some (.list ((join a b).getD .nil))
  | a, b => if a = b then some a else some .nil

def fieldsOf : Ty → Option (List Ty)
  | .record _ fs _ => some (Parse.fieldTypes fs)
  | _ => none

def tyValue : Value → Option Ty
  | .int _ => some .int
  | .bool _ => some .bool
  | .list ⟨[]⟩ => some .nil
  | .list ⟨x :: _⟩ => match x with
    | .int _ => some (.list .int) | .bool _ => some (.list .bool) | .list _ => some (.list .nil)

structure Info where
  results : Array Ty
  /-- The types of the variables -/
  tys : Array (Option Ty)

def tyOf (I : Info) : Cert.Expr → Option Ty
  | .const v => tyValue v
  | .var s => (I.tys[s]?).join
  | .op1 .not _ | .op2 .eq _ _ | .op2 .lt _ _ => some .bool
  | .op1 .len _ | .op1 .bit _ | .op2 .add _ _ | .op2 .mul _ _ => some .int
  | .op2 .and a _ | .op2 .or a _ => tyOf I a
  | .op2 .get a i => match tyOf I a with
    | some (.list .nil) => none
    | some (.list t) => some t
    | some t => match fieldsOf t, i with
      | some fs, .const (.int i) => fs[i.toNat]?
      | _, _ => none
    | none => none
  | .op2 .push a b => match tyOf I a, tyOf I b with
    | some .nil, some t => some (.list t)
    | some (.list s), some t => if s = t then some (.list t) else some ((join (.list s) (.list t)).getD .nil)
    | _, _ => some .nil
  | .op2 .cat a b => match tyOf I a, tyOf I b with
    | some a, some b => join a b
    | _, _ => some .nil
  | .op2 .fill _ v => (tyOf I v).map .list
  | .call f _ => I.results[f]?

def learnTypes (I : Info) : Stmt → Info
  | .skip | .require _ => I
  | .seq a b => learnTypes (learnTypes I a) b
  | .ite _ a b => learnTypes (learnTypes I a) b
  | .loop s _ b => learnTypes { I with tys := I.tys.setIfInBounds s (some .int) } b
  | .set s (.const (.list ⟨[]⟩)) e =>
    let t := match (I.tys[s]?).join, tyOf I e with
      | some a, some b => join a b
      | none, t | t, none => t
    { I with tys := I.tys.setIfInBounds s t }
  | .set _ _ _ => I

/-- The variables that are sets, as their use tells -/
def setsE : Cert.Expr → List Nat
  | .op2 .and a b | .op2 .or a b => side a ++ side b ++ setsE a ++ setsE b
  | .op2 _ a b => setsE a ++ setsE b
  | .op1 _ a | .call _ a => setsE a
  | _ => []
where side | .var s => [s] | _ => []
def setsS : Stmt → List Nat
  | .skip => []
  | .seq a b => setsS a ++ setsS b
  | .set _ p e => setsE p ++ setsE e
  | .require e => setsE e
  | .ite c a b => setsE c ++ setsS a ++ setsS b
  | .loop _ b t => setsE b ++ setsS t

def kindOf : Option Ty → Kind
  | some .int => .int
  | some .bool => .bool
  | none => .val
  | _ => .list

/-! The code of expressions -/

structure Context where
  /-- The functions before this one: the name, and the kinds of the arguments and of the result, if they are compiled. -/
  before : Array (Name × Option (Array Kind × Kind))
  info : Info
  /-- The kind of each variable -/
  kinds : Array Kind
  /-- What `Calls` is for this function -/
  calls : Lean.Expr

structure State where
  /-- The variables of the evaluator, as data -/
  env : Array Lean.Expr
  /-- Those that are Lean variables -/
  vars : Array (Option Lean.Expr)

abbrev M := ReaderT Context MetaM

def value : Lean.Expr := mkConst ``Value
def envOf (st : State) : Lean.Expr := quoteList ``Value st.env.toList
def evalOf (e : Cert.Expr) (st : State) : M Lean.Expr := return mkApp3 (mkConst ``Expr.eval) (← read).calls (envOf st) e.quote
def someV (v : Lean.Expr) : Lean.Expr := mkApp2 (mkConst ``Option.some [0]) value v
def some' (k : Kind) (v : Lean.Expr) : Lean.Expr := mkApp2 (mkConst ``Option.some [0]) k.type v
def optV : Lean.Expr := mkApp (mkConst ``Option [0]) value

def later (x : Lean.Expr) : Lean.Expr := .lam `u (mkConst ``Unit) x .default

/-- The code, a proof that it `Gives` the value of the expression, and its kind -/
structure Out where
  kind : Kind
  code : Lean.Expr
  proof : Lean.Expr

def bindOf (a b x k : Lean.Expr) : Lean.Expr := mkAppN (mkConst ``bindO) #[a, b, x, k]

def convert (o : Out) (y : Lean.Expr) (want : Kind) : M Out := do
  let use (f l : Name) : M Out := return {
    kind := want
    code := bindOf o.kind.type want.type o.code (mkConst f)
    proof := mkAppN (mkConst ``Gives.as) #[o.kind.type, want.type, o.code, o.kind.toValue, y, mkConst f, want.toValue, o.proof, mkConst l] }
  match o.kind, want with
  | .int, .nat => use ``toNat ``toNat_ok
  | .nat, .int => use ``natInt ``natInt_ok
  | .int, .val => use ``boxInt ``boxInt_ok
  | .nat, .val => use ``boxNat ``boxNat_ok
  | .bool, .val => use ``boxBool ``boxBool_ok
  | .list, .val => use ``boxList ``boxList_ok
  | .val, .int => use ``asInt ``asInt_ok
  | .val, .nat => use ``asNat ``asNat_ok
  | .val, .bool => use ``asBool ``asBool_ok
  | .val, .list => use ``asList ``asList_ok
  | a, b => if a == b then return o else throwError "no conversion from {repr a} to {repr b}"

/-- The kind that fits best. For numbers, `nat` if it cannot be negative. -/
partial def natural : Cert.Expr → M Kind
  | .const (.int i) => return if i < 0 then .int else .nat
  | .const (.bool _) => return .bool
  | .const (.list _) => return .list
  | .var s => return (← read).kinds[s]?.getD .val
  | .op1 .not _ | .op2 .eq _ _ | .op2 .lt _ _ => return .bool
  | .op1 _ _ => return .nat
  | .op2 .add a b | .op2 .mul a b => do
    if (← natural a) == .nat && (← natural b) == .nat then return .nat else return .int
  | .op2 .and a b | .op2 .or a b => do
    if (← natural a) == .bool || (← natural b) == .bool then return .bool else return .nat
  | e@(.op2 .get _ _) => return kindOf (tyOf (← read).info e)
  | .op2 _ _ _ => return .list
  | .call f _ => return match (← read).before[f]? with
    | some (_, some (_, k)) => k
    | _ => .val

/-- The elements, if it is a list of expressions -/
def elements? : Cert.Expr → Option (List Cert.Expr)
  | .const (.list ⟨[]⟩) => some []
  | .op2 .push a b => (elements? a).map (· ++ [b])
  | _ => none

mutual
partial def expr (st : State) (e : Cert.Expr) (want : Kind) : M Out := do
  let y ← evalOf e st
  convert (← exprAs st e want) y want

/-- It may have another kind than wanted. -/
partial def exprAs (st : State) (e : Cert.Expr) (want : Kind) : M Out := do
  let y ← evalOf e st
  let pureOut (k : Kind) (t : Lean.Expr) : Out :=
    ⟨k, some' k t, mkAppN (mkConst ``Gives.pure) #[k.type, t, k.toValue, y, mkApp2 (mkConst ``Eq.refl [1]) optV (someV (mkApp k.toValue t))]⟩
  let two (o : Op2) (a b : Cert.Expr) (ka kb k : Kind) (f l : Name) : M Out := do
    let x ← expr st a ka
    let y ← expr st b kb
    let code := bindOf ka.type k.type x.code (.lam `a ka.type (bindOf kb.type k.type y.code (.lam `b kb.type
      (mkApp2 (mkConst f) (.bvar 1) (.bvar 0)) .default)) .default)
    return ⟨k, code, mkAppN (mkConst ``Gives.op2) #[(← read).calls, envOf st, ka.type, kb.type, k.type, x.code, y.code, ka.toValue, kb.toValue,
      mkConst f, k.toValue, o.quote, a.quote, b.quote, x.proof, y.proof, mkConst l]⟩
  let one (o : Op1) (a : Cert.Expr) (ka k : Kind) (f l : Name) : M Out := do
    let x ← expr st a ka
    return ⟨k, bindOf ka.type k.type x.code (mkConst f), mkAppN (mkConst ``Gives.op1) #[(← read).calls, envOf st, ka.type, k.type, x.code,
      ka.toValue, mkConst f, k.toValue, o.quote, a.quote, x.proof, mkConst l]⟩
  match e with
  | .const v =>
    let k := if want == .nat && (← natural e) != .nat then .int else want
    match v, k with
    | .int i, .nat => return pureOut .nat (toExpr i.toNat)
    | .int i, .int => return pureOut .int (toExpr i)
    | .bool b, .bool => return pureOut .bool (toExpr b)
    | .list _, .list => match v.quote with
      | .app _ l => return pureOut .list l
      | _ => throwError "a constant"
    | v, _ => return pureOut .val v.quote
  | .var s =>
    let some (some x) := st.vars[s]? | throwError "variable {s} may have no value"
    return pureOut ((← read).kinds[s]!) x
  | .op1 .not a => one .not a .bool .bool ``notB ``notB_ok
  | .op1 .len a => one .len a .list .nat ``lenL ``lenL_ok
  | .op1 .bit a => one .bit a .nat .nat ``bitN ``bitN_ok
  | .op2 .add a (.op2 .mul (.const (.int (-1))) b) =>
    let x ← expr st a .int
    let y ← expr st b .int
    let int := Kind.int.type
    let code := bindOf int int x.code (.lam `a int (bindOf int int y.code (.lam `b int
      (mkApp2 (mkConst ``subI) (.bvar 1) (.bvar 0)) .default)) .default)
    return ⟨.int, code, mkAppN (mkConst ``Gives.sub) #[(← read).calls, envOf st, x.code, y.code, a.quote, b.quote, x.proof, y.proof]⟩
  -- `a * bit(b)` is a shift: no multiplication, and no number 2^b.
  | .op2 .mul a (.op1 .bit b) =>
    if (← natural a) == .nat then
      let x ← expr st a .nat
      let y ← expr st b .nat
      let nat := Kind.nat.type
      let code := bindOf nat nat x.code (.lam `a nat (bindOf nat nat y.code (.lam `b nat
        (mkApp2 (mkConst ``shlN) (.bvar 1) (.bvar 0)) .default)) .default)
      return ⟨.nat, code, mkAppN (mkConst ``Gives.shl) #[(← read).calls, envOf st, x.code, y.code, a.quote, b.quote, x.proof, y.proof]⟩
    else
      let x ← expr st a .int
      let y ← expr st b .nat
      let code := bindOf Kind.int.type Kind.int.type x.code (.lam `a Kind.int.type (bindOf Kind.nat.type Kind.int.type y.code
        (.lam `b Kind.nat.type (mkApp2 (mkConst ``shlI) (.bvar 1) (.bvar 0)) .default)) .default)
      return ⟨.int, code, mkAppN (mkConst ``Gives.shlI) #[(← read).calls, envOf st, x.code, y.code, a.quote, b.quote, x.proof, y.proof]⟩
  | .op2 .add a b =>
    if (← natural e) == .nat then two .add a b .nat .nat .nat ``addN ``addN_ok else two .add a b .int .int .int ``addI ``addI_ok
  | .op2 .mul a b =>
    if (← natural e) == .nat then two .mul a b .nat .nat .nat ``mulN ``mulN_ok else two .mul a b .int .int .int ``mulI ``mulI_ok
  | .op2 .lt a b =>
    if (← natural a) == .nat && (← natural b) == .nat then two .lt a b .nat .nat .bool ``ltN ``ltN_ok
    else two .lt a b .int .int .bool ``ltI ``ltI_ok
  | .op2 .eq a b => match ← natural a, ← natural b with
    | .nat, .nat => two .eq a b .nat .nat .bool ``eqN ``eqN_ok
    | .int, .int | .int, .nat | .nat, .int => two .eq a b .int .int .bool ``eqI ``eqI_ok
    | .bool, .bool => two .eq a b .bool .bool .bool ``eqB ``eqB_ok
    | .list, _ | _, .list => two .eq a b .list .list .bool ``eqL ``eqL_ok
    | _, _ => two .eq a b .val .val .bool ``eqV ``eqV_ok
  | .op2 .and a b =>
    if (← natural e) == .bool then two .and a b .bool .bool .bool ``andB ``andB_ok else two .and a b .nat .nat .nat ``andN ``andN_ok
  | .op2 .or a b =>
    if (← natural e) == .bool then two .or a b .bool .bool .bool ``orB ``orB_ok else two .or a b .nat .nat .nat ``orN ``orN_ok
  | .op2 .get a i =>
    if (← natural i) == .nat then two .get a i .list .nat .val ``getN ``getN_ok else two .get a i .list .int .val ``getI ``getI_ok
  | .op2 .push a b => match elements? e with
    | some es => list st es .list y fun xs h => return ⟨.list, some' .list xs, mkAppN (mkConst ``Gives.pure)
        #[Kind.list.type, xs, Kind.list.toValue, y, h]⟩
    | none => two .push a b .list .val .list ``pushL ``pushL_ok
  | .op2 .cat a b => two .cat a b .list .list .list ``catL ``catL_ok
  | .op2 .fill a b => two .fill a b .nat .val .list ``fillN ``fillN_ok
  | .call f args =>
    let some (g, sig) := (← read).before[f]? | throwError "no function {f}"
    let some es := elements? args | throwError "the arguments of {g} are no list"
    let some (kinds, k) := sig | throwError "{g} is not compiled"
    unless es.length = kinds.size do throwError "wrong number of arguments"
    let run := mkConst (g ++ `call)
    let hc := mkApp2 (mkConst ``Eq.refl [1]) (← mkAppM ``Option #[← inferType run]) (← mkAppM ``Option.some #[run])
    arguments st es kinds.toList k y fun xs vs h => do
      let arr := mkApp2 (mkConst ``List.toArray [0]) value (quoteList ``Value vs)
      let code := mkAppN (mkConst (g ++ `code)) xs.toArray
      return ⟨k, code, mkAppN (mkConst ``Gives.call) #[(← read).calls, envOf st, k.type, code, k.toValue, toExpr f, args.quote, run, arr, hc, h,
        mkAppN (mkConst (g ++ `code_ok)) xs.toArray]⟩

/-- A list whose elements are data -/
partial def list (st : State) (es : List Cert.Expr) (k : Kind) (y : Lean.Expr) (leaf : Lean.Expr → Lean.Expr → M Out) : M Out :=
  arguments st es (es.map fun _ => .val) k y fun _ vs h =>
    leaf (mkApp2 (mkConst ``List.toArray [0]) value (quoteList ``Value vs)) h

/-- Evaluates `es`, one after the other. `leaf` gets the variables with the results, these as data, and a proof that the list of `es`
has these elements. `k` and `y`: the kind of what `leaf` gives, and what that is the value of. -/
partial def arguments (st : State) (es : List Cert.Expr) (kinds : List Kind) (k : Kind) (y : Lean.Expr)
    (leaf : List Lean.Expr → List Lean.Expr → Lean.Expr → M Out) : M Out := do
  let start : Lean.Expr := mkApp2 (mkConst ``List.toArray [0]) value (quoteList ``Value [])
  let proof := mkApp2 (mkConst ``Eq.refl [1]) optV (someV (mkApp (mkConst ``Value.list) start))
  go (es.zip kinds) (.const (.list #[])) start proof [] []
where
  go (rest : List (Cert.Expr × Kind)) (done : Cert.Expr) (arr h : Lean.Expr) (xs vs : List Lean.Expr) : M Out := do
    match rest with
    | [] => leaf xs vs h
    | (e, ke) :: rest =>
      let x ← expr st e ke
      let ye ← evalOf e st
      withLocalDeclD `x ke.type fun a => do
        let v := mkApp ke.toValue a
        withLocalDeclD `h (mkApp3 (mkConst ``Eq [1]) optV ye (someV v)) fun ha => do
          let h' := mkAppN (mkConst ``push_eval) #[(← read).calls, envOf st, done.quote, e.quote, arr, v, h, ha]
          let o ← go rest (.op2 .push done e) (mkApp3 (mkConst ``Array.push [0]) value arr v) h' (xs ++ [a]) (vs ++ [v])
          let body ← mkLambdaFVars #[a] o.code
          return ⟨k, bindOf ke.type k.type x.code body, mkAppN (mkConst ``Gives.bind)
            #[ke.type, k.type, x.code, ke.toValue, ye, body, k.toValue, y, x.proof, ← mkLambdaFVars #[a, ha] o.proof]⟩
end

/-! The code of statements, with what comes after them -/

def assigned : Stmt → List Nat
  | .skip | .require _ => []
  | .seq a b | .ite _ a b => assigned a ++ assigned b
  | .set s _ _ => [s]
  | .loop s _ b => s :: assigned b

/-- The variables that have a known value after the statement, if those in `t` have one before -/
def after (t : List Nat) : Stmt → List Nat
  | .skip | .require _ => t
  | .seq a b => after (after t a) b
  | .ite _ a b => let u := after t b; (after t a).filter u.contains
  | .set s _ _ => s :: t
  | .loop s _ b => let u := after (s :: t) b; (t.filter (· != s)).filter u.contains

def State.known (st : State) : List Nat := (List.range st.vars.size).filter fun i => (st.vars[i]?).join.isSome

/-- The type of some variables together -/
def tuple : List Lean.Expr → Lean.Expr
  | [] => mkConst ``Unit
  | [t] => t
  | t :: ts => mkApp2 (mkConst ``Prod [0, 0]) t (tuple ts)
def pack (ts xs : List Lean.Expr) : Lean.Expr := match ts, xs with
  | [_], [x] => x
  | t :: ts, x :: xs => mkApp4 (mkConst ``Prod.mk [0, 0]) t (tuple ts) x (pack ts xs)
  | _, _ => mkConst ``Unit.unit
def parts (ts : List Lean.Expr) (s : Lean.Expr) : List Lean.Expr := match ts with
  | [] => []
  | [_] => [s]
  | t :: ts => mkApp3 (mkConst ``Prod.fst [0, 0]) t (tuple ts) s :: parts ts (mkApp3 (mkConst ``Prod.snd [0, 0]) t (tuple ts) s)

/-- `f` with the parts of `s` as variables. `P`: the type of the result, for `s`. `u`: its level -/
partial def split (u : Level) (ts : List Lean.Expr) (s : Lean.Expr) (P : Lean.Expr → Lean.Expr) (f : List Lean.Expr → M Lean.Expr) : M Lean.Expr :=
  match ts with
  | [] => f []
  | [_] => f [s]
  | t :: ts => do
    let motive ← withLocalDeclD `s (tuple (t :: ts)) fun s => mkLambdaFVars #[s] (P s)
    let minor ← withLocalDeclD `x t fun x => withLocalDeclD `y (tuple ts) fun y => do
      let P' := fun y => P (mkApp4 (mkConst ``Prod.mk [0, 0]) t (tuple ts) x y)
      mkLambdaFVars #[x, y] (← split u ts y P' fun ys => f (x :: ys))
    return mkApp5 (mkConst ``Prod.casesOn [u, 0, 0]) t (tuple ts) motive s minor

def emptyEnv : Lean.Expr := mkApp (mkConst ``List [0]) value

/-- The variables after a branch or a round: those in `js` are the Lean variables `xs`, and nothing is known about the others in `lost`. -/
def State.join (st : State) (kinds : Array Kind) (js : List Nat) (xs : List Lean.Expr) (lost : List Nat) (w : Lean.Expr) : State :=
  let st := lost.foldl (fun st i =>
    ⟨st.env.setIfInBounds i (mkApp4 (mkConst ``List.getD [0]) value w (toExpr i) (mkApp (mkConst ``Value.int) (toExpr (0 : Int)))),
      st.vars.setIfInBounds i none⟩) st
  (js.zip xs).foldl (fun st (i, x) => ⟨st.env.setIfInBounds i (mkApp kinds[i]!.toValue x), st.vars.setIfInBounds i (some x)⟩) st

/-- `β`: the type of the result. `Q`: what has to be proven about it and the variables after `s`.
`rest` gives the code after `s`, and a proof of `Rest code env Q`. -/
partial def stmt (st : State) (s : Stmt) (β Q : Lean.Expr) (rest : State → M (Lean.Expr × Lean.Expr)) : M (Lean.Expr × Lean.Expr) := do
  let C := (← read).calls
  let kinds := (← read).kinds
  let env := envOf st
  match s with
  | .skip =>
    let (x, h) ← rest st
    return (x, mkAppN (mkConst ``Good.skip) #[C, env, β, x, Q, h])
  | .seq a b =>
    let Q' ← withLocalDeclD `r β fun r => withLocalDeclD `e emptyEnv fun e => withLocalDeclD `e' emptyEnv fun e' => do
      let run := mkApp3 (mkConst ``Stmt.exec) C e b.quote
      let eq ← mkEq run (← mkAppM ``Option.some #[e'])
      mkLambdaFVars #[r, e] (← mkAppM ``Exists #[← mkLambdaFVars #[e'] (mkAnd eq (mkApp2 Q r e'))])
    let (x, h) ← stmt st a β Q' fun st => stmt st b β Q rest
    return (x, mkAppN (mkConst ``Good.seq) #[C, env, β, x, Q, a.quote, b.quote, h])
  | .require e =>
    let o ← expr st e .bool
    let (x, h) ← rest st
    let code := bindOf (mkConst ``Bool) β o.code (.lam `b (mkConst ``Bool) (mkApp3 (mkConst ``guardB) β (.bvar 0) (later x)) .default)
    return (code, mkAppN (mkConst ``Good.require) #[C, env, β, o.code, x, Q, e.quote, o.proof, h])
  | .set i (.const (.list ⟨[]⟩)) e =>
    let k := kinds[i]!
    let o ← expr st e k
    let old := st.env[i]!
    let (K, h) ← withLocalDeclD `v k.type fun v => do
      let (x, h) ← rest ⟨st.env.setIfInBounds i (mkApp k.toValue v), st.vars.setIfInBounds i (some v)⟩
      return (← mkLambdaFVars #[v] x, ← mkLambdaFVars #[v] h)
    return (bindOf k.type β o.code K, mkAppN (mkConst ``Good.set) #[C, env, k.type, β, o.code, k.toValue, K, Q, toExpr i, e.quote, old,
      mkApp2 (mkConst ``Eq.refl [1]) optV (someV old), o.proof, h])
  | .set i path e =>
    let some (some a) := st.vars[i]? | throwError "variable {i} may have no value"
    unless kinds[i]! == .list do throwError "variable {i} is no list"
    let v ← expr st e .val
    -- Specialize one index, but compile longer paths as ordinary list expressions.
    let (p, ki) ← match path with
      | .op2 .push (.const (.list ⟨[]⟩)) p =>
        pure (p, if (← natural p) == .nat then Kind.nat else Kind.int)
      | _ => pure (path, Kind.list)
    let (put, ok, lemma, wrap) := match ki with
      | .nat => (``putN, ``putN_ok, ``Good.put, ki.toValue)
      | .int => (``putI, ``putI_ok, ``Good.put, ki.toValue)
      | _ => (``putPath, ``putPath_ok, ``Good.putPath, mkApp (mkConst ``id [1]) ki.type)
    let j ← expr st p ki
    let list := Kind.list.type
    let (K, h) ← withLocalDeclD `b list fun b => do
      let (x, h) ← rest ⟨st.env.setIfInBounds i (mkApp Kind.list.toValue b), st.vars.setIfInBounds i (some b)⟩
      return (← mkLambdaFVars #[b] x, ← mkLambdaFVars #[b] h)
    let code := bindOf value β v.code (.lam `v value (bindOf ki.type β j.code (.lam `j ki.type
      (bindOf list β (mkApp3 (mkConst put) a (.bvar 0) (.bvar 1)) K) .default)) .default)
    return (code, mkAppN (mkConst lemma) #[C, env, ki.type, β, v.code, j.code, wrap, a, mkConst put, K, Q, toExpr i, p.quote, e.quote,
      mkConst ok, mkApp2 (mkConst ``Eq.refl [1]) optV (someV (mkApp Kind.list.toValue a)), v.proof, j.proof, h])
  | .ite c a b =>
    let o ← expr st c .bool
    let known := after st.known s
    let lost := (assigned s).eraseDups
    let js := lost.filter known.contains
    let σ := tuple (js.map (kinds[·]!.type))
    let (E, K, h) ← joined st js lost
    let QJ := mkApp2 (mkConst ``Known) σ E
    let done (st : State) : M (Lean.Expr × Lean.Expr) := leave st js σ E
    let (A, ha) ← stmt st a σ QJ done
    let (B, hb) ← stmt st b σ QJ done
    let bool := mkConst ``Bool
    let code := bindOf bool β o.code (.lam `c bool (bindOf σ β (mkApp4 (mkConst ``iteB) σ (.bvar 0) (later A) (later B)) K) .default)
    return (code, mkAppN (mkConst ``Good.ite) #[C, env, σ, β, o.code, A, B, K, Q, c.quote, a.quote, b.quote, E, o.proof, ha, hb, h])
  | .loop i bound t =>
    let o ← expr st bound .nat
    let known := after st.known s
    let lost := (assigned s).eraseDups
    let js := lost.filter known.contains
    for j in assigned t do
      if st.known.contains j && j != i && !js.contains j then throwError "variable {j} is lost in a loop"
    let ts := js.map (kinds[·]!.type)
    let σ := tuple ts
    let (E, K, h) ← joined st js lost
    let QJ := mkApp2 (mkConst ``Known) σ E
    let s0 := pack ts (js.map fun j => (st.vars[j]?).join.getD value)
    let nat := mkConst ``Nat
    let opt := mkApp (mkConst ``Option [0]) σ
    let (f, hf) ← withLocalDeclD `i nat fun n => withLocalDeclD `s σ fun s => do
      let f ← split 1 ts s (fun _ => opt) fun xs => withLocalDeclD `w emptyEnv fun w => do
        let (x, _) ← stmt (enter (st.join kinds js xs lost w) kinds i n) t σ QJ fun st => leave st js σ E
        return x
      let f ← mkLambdaFVars #[n, s] f
      let P := fun s => Id.run do
        let env := mkApp4 (mkConst ``List.set [0]) value (mkApp2 E s (.bvar 0)) (toExpr i) (mkApp (mkConst ``natV) n)
        return .forallE `w emptyEnv (mkApp4 (mkConst ``Good) σ (mkApp2 f n s) (mkApp3 (mkConst ``Stmt.exec) C env t.quote) QJ) .default
      let h ← split 0 ts s P fun xs => withLocalDeclD `w emptyEnv fun w => do
        let (_, h) ← stmt (enter (st.join kinds js xs lost w) kinds i n) t σ QJ fun st => leave st js σ E
        mkLambdaFVars #[w] h
      return (f, ← mkLambdaFVars #[n, s] h)
    let code := bindOf nat β o.code (.lam `n nat
      (bindOf σ β (mkApp5 (mkConst ``iter) σ f (.bvar 0) (toExpr 0) s0) K) .default)
    return (code, mkAppN (mkConst ``Good.loop) #[C, env, σ, β, o.code, f, s0, K, Q, toExpr i, bound.quote, t.quote, E,
      mkApp2 (mkConst ``Eq.refl [1]) emptyEnv env, o.proof, hf, h])
where
  enter (st : State) (kinds : Array Kind) (i : Nat) (n : Lean.Expr) : State :=
    -- A slot reused by a plain assignment can have type Int even inside a loop.
    let x := match kinds[i]! with
      | .nat => some n
      | .int => some (mkApp (mkConst ``Int.ofNat) n)
      | _ => none
    ⟨st.env.setIfInBounds i (mkApp (mkConst ``natV) n), st.vars.setIfInBounds i x⟩
  /-- The end of a branch or a round -/
  leave (st : State) (js : List Nat) (σ E : Lean.Expr) : M (Lean.Expr × Lean.Expr) := do
    let kinds := (← read).kinds
    let ts := js.map (kinds[·]!.type)
    let xs ← js.mapM fun j => match (st.vars[j]?).join with
      | some x => pure x
      | none => throwError "variable {j} may have no value"
    let s := pack ts xs
    let env := envOf st
    let opt := mkApp (mkConst ``Option [0]) σ
    let x := mkApp2 (mkConst ``Option.some [0]) σ s
    -- fun r (h : some s = some r) => h ▸ ⟨env, rfl⟩
    let h ← withLocalDeclD `r σ fun r => withLocalDeclD `h (mkApp3 (mkConst ``Eq [1]) opt x (mkApp2 (mkConst ``Option.some [0]) σ r)) fun h =>
      mkLambdaFVars #[r, h] (mkAppN (mkConst ``leave_ok) #[σ, E, s, env, r, mkApp2 (mkConst ``Eq.refl [1]) emptyEnv env, h])
    return (x, h)
  /-- `E`, and the code after the branches or the loop with its proof -/
  joined (st : State) (js lost : List Nat) : M (Lean.Expr × Lean.Expr × Lean.Expr) := do
    let kinds := (← read).kinds
    let ts := js.map (kinds[·]!.type)
    let σ := tuple ts
    let E ← withLocalDeclD `s σ fun s => withLocalDeclD `w emptyEnv fun w => do
      mkLambdaFVars #[s, w] (envOf (st.join kinds js (parts ts s) lost w))
    withLocalDeclD `s σ fun s => do
      let K ← split 1 ts s (fun _ => mkApp (mkConst ``Option [0]) β) fun xs => withLocalDeclD `w emptyEnv fun w =>
        return (← rest (st.join kinds js xs lost w)).1
      let K ← mkLambdaFVars #[s] K
      let P := fun s => .forallE `w emptyEnv (mkApp4 (mkConst ``Rest) β (mkApp K s) (mkApp2 E s (.bvar 0)) Q) .default
      let h ← split 0 ts s P fun xs => withLocalDeclD `w emptyEnv fun w => do
        mkLambdaFVars #[w] (← rest (st.join kinds js xs lost w)).2
      return (E, K, ← mkLambdaFVars #[s] h)

/-! Functions -/

def addDef (x : Name) (t e : Lean.Expr) (inline : Bool := false) : MetaM Unit := do
  let d := .defnDecl { name := x, levelParams := [], type := t, value := e, hints := .abbrev, safety := .safe }
  addDecl d
  if inline then setInlineAttribute x
  compileDecl d
def addThm (x : Name) (t e : Lean.Expr) : MetaM Unit := addDecl <| .thmDecl { name := x, levelParams := [], type := t, value := e }

def hasLoop : Stmt → Bool
  | .loop .. => true
  | .seq a b | .ite _ a b => hasLoop a || hasLoop b
  | _ => false

def function (c : Name) (f : Fn) (results : Array Ty) (before : Array (Name × Option (Array Kind × Kind))) : MetaM (Array Kind × Kind) := do
  let vars := f.params.length + f.locals
  let start : Info := ⟨results, (f.params.map some).toArray ++ Array.replicate f.locals none⟩
  let info := (List.range 3).foldl (fun I _ => learnTypes I f.body) start
  let sets := setsS f.body ++ setsE f.ret
  let onlyLoop (i : Nat) := !(plain f.body).contains i && (loops f.body).contains i && i ≥ f.params.length
  let kinds := (Array.range vars).map fun i => match kindOf (info.tys[i]?).join with
    | .int => if sets.contains i || onlyLoop i then Kind.nat else .int
    | k => k
  let calls := mkConst (c ++ `calls)
  let ctx : Context := ⟨before, info, kinds, calls⟩
  let ps := (kinds.extract 0 f.params.length)
  let run := mkConst (c ++ `call)
  let zeros := List.replicate f.locals (mkApp (mkConst ``Value.int) (toExpr (0 : Int)))
  let k ← natural f.ret |>.run ctx
  withLocalDeclsD (ps.mapIdx fun i p => ((`a).appendIndexAfter i, fun _ => pure p.type)) fun xs => do
    let args := (ps.zip xs).toList.map fun (k, x) => mkApp k.toValue x
    let st : State := ⟨(args ++ zeros).toArray, xs.map some ++ Array.replicate f.locals none⟩
    let Q ← withLocalDeclD `r k.type fun r => withLocalDeclD `e emptyEnv fun e => do
      mkLambdaFVars #[r, e] (← mkEq (mkApp3 (mkConst ``Expr.eval) calls e f.ret.quote) (someV (mkApp k.toValue r)))
    let (code, h) ← (stmt st f.body k.type Q fun st => do
      let o ← expr st f.ret k
      return (o.code, o.proof)).run ctx
    addDef (c ++ `code) (← mkForallFVars xs (mkApp (mkConst ``Option [0]) k.type)) (← mkLambdaFVars xs code) (!hasLoop f.body)
    let list := quoteList ``Value args
    let statement := mkApp4 (mkConst ``Gives) k.type (mkAppN (mkConst (c ++ `code)) xs) k.toValue (mkApp run list)
    let proof := mkAppN (mkConst ``Gives.fn) #[calls, k.type, mkAppN (mkConst (c ++ `code)) xs, k.toValue, mkConst c, list, h]
    addThm (c ++ `code_ok) (← mkForallFVars xs statement) (← mkLambdaFVars xs proof)
  return (ps, k)
where
  loops : Stmt → List Nat
    | .loop s _ b => s :: loops b
    | .seq a b | .ite _ a b => loops a ++ loops b
    | _ => []
  plain : Stmt → List Nat
    | .loop _ _ b => plain b
    | .seq a b | .ite _ a b => plain a ++ plain b
    | .set s _ _ => [s]
    | _ => []

/-- The function for a list of arguments. It takes them apart. -/
def wrapper (c : Name) (ps : Array Kind) (k : Kind) : MetaM Unit := do
  let run := mkConst (c ++ `call)
  let pat := mkApp (mkConst ``List [0]) value
  let (code, h) ← withLocalDeclD `args pat fun args => do
    let goal (code args : Lean.Expr) := mkApp4 (mkConst ``Gives) value code (mkConst ``same) (mkApp run args)
    let rec go (ps : List Kind) (rest : Lean.Expr) (all : Lean.Expr → Lean.Expr) (xs : List Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
      let none' := mkApp (mkConst ``Option.none [0]) value
      let refused (args : Lean.Expr) := mkApp3 (mkConst ``Gives.none) value (mkConst ``same) (mkApp run args)
      match ps with
      | [] =>
        let body := bindOf k.type value (mkAppN (mkConst (c ++ `code)) xs.toArray) (mkConst (box k))
        let motive := .lam `l pat (mkApp (mkConst ``Option [0]) value) .default
        let more := .lam `h value (.lam `t pat none' .default) .default
        let code := mkAppN (mkConst ``List.casesOn [1, 0]) #[value, motive, rest, body, more]
        let nil := mkApp (mkConst ``List.nil [0]) value
        let proof := mkAppN (mkConst ``Gives.as) #[k.type, value, mkAppN (mkConst (c ++ `code)) xs.toArray, k.toValue, mkApp run (all nil),
          mkConst (box k), mkConst ``same, mkAppN (mkConst (c ++ `code_ok)) xs.toArray, mkConst (boxOk k)]
        let motiveP ← withLocalDeclD `l pat fun l => mkLambdaFVars #[l] (goal (code.replaceFVar rest l) (all l))
        let moreP ← withLocalDeclD `h value fun h => withLocalDeclD `t pat fun t => mkLambdaFVars #[h, t]
          (refused (all (mkApp3 (mkConst ``List.cons [0]) value h t)))
        return (code, mkAppN (mkConst ``List.casesOn [0, 0]) #[value, motiveP, rest, proof, moreP])
      | p :: ps =>
        let cons (h t : Lean.Expr) := mkApp3 (mkConst ``List.cons [0]) value h t
        let motive := .lam `l pat (mkApp (mkConst ``Option [0]) value) .default
        let (minor, minorP) ← withLocalDeclD `v value fun v => withLocalDeclD `t pat fun t => do
          -- the argument as a variable of its kind
          let (conv, convOk) := match p with
            | .int => (``asInt, ``asInt_ok) | .nat => (``asNat, ``asNat_ok) | .bool => (``asBool, ``asBool_ok)
            | .list => (``asList, ``asList_ok) | .val => (``some', ``some'_ok)
          let (K, H) ← withLocalDeclD `x p.type fun x => do
            let (code, h) ← go ps t (fun l => all (cons (mkApp p.toValue x) l)) (xs ++ [x])
            return (← mkLambdaFVars #[x] code, ← mkLambdaFVars #[x] h)
          let x := mkApp (mkConst conv) v
          let motive ← withLocalDeclD `v value fun v => mkLambdaFVars #[v] (mkApp run (all (cons v t)))
          return (← mkLambdaFVars #[v, t] (bindOf p.type value x K),
            ← mkLambdaFVars #[v, t] (mkAppN (mkConst ``Gives.arg) #[p.type, x, p.toValue, v, K, motive, mkApp (mkConst convOk) v, H]))
        let code := mkAppN (mkConst ``List.casesOn [1, 0]) #[value, motive, rest, none', minor]
        let nil := mkApp (mkConst ``List.nil [0]) value
        let motiveP ← withLocalDeclD `l pat fun l => mkLambdaFVars #[l] (goal (code.replaceFVar rest l) (all l))
        return (code, mkAppN (mkConst ``List.casesOn [0, 0]) #[value, motiveP, rest, refused (all nil), minorP])
    let (code, h) ← go ps.toList args id []
    return (← mkLambdaFVars #[args] code, ← mkLambdaFVars #[args] h)
  let type := mkForall `args .default pat (mkApp (mkConst ``Option [0]) value)
  addDef (c ++ `untyped) type code
  let statement ← withLocalDeclD `args pat fun args => mkForallFVars #[args]
    (mkApp4 (mkConst ``Gives) value (mkApp (mkConst (c ++ `untyped)) args) (mkConst ``same) (mkApp run args))
  addThm (c ++ `untyped_ok) statement h
where
  box : Kind → Name | .int => ``boxInt | .nat => ``boxNat | .bool => ``boxBool | .list => ``boxList | .val => ``some'
  boxOk : Kind → Name | .int => ``boxInt_ok | .nat => ``boxNat_ok | .bool => ``boxBool_ok | .list => ``boxList_ok | .val => ``some'_ok

elab "compile_library " n:ident strict:(" strict")? : command => liftTermElabM do
  let name := n.getId
  let d ← match ← (Parse.libraryFile ["theories"] name.toString).run with
    | .ok d => pure d
    | .error e => throwError e
  let mut before : Array (Name × Option (Array Kind × Kind)) := #[]
  let mut results : Array Ty := #[]
  let mut left : Array String := #[]
  let calls := mkConst ``Calls
  let run := mkForall `args .default (mkApp (mkConst ``List [0]) value) optV
  let mut compiled : Array Lean.Expr := #[]
  for f in d.names.fns do
    let c := name ++ f.name.toName
    let sig ← try
        let s ← function c f results before
        wrapper c s.1 s.2
        pure (some s)
      catch e =>
        left := left.push s!"{f.name}: {← e.toMessageData.toString}"
        pure none
    addDef (c ++ `slow) run (mkApp (mkConst ``FnCode.run) (mkApp2 (mkConst ``Fn.fast) (mkConst c) (mkConst (c ++ `calls))))
    let slowOk := mkApp2 (mkConst ``Fn.fast_eq) (mkConst c) (mkConst (c ++ `calls))
    if sig.isSome then
      addDef (c ++ `best) run (mkApp2 (mkConst ``Compiled.orElse) (mkConst (c ++ `untyped)) (mkConst (c ++ `slow)))
      addThm (c ++ `best_eq) (← mkEq (mkConst (c ++ `best)) (mkConst (c ++ `call)))
        (mkAppN (mkConst ``orElse_eq) #[mkConst (c ++ `untyped), mkConst (c ++ `slow), mkConst (c ++ `call), slowOk, mkConst (c ++ `untyped_ok)])
    else
      addDef (c ++ `best) run (mkConst (c ++ `slow))
      addThm (c ++ `best_eq) (← mkEq (mkConst (c ++ `best)) (mkConst (c ++ `call))) slowOk
    compiled := compiled.push (mkConst (c ++ `best))
    before := before.push (c, sig)
    results := results.push f.result
  addDef (name ++ `compiled) calls (mkApp2 (mkConst ``List.toArray [0]) run (Value.quote.listExpr run compiled.toList))
  -- Both lists have equal elements, one after the other.
  let mut proof ← mkEqRefl (mkApp (mkConst ``List.nil [0]) run)
  for (c, _) in before.reverse do
    proof ← mkAppM ``cons_congr #[mkConst (c ++ `best_eq), proof]
  let eq ← mkEq (mkConst (name ++ `compiled)) (mkApp (mkConst ``Library.calls) (mkConst (name ++ `lib)))
  addThm (name ++ `compiled_eq) eq (← mkCongrArg (mkConst ``List.toArray [0] |>.app run) proof)
  addDef (name ++ `ready) (mkApp (mkConst ``Ready) (mkConst (name ++ `lib))) (← mkAppOptM ``Subtype.mk #[none, ← withLocalDeclD `C calls fun C => do
    mkLambdaFVars #[C] (← mkEq C (mkApp (mkConst ``Library.calls) (mkConst (name ++ `lib)))), mkConst (name ++ `compiled), mkConst (name ++ `compiled_eq)])
  if !left.isEmpty then
    let msg := m!"not compiled:\n{"\n".intercalate left.toList}"
    if strict.isSome then throwError msg else logInfo msg

end Cert.Compile
