# Specification

A certificate shows that a CNF has a given number of models, or whether it has one. It is a list of commands that use the functions of a
library. Lean proves once that these functions are right; after that, a certificate only has to be run.

The exact version of what follows is the code: `Checker/Lang.lean` (language), `Checker/Core.lean` (certificates),
`Checker/Parse.lean` (syntax of libraries), `Checker/Read.lean` (syntax of certificates and data), `Checker/Stream.lean` (reading line by line).

## 1. Parts

| Part | Contains | Trusted? |
|---|---|---|
| Library | records, invariants, functions | no, if it is proven what the answer means (section 5) |
| Lean proof | every function that returns a type with an invariant keeps it | no, Lean checks it |
| Certificate | commands that use one library | no |
| Input | the formula, as data | yes, it is the question |

Also trusted: that statement, Lean and its compiler, the reading of the input, and the printing of the answer.

## 2. Core

### Values

    v ::= integer (unbounded) | true | false | [v, ..., v]

A record is the list of its fields.

### Expressions

    e   ::= constant | variable | op1 e | e op2 e | call f(e, ..., e)
    op1 ::= not | len | bit
    op2 ::= add | mul | eq | lt | and | or | get | push | cat | fill

- `eq` compares any two values. All other operators refuse operands of the wrong form.
- `get` refuses an index outside the list.
- `fill(n, v)` is a list of `n` copies of `v`. It refuses `n < 0`.
- `and` and `or` always evaluate both sides, so a refusal on either side refuses.
- `and` and `or` of two integers work on their binary digits, and `bit(i)` is 2^i. So an integer can be a set of numbers.
  All three refuse negative integers.
- `f` is the number of a function. A function can only call those before it.

### Statements

    s ::= skip | s; s | x[e]...[e] := e | require e | if e then s else s | for i < e: s

- An assignment replaces the element at that path. An index outside the list refuses.
- `require` refuses unless the value is `true`.
- `for` computes its bound once, and sets `i` to 0, 1, ... at the start of each round. A bound of 0 or less gives no rounds.

### Functions

A function has types for its parameters and its result, a number of local variables, a body, and one expression that is
returned at the end. Local variables start as 0. A refusal anywhere refuses the whole call.

Everything terminates: bounds are fixed when a loop starts, and there is no recursion. Time and memory have no limit.

### Types

    t ::= int | bool | list(t) | record(name, types of the fields, optional number of the invariant)

A value is *valid* for a type if it has that form, and every invariant in it evaluates to `true`.

## 3. Library files

Indentation gives the blocks. `#` starts a comment. Names have to be defined before they are used.

    library   ::= (import NAME)* item*
    item      ::= record NAME(field: type, ...)
                    [invariant expr]                  # indented, on the next line
                | fn NAME(x: type, ...) -> type: block
                | answer NAME
    type      ::= int | bool | list(type) | RECORD
    statement ::= x path := expr | require expr | return expr
                | if expr: block [else: block] | for i < expr: block
    path      ::= ([expr] | .field)*

- Certificates can call every function. Those that say what something means, such as `count`, are only there for invariants and may be slow.
- An invariant is an expression over the fields. The checker evaluates it only with `--invariants`.
- `answer` names a record of two fields, the input and the answer. Without it, a library has the answer of those that it imports. A base
  for others needs none.
- `return` appears once, as the last line of a function.

A library can import any number of others, and uses their records and functions as its own:

- A library is read once, however many import it: at the first `import` that leads to it, and there after all that it imports itself.
  So the functions of a library always come after those of its imports. Their order is all that the numbers of functions depend on.
- All libraries that are read share one set of names. A record or a function with a name that exists already is an error, also if
  both come from imports. There is no way to rename or to hide one.
- If the imports have different answers, the library has to name its own with `answer`.
- A library that imports itself, directly or through others, is an error.
- This is only for reading. The result is one list of functions, as if all had been written in one file. The core knows no imports.

Operators, the loosest first:

    or
    and
    not
    ==  <  <=          (no chains)
    +  -  ++
    *  &  |            (& and | are 'and' and 'or' of integers)
    x[e]  x.field

Atoms are numbers, `true`, `false`, variables, `(e)`, `[e, ...]`, `len(e)`, `bit(e)`, `push(list, e)`, `array(n, e)`,
`RECORD(e, ...)` and `function(e, ...)`.

Only the parser knows these:

- `a <= b` is `not (b < a)`, and `a - b` is `a + (-1) * b`.
- `x.field` is an index.
- Expressions are checked for their types, and a variable keeps one type.

## 4. Certificate files

    library NAME [input]
    [ADDRESS :=] FUNCTION ARGUMENT ...
    delete ENTRY ...

- Addresses are 0, 1, 2, ... in this order, and are never used again. Writing them in front is optional, for people; a wrong one is an error.
- With `input` in the header, address 0 holds the checker's input file, checked against the type of the first field of the library's
  answer record. The first call then makes address 1.
- An entry is an address, or `-n` for the `n`-th last entry before this line. That one is deleted after the line.
- An argument is an entry or an inline value. Write `=42` or `=-42` for an integer, `true` or `false` for a boolean, and
  `[2, 3, 0, 1]` for a list. An inline value takes no address and is checked against the parameter's type. A value cannot supply
  a record with an invariant.
- Call: the type of each argument must be exactly that of the parameter. If the type of the result has no invariant inside, the result must
  have the form of that type.
- `delete`: the entry must still exist.
- The file can be compressed with `gzip` or `zstd`. The checker runs these programs for that; they need no trust, as nothing in a certificate does.
- Each command is one line. A checker reads one line at a time, so long data is best cut into several entries.
- At the end of the file, the last entry must be there, and have the type of the answer. Its first field must equal the input. Its
  second field is the answer.

For older certificates, the checker accepts standalone data as `[ADDRESS :=] TYPE VALUE` or `[ADDRESS :=] literal TYPE VALUE`.

The input is a file with one value. Or it is a CNF in DIMACS, which is read as the value `[[variables, clauses], shown]`:

- The clauses and literals are as in the file, in its order, also tautologies, repeated literals and repeated clauses. Lines do not matter for them.
- `shown` has the variables of the line `c p show .. 0`, ascending and each once. Without this line, all.
- Strict: a missing header, a wrong number of clauses, a variable that is too large, a last clause without 0, two lines `c p show`, and `c ind` are errors.
  Other lines that start with `c` are comments.

With weights, as Ganak and the model counting competition write them, the value is `[[variables, clauses], shown, weights]`:

- `c p weight L W 0` gives the literal `L` the weight `W`. `W` is a number: digits with an optional sign, then an optional `.digits` or `/digits`,
  and after a decimal an optional exponent (`1.5e-3`). Or it is complex: `A+Bi` or `A-Bi`, where `A` and `B` are such numbers, with or without
  spaces around the sign in the middle. Nothing is rounded.
- `weights` has, for each variable `v`, at place `v - 1`, the pair of the weights of `v` and of `-v`. A weight is `[re, im, den]`, for
  `(re + im i) / den`, in lowest terms, with `den > 0`.
- If only one literal of a variable has a weight `W`, the other has `1 - W`. If none has, both have 1. This is what Ganak does.
- `shown` has the variables of `c p show` and those of `c p optshow .. 0` (all if there is no `c p show`), as Ganak multiplies by the
  weights of both. Arjun writes `c p optshow` for variables that the shown ones determine, and then this is Ganak's count. Two lines
  `c p optshow` are an error (Ganak takes the last one). Without weights, `c p optshow` is not read: the shown variables are those of
  `c p show`.
- A weight of a variable that is not shown does not count: the variable has `[1, 1]`, whatever the file says. Ganak drops such weights
  too, so this is the count that Ganak prints.
- A file is weighted if it has a line `c p weight`, a line `c t wmc`, `c t pwmc` or `c t wpmc`, or a line `c MUST MULTIPLY BY`. Otherwise the
  value is as above, without `weights`.
- `c MUST MULTIPLY BY F 0` is a factor for the count, a number as a weight is. Then the value is `[[[variables, clauses], shown, weights], F]`,
  and the count is `F` times the weighted count (`IsScaledCount`, library `scaled`). With more than one such line the last one counts. For
  factors that are well formed this is what Ganak does, whose parser sets the factor and does not multiply; a line that it cannot read, it
  skips, and here that is an error. The factor can be 0, negative or complex, and there can be one without weights or with `c t mc`: then
  all weights are 1. With `c t mc` or `c t pmc` it has to be an integer.
- More errors: two weights for one literal, a denominator 0, weights together with `c t mc` or `c t pmc`, conflicting recognized `c t` tasks
  (`pwmc` and `wpmc` are equivalent), a line `c MUST` that is not `c MUST MULTIPLY BY F 0`, a factor that is not an integer with `c t mc` or
  `c t pmc`, and two lines `c p optshow` in a weighted file.

This reader, `Checker/Dimacs.lean`, is trusted. It is not part of the core and knows no library. So `sat`, whose input has no list `shown`, does not take CNFs yet.

## 5. What has to be proven

For every function of a library that returns a type with an invariant, also inside a list or a field (`Library.Admitted`):

> If all arguments are valid and the function returns a value, that value is valid.

`check_sound` shows, for all libraries, that an accepted pair of input and answer is then valid for the type of the answer.

This need not be proven again for a library that is imported: `Imports.admitted` (`ProofKit/Import.lean`) shows that it carries over, also
when the functions get other numbers.

`Meaning/Claim.lean` says without the library what an answer means. Each library has a proof of one of the claims
(`certified` in `theories/*/Theorem.lean`). If a certificate is accepted, the input is a CNF whose variables are all in scope, and:

| Claim | Libraries | The answer |
|---|---|---|
| `CountsModels` | `count`, `clauses` | is its number of models |
| `CountsProjected` | `components`, `arjun`, `tables`, `diagrams`, `horn`, `layers`, `cover`, `cubes`, `ganak` | is the number of ways to set the shown variables that are part of a model. The input is the CNF with a list of these |
| `CountsWeighted` | `weights`, `warjun` | is `[re, im, den]`, and `(re + im i) / den` is the weighted count: the sum, over the ways to set the shown variables that are part of a model, of the product of the weights of the literals that are true. The input is the CNF with the shown variables and a pair of weights for each variable. See `Meaning/Weighted.lean` |
| `Simplifies` | `simplify` | is `[problem, k]`: the count of the input is `2^k` times the count of this problem |
| `DecidesModels` | `sat` | is `[true, literals]`, and all assignments that make these literals true are models, and there is one; or `[false, []]`, and there is no model |

The claim is what a reader has to trust, not the definitions in the library.

## 6. Results

| Output | Meaning |
|---|---|
| `ACCEPTED answer` | from `check`: accepted for this library. Whether it is proven is another question |
| `PROVEN answer` | from `check-LIBRARY`: accepted, and the library equals the one with the proof |
| `REJECTED ...` | anything else |

## 7. The library `count`

    record Lit(var: int, positive: bool)
    record Formula(nvars: int, clauses: list(list(Lit)))      # variables 0 .. nvars-1
    record Counted(formula: Formula, n: int)
      invariant n == count(formula)
    answer Counted

`count` goes through all assignments, and counts those where every clause holds.

| Function | Formula of the result | Count |
|---|---|---|
| `empty()` | no variables, no clauses | 1 |
| `free(x)` | one more variable, in no clause | 2 * x.n |
| `forced(x, value)` | one more variable, with a unit clause that gives its value | x.n |
| `merge(x, y)` | one more variable: `x` where it is false, `y` where it is true. The sizes must be equal | x.n + y.n |
| `permute(x, p)` | variable `v` becomes `p[v]`. `p` must be a permutation | x.n |

## 8. The library `clauses`

    import count
    record Follows(premises: Formula, clause: list(Lit))
      invariant follows(premises, clause)      # the clause is true in all models of the premises

| Function | Result |
|---|---|
| `pick(F, i, clause)` | `clause` follows from `F`, as it contains clause `i` of `F` |
| `resolve(a, b, v, clause)` | `clause` follows, by resolution of `a` and `b` on `v` |
| `add(x, f)` | `x` with the clause of `f`, and the same count |
| `drop(x, f, i)` | `x` without clause `i`, which follows from the others, and the same count |

## 9. Example

`x1 or x0` has 3 models:

    library count
    0 := empty
    1 := forced 0 true     # x0 is true: 1 model
    2 := free 0            # x0 is free: 2 models
    3 := merge 1 2         # split on x1: 3 models

The input is `[2, [[[1, true], [0, true]]]]`.

## 10. The libraries `cnf` and `components`

`cnf` is the base of `components`, `arjun`, `simplify`, `tables` and `sat`. It defines `Formula(nvars, clauses)`, `wellFormed`, `holds`, `count` and
`entails(F, clauses)`, and has no `answer`. So no certificate can name it.

`count` builds formulas, so each step costs as much as the whole formula. `components` keeps the formula `F` fixed, and makes statements
about components of the search. A literal is `v` or `-v` for the variables 1, 2, .., and sets of variables or clauses are integers
with one bit for each element:

    record Problem(formula, show)                 # what is counted: ways to set the variables in show that are part of a model
    record Implied(F, clauses)                    # clauses that are true in all models of F
    record Component(F, show, opt, vars, assumedFalse, clauseSet, n)
      invariant extendableCount(F, vars & show, assumedFalse) <= n and n <= settledCount(F, vars, vars & opt, clauseSet)
    record Determined(F, small, big)              # in the models of F, the variables in small determine those in big
    answer Counted(problem, n)

- `extendableCount`: in how many ways the shown variables in `vars` can be set in models of `F` where all literals of `assumedFalse` are false.
- `settledCount`: in how many ways those in `opt` can be set, so that `vars` make the clauses in `clauseSet` true on their own.
- `opt`: the shown variables, and some that they determine. The search may decide these, too.

If `vars` are all variables, `assumedFalse` is empty and `clauseSet` has all clauses, both are the count, as `show` determines `opt`.

| Function | Result |
|---|---|
| `start(F)`, `learn(D, steps)` | clauses, each by unit propagation over the given earlier ones, as in LRAT |
| `index(D)` | for each literal, the set of clauses with it, also in pieces of 30 clauses, so that a long branch adds its clauses piece by piece |
| `empty(D, show, opt)` | the component without variables, `n = 1` |
| `product(x, y)` | two components without a common variable: `x.n * y.n` |
| `split(D, X, p, q, s)` | a decision: the sum of both sides. Given clauses lead to the literals of each side by unit propagation |
| `imply(D, X, p, assumedFalse, b)` | the same with one side |
| `same(F, set)` | a set determines itself, for `opt = show` |
| `whole(p, d, P)`, `unsat(D, i, P)` | the count of `P`; 0 if clause `i` is empty |

A side can also set hidden variables that nothing forces (`chosen`): it is enough that there is one way.

`check --invariants` also evaluates the invariant of each entry. That is only for tests on very small formulas.
A long list of steps can be cut into several calls of `learn`; the clauses keep their numbers.

Open: sets of clauses take one bit for each clause of `F`. A long branch builds its sets from pieces, but the other steps still work on
whole sets, which is slow above about 100,000 clauses.

## 11. The libraries `arjun` and `simplify`

They are for what Arjun does before the search. They take the steps of `arjun --certify` as they are, and are proven.

    import components
    record AtMost(small, big)
      invariant projectedCount(small) <= projectedCount(big)
    record Reduced(from, to, k)
      invariant projectedCount(from) == 2^k * projectedCount(to)

| Function | Result |
|---|---|
| `pick(D, ids, show)` | the problem with these clauses. Says nothing about its count |
| `follows(P, D, Q, by)` | `AtMost(P, Q)`: each clause of `Q` contains one of `D`, which follow from `P` |
| `define(P, n, defs)` | `AtMost(P, big)`: `big` has new variables, or some that `P` does not use, each as an AND of others |
| `reduce(a, b, c)` | `Reduced(P, Q, 0)`: three `AtMost` in a circle, from `P` to `Q`, to `Q` with definitions, and back |
| `twice(F, small)`, `determined(D, F, small, big, ids)` | variables that others determine: in two copies of `F` that share `small`, they are the same |
| `reproject(d, P, show)` | `Reduced`: it does not matter if such variables are shown |
| `flips(D, P, group, by)` | `Reduced`: a shown variable that can be flipped in each model, together with hidden ones, is a factor of 2 |
| `left(r)`, `chain(r, s)` | what is left; one after the other |
| `back(r, c)` | the count of `r.from`, from that of `r.to` |

So one certificate has Arjun's part, the search on what is left, and `back` as its last line. `simplify` imports `arjun`, and has an answer for Arjun alone:

    record Simplified(problem, result(problem, k))
    answer Simplified

`ganak --unicert F.cert F.cnf` writes certificates for `arjun`, and `arjun --unicert F.cert F.cnf` those for `simplify`.

## 12. The library `tables`

It counts by tables instead of a search, for formulas of small width: dynamic programming over a tree decomposition, or any other order
in which variables are taken in and leave again. It imports `arjun`, so one certificate can have Arjun's part, tables and the search. It is proven.

    import arjun
    record Table(F, show, opt, vars, scope, clauseSet, ns)
      invariant .. and ascending(F.nvars, scope) and len(ns) == bit(len(scope)) and
                entriesHold(F, show, opt, vars, scope, clauseSet, ns)

`scope` lists the variables that the table still knows, in ascending order. It has one number for each way to set them: in entry `j`,
`scope[k]` is true if bit `k` of `j` is set. `vars` are the variables that were taken in, and `clauseSet` the clauses. The invariant says
for each entry what `Component` says for its one number, with the entry as what is assumed: the number is at least the number of ways to
set the shown variables of `vars` that can be part of a model with this entry, and at most the number of ways to set the variables of
`vars & opt` so that all clauses of `clauseSet` are true.

| Function | Result |
|---|---|
| `leaf(D, show, opt, i, scope, at)` | the table of clause `i`: 1 where it is true, 0 where not. `scope` has its variables, and may have more |
| `join(x, y, scope, ax, ay)` | both together. Each entry is the product of one entry of `x` and one of `y` |
| `sumOut(x, k)` | `scope[k]` leaves. It is a variable of `opt`: the entries where it is true and false add up |
| `anyOut(x, k)` | the same for a variable that is not shown: the entry is 1 if the sum is not 0. All shown variables of the table must still be in the scope |
| `close(x)` | a table without scope is a `Component` that assumes nothing, for `whole`, `product` and all other functions |

The certificate says where things are, and the checker only looks there: `at[t]` is the place in `scope` of the variable of literal `t`
of the clause, and `ax[p]` the place in the new scope of `x.scope[p]`. So each entry of a new table takes a fixed number of steps for
each variable of the scope, and a table of `w` variables `2^w` of these. What two tables that are joined have both taken in must be in
both scopes. A variable that is in no clause is counted if it is in the scope of a leaf. See `docs/ganak-emission-tables.md`.

Open: a table is for clauses of the formula as it is, and `close` gives a component without assumptions. So tables count the formula, or
parts of it that share no variable, but not a component below decisions of the search.

## 13. The library `diagrams`

It counts with decision diagrams: one for each clause, `and` of two, `exists` for a hidden variable, and the number of ways for which the
result is true. It imports `components`. It is proven: `check-diagrams` says `PROVEN`. The proof is in `theories/Diagrams/Proof/`:
`Math.lean` has the rules for the steps of `ddAnd`, `ddExists` and `ddCofactor`, for diagrams as mathematics; `Rel.lean` what a `Relation`
means, and why the counts of `ddCount` are the number of ways; `Meaning.lean` and `Ok.lean` that the invariants say this; and `Admitted.lean`
that the loops of the library check exactly these rules, for each function that returns a `Relation`, a `Cofactor` or a `Component`.

    import components
    record Node(var, lo, hi)
    record Relation(F, show, opt, vars, clauseSet, hidden, nodes, root)
      invariant .. and shaped(F.nvars, nodes) and relates(F, vars, clauseSet, hidden, nodes, root)
    record Cofactor(n, from, at, v, hi, nodes, root)
      invariant .. and cofactors(n, from, at, v, hi, nodes, root)

A diagram is a list of nodes. Node 0 is false and node 1 is true. Each other node tests a variable and names two nodes before it. So the
value of a node follows from those before it, and no function walks a diagram from the top. `Relation` says, for each assignment: if it
is a model of `F`, node `root` is true; and if the node is true, the variables in `hidden` can be set in another way so that the clauses
of `clauseSet` are true.

| Function | Result |
|---|---|
| `ddClause(D, show, opt, i, order, inv)` | clause `i` as a chain, with its literals in this order |
| `ddTrue(D, show, opt, vs)` | the diagram that is always true; it takes in variables that are in no clause |
| `ddAnd(x, y, nodes, steps)` | both. A variable that is hidden in one may not be a variable of the other |
| `ddCofactor(x, v, hi, nodes, steps)` | `Cofactor`: `x` with `v` set to `hi` |
| `ddExists(x, lo, hi, nodes, steps)` | `v` is hidden now: the `or` of the two cofactors of `x` |
| `ddCount(x, rank, counts)` | a `Component` that assumes nothing, as for `whole` and `product`. No hidden variable of `x` is shown |

The prover writes the new diagram down, and a list of steps. A step of `ddAnd` is `[a, b, v, r, lo, hi]`: node `r` of the new diagram
stands for node `a` of `x` and node `b` of `y`. With `v == 0`, one of them decides it, and `r` is 0 or 1. Else `lo` and `hi` are
earlier steps, for what `a`, `b` and `r` become once `v` is false or true: the node below, if the node tests `v`, and else the node
itself. The last step is for the two roots. A prover has one step for each pair of nodes that it computed, so a certificate is as long
as the prover's work, and the new diagram can be reduced. A step of `ddCofactor` is `[a, r, lo, hi]`.

Only `ddCount` needs an order of the variables: `rank` has a number for each, which grows along each edge. Then the two nodes below a
node do not depend on its variable, and `2 * counts[i] == counts[lo] + counts[hi]`, where `counts[1]` is 2 to the number of shown
variables of `x`. See `docs/ganak-emission-diagrams.md`.

### The library `horn`

It imports `diagrams`, for projected counts where the hidden variables are gates that clauses force one way (the polarity route of
Ganak). It is proven: `check-horn` says `PROVEN`.

    import diagrams
    record Fact(both, a, b, v, r, lo, hi)
    record Part(vars, clauseSet, bad)
    record Nodes(pieces, starts, size, rounds)
    record Facts(pieces, starts, size, rounds)
    record Horn(F, show, opt, lit, gates, forcing, order, place, fix, out, known, func, up, nodes, facts, parts)
      invariant wellFormed(F) and .. and gatesOk(..) and forcingOk(..) and nodesOk(..) and factsOk(..) and gateShaped(..) and horned(..)

A gate `y` has a forced literal `lit[y]`, `y` or `-y`; `gates` is their set, and no gate is shown. `forcing[y]` are the clauses that
force `y`: they have `lit[y]` and no forced literal of another gate. `order` has the gates, each after those that its clauses read.
For a way to set the variables that are no gates, the least assignment goes through the gates in this order and makes `lit[y]` true
exactly if a clause of `forcing[y]` has all other literals false. All else that a `Horn` says is about this assignment:

- `func[y]`: a node that is true where `lit[y]` is true in the least assignment; `up[y]`: an upper function, true where `lit[y]` is
  true in a model.
- a part: the clauses of `clauseSet`, with a node `bad`. No model makes `bad` true, and where it is false, the clauses are true in the
  least assignment.
- `out`: a node that no model makes true. All but what is said about models is only said where `out` is false. `fix` has the
  literals of shown variables that are true there.

All diagrams are nodes of one list, with node 0 false and node 1 true, and all that is known about `and` and `or` of two nodes is one
list of facts. A fact is a step of `ddAnd`, with `both` for `and`: node `r` is the `and` or the `or` of `a` and `b`, in any order. The
two lists are kept in pieces, one for each line that adds to them, so that a line does not copy the list; `starts` and `rounds`
find the piece of a place by halving.

| Function | Result |
|---|---|
| `hornStart(D, show, opt, lit, gates, forcing, order, place)` | the gates and their forcing clauses; the nodes 0 and 1, and part 0 without clauses |
| `hornGrow(h, more)` | more nodes, at the end |
| `hornFacts(h, more)` | more facts, at the end |
| `hornPart(h, p)` | one more part, the same as part `p` |
| `hornForce(h, y, atoms, ws, ors)` | `func[y]`: the `or` of the bodies of the clauses that force `y` |
| `hornForcing(h, y, j, p)` | clause `forcing[y][j]` joins part `p` |
| `hornCovered(h, i, t, hits, p)` | clause `i` joins part `p`: its literal at `t` is the other literal of a gate, and each clause that forces the gate has the negation of another of its literals |
| `hornTrue(h, i, t, p, x, w)` | clause `i` joins part `p`: its literal at `t` is true where the part is not bad |
| `hornClause(h, i, atoms, ws, p, x, w)` | clause `i` joins part `p`, which is now bad where node `x` is true as well |
| `hornUpper(h, y, i, atoms, ws, z, w)` | a smaller upper function for `y`, from clause `i`, which has its other literal |
| `hornWiden(h, y, z, w)` | a larger upper function for `y`: node `z` |
| `hornExclude(h, p, w)` | `out` is now true where part `p` is bad as well |
| `hornFix(h, l, x, w)` | the literal `l` of a shown variable is true where `out` is false |
| `hornJoin(h, p, q, w)` | part `q` joins part `p`, and is empty afterwards |
| `hornRelation(h, p, vs, r, w)` | a `Relation` of `diagrams`: node `r` is true where part `p` is not bad and `out` is false. The gates are its hidden variables, and its nodes are the whole list of nodes |

The arguments `w` and `ws` name facts; the comments in `horn.lib` say which. So the count of the formula is the number of ways to set
the shown variables where `out` and all bad nodes are false, and `ddCount` counts the relation of the part that is left once all are
joined.

Some lines take time in the size of the formula or of a list, not only in their own length: a clause that joins a part sets its bit
in `clauseSet`, a number with one bit for each clause, and its variables in `vars`; a line that changes `func`, `up`, `fix` or
`parts` copies that list; and `hornRelation` copies the whole list of nodes into the `Relation`.

The proof is in `theories/Horn/Proof/`. `Facts.lean` shows that each fact is true under every assignment, by induction on its number,
with the rule of `ddAnd` for the step at `v`. `Math.lean` has the least assignment: it is the given one on the variables that are no
gates; `lit[y]` is true in it exactly if a clause of `forcing[y]` has all other literals false, by induction along `order`; and in a
model, `lit[y]` is true where it is true in the least assignment. `Sides.lean` has what the three nodes of a clause mean: its body,
`lo` and `up`. `Ok.lean` says what the invariant is, `Pieces.lean` and `More.lean` what the lists in pieces hold, `Meaning.lean`,
`Rows.lean` and `Sem.lean` that the helper functions compute it, and `Keeps.lean`, `Parts.lean`, `Force.lean` and `Relation.lean` that
each function keeps it. For `hornRelation`, the least assignment is the value of the hidden variables that `Relation` asks for.
See `docs/ganak-emission-horn.md`.

### The library `layers`

It imports `horn`, and counts some parts of a Horn together, layer by layer through the shown variables, without a diagram for all of
them. It is proven: `check-layers` says `PROVEN`.

    import horn
    record Chunk(level, states, counts)
    record Sweep(F, show, opt, vars, clauseSet, nodes, order, rank, chunks, done)
      invariant .. and ranked(..) and chunksOk(..) and extendableCount(..) <= done + pending(..) <= settledCount(..)

A state is a list of nodes that are neither 0 nor 1. A `Chunk` has some states of one layer, with a number for each: in so many ways
the variables `order[0 .. level - 1]` lead to the state. At the variable of a layer, a state becomes two, with its nodes once the
variable is false and once it is true: node 0 leaves the state, and a state with node 1 is dead. `done` is the sum of the numbers of
the states that reached the end without a node. `pending` is what is still to come: for each state, its number times the ways to set
the later variables so that all its nodes are false.

| Function | Result |
|---|---|
| `sweepStart(h, ps, vs, order, rank)` | one chunk with one state: `out` and the bad nodes of the parts `ps`. `order` has the shown variables in the order of the diagrams, `rank[v]` is the place of `v` in it, and `vs` are more variables that the count takes in. No gate is shown |
| `sweepStep(s, m, succ)` | the last chunk goes to the next layer, which has `m` states. `succ` has a number for each state and side whose next state is not dead: 0 if the state is new, and gets the next free place, else its place + 1. Two states at one place must have the same nodes |
| `sweepSplit(s, at)` | the last chunk becomes two: its states from `at` on, and, as the new last chunk, those before |
| `sweepEnd(s)` | the last chunk is at the end: the numbers of its states without nodes go to `done` |
| `sweepCount(s)` | the `Component` of the parts with the count `done`, once no chunk is left; then `whole` as for any other count |

`sweepStart` checks with `ranked` that each node tests a shown variable of the parts, and that the nodes below it test later
ones; this goes through all nodes of the Horn.

The proof is in `theories/Layers/Proof/`. `Math.lean` has a state as mathematics: under one assignment, a state is alive exactly if
its next state, for the value of the variable of the layer, is not dead and alive; and the ways from a state at a layer are the sum
of the ways from its two next states that are not dead, since `ranked` puts each node before those below it and `chunksOk` keeps the
nodes of a chunk at or after its level. At the end, a state has one way if it has no node. `Meaning.lean` has what the helper
functions compute, `Ok.lean` the invariant of `Sweep`, and `Start.lean` and `Step.lean` that each function keeps it: `sweepStep`
keeps `done + pending`, because each state and side that is not dead adds its number to exactly one place of the next layer, which has
the same state; `sweepSplit` and `sweepEnd` keep it as well. At `sweepStart`, `pending` of the one state is the number of ways to set
the shown variables where `out` and all bad nodes are false, which `horned` puts between the two bounds of a `Component`. See
`docs/ganak-emission-horn.md`.

## 14. The library `cover`

It is for projected counts without a search over the shown variables. It imports `arjun`. It is proven: `check-cover` says `PROVEN`. The proof is in `theories/Cover/Proof/`: `Math.lean` has what a blocked
clause and a witness cover are as mathematics, and why the count is `2^shown`, or that minus the cube; `Ok.lean` the data of the
library; and `Admitted.lean` that the loops of `hideBlocked` and `covered` check exactly this.

| Function | Result |
|---|---|
| `hideBlocked(X, P, drops)` | `Reduced(P, Q, 0)`: `Q` is `P` without clauses that are blocked on a hidden variable, one after the other |
| `covered(D, show, opt, some, reject, at, witnesses, U, why, e)` | the `Component` of the whole formula, with the number `2^shown`, or that minus the cube `reject` |

A drop is `[clause, place, others]`: the literal at `place` is the pivot. `others` has `[clause, place]` for each clause that is still there
and has the negated pivot: its literal at `place` is another one that is negated in the dropped clause. `X` is the `Index` of the formula,
which says which clauses have the negated pivot.

For `covered`, `witnesses` are ways to set hidden variables. The claim is that for each way to set the shown variables, outside of the
cube, one witness gives a model. The prover shows it with a second formula, the question, over the variables of `F` and one more for each
witness `j` and clause `c`: "`j` leaves `c` false". `why` says for each clause of the question why it may be there:

| Kind | Clause of the question | Condition |
|---|---|---|
| 0 | the negation of `reject` | `some` |
| 1 | the variables of witness `j`, for all clauses | |
| 2 | not the variable of `j` and `c` | a literal of `c` is true in witness `j` |
| 3 | not the variable of `j` and `c`, or not `l` | `l` is a literal of `c`, of a shown variable |

`U` is the question with what was learnt from it, as for any formula, and its clause `e` is empty: the question has no answer. Clause `at`
of `D` is the negation of `reject`, so no model is in the cube. See `docs/ganak-emission-cover.md`.

### The library `cubes`

It imports `cover`, and adds one function. It is proven: `check-cubes` says `PROVEN`, and the proof is in `theories/Cubes/Proof/`,
with the same three files.

| Function | Gives |
|---|---|
| `cubes(Q, P, families, U, e)` | `AtMost(Q, P)`: the count of `Q` is at most that of `P` |

`Q` and `P` have the same number of variables and the same shown variables. A `Witness(cube, lits)` is for the ways to set the shown
variables that make the literals of `cube` true: with the hidden literals `lits`, and those of the `base` of its `Family(base,
places, witnesses)`, each clause of `P` has a true literal. `places` names, for each clause, a literal of the base in it, or is
negative; the clauses with a place are looked at once for the family, the others once for each witness. `U` is a formula with what
was learnt from it: the clauses of `Q`, then the negation of each cube, and its clause `e` is empty. So each model of `Q` is in a
cube, and the witness of that cube makes it a model of `P` with the same shown variables.

With `follows` for the other direction and `reduce`, the counts are the same. See `docs/ganak-emission-cover.md`.

## 15. The library `ganak`

    import tables
    import diagrams
    import cover
    import cubes
    import layers

It has no function of its own. A certificate that names it can use all of the above: Arjun's part, the search, tables, diagrams,
covers and cubes, and the gates of `horn` counted by `layers`, also for different parts of one formula, which `product` puts together (`examples/ganak.cert`). `arjun` and `components` are
imported by several of them and read once. It is proven: `check-ganak` says `PROVEN`.

The proof in `theories/Ganak/Proof/Admitted.lean` derives function positions from the lengths of the imported libraries.
The functions of `tables` keep their numbers. The new functions of `diagrams` follow them, then those of `cover` and `cubes`,
then those of `horn` and `layers`. The proof for `cubes` already includes `cover`, and that for `layers` includes `horn`. Lean checks each mapping with `Library.imports`, including calls and references
to invariants. The `Imports.append` theorem in `ProofKit/Import.lean` then extends the proof to each group of new functions.

Weights are not in it. See `docs/ganak-emission.md` for what a weighted `ganak.lib` needs.

## 16. The library `sat`

It says whether there is a model, for the results of SAT solvers. It is proven.

    import cnf
    record Answer(sat, model)
    record Solved(formula, answer)
      invariant wellFormed(formula) and correct(formula, answer)
    record Derivation(F, G)
      invariant wellFormed(F) and wellFormed(G) and (count(F) == 0 or 0 < count(G))
    answer Solved

| Function | Result |
|---|---|
| `sat(F, model)` | `F` has this model. Variables that do not matter can be left out |
| `start(F)` | `F` and `F` |
| `derive(s, nvars, steps)` | `s` with `G` after these steps, over the variables up to `nvars` |
| `unsat(s, i)` | clause `i` of `G` is empty, so `F` has no model |

A step is `[drop, clause, pivot, hints]`, as in LRAT. The clauses `drop` go, and `clause` comes, with the next number. Numbers start at 0
and are never used again. Hints are clauses for unit propagation, in this order.

| `pivot` | Condition |
|---|---|
| 0 (RUP) | `clause` follows, over `hints[0]` |
| a literal of `clause` (RAT) | each resolvent of it on `pivot` follows, the `i`-th one over `hints[i]`. Clauses with both `pivot` and its negation do not count |

RAT can define new variables. It keeps whether there is a model, not the number of models, so `sat` does not help with counting.

`tools/from_sat.py` makes certificates from the model that a solver prints, or from a text LRAT proof.

## 17. The library `weights`

It is for weighted counts, also projected ones, with rational or complex weights. It is proven (`CountsWeighted`).

    import components

A number is a record `Num(re, im, den)`, for `(re + im i) / den`. A rational has `im = 0`. There is one format for both, so there is one
library and one proof. `numAdd` and `numMul` do not reduce. `numEqual` compares by cross-multiplication, so a certificate can give a
number in lowest terms wherever one is taken from it (`wsame`, `renumber`, `scale`). No function gives a number with `den <= 0`, and
those that take one from the certificate check `0 < den`.

| Record | Fields | Invariant |
|---|---|---|
| `WProblem` | `formula`, `show`, `weights` | none. This is the input |
| `Weighted` | `problem`, `n` | the formula is well formed, there is a pair of weights with `den > 0` for each variable, and `n` equals `weightedCount(problem)`. This is the answer |
| `WComponent` | `F`, `show`, `weights`, `vars`, `assumedFalse`, `clauseSet`, `x` | `between(..)`: see below |

`weightedCount` is the meaning: it goes through all assignments and adds the weights of those ways to set the shown variables that are
part of a model. The weight of a way is the product of the weights of its literals (`weightOf`).

A `Component` of `components.lib` has two bounds for its count. Weights are not ordered, so a `WComponent` has a set instead: `x` is the
sum of the weights of a set of ways to set the shown variables of `vars`. The set has all ways that can be part of a model of `F` in which the literals of
`assumedFalse` are false, and only ways that make the clauses of `clauseSet` true with the variables of `vars`. `between` looks for such a set
among all sets of rows. At the root, these two are the same set, so `x` is the weighted count.

| Function | Gives | If |
|---|---|---|
| `wempty(D, show, weights)` | the component without variables, with 1 | the weights are well formed |
| `wproduct(x, y)` | both together, with the product | they have no common variable, and the same formula, `show` and weights |
| `wimply(D, X, p, assumedFalse, b)` | `p` with the literals and free variables of the branch `b`, times `factor` | as `imply` of `components.lib`, where `opt` is `show` |
| `wsplit(D, X, p, q, s)` | the sum of both sides of a decision, each times its `factor` | as `split` of `components.lib`, and the decision is on a shown variable |
| `wsame(p, x)` | `p` with its number written as `x` | `x` is the same number, and `0 < x.den` |
| `wwhole(p, P)` | the answer for `P` | `p` has all variables, assumes nothing, and makes all clauses true but tautologies |
| `wunsat(D, i, P)` | the answer 0 | clause `i` of `D` is empty |
| `renumber(c, n)` | the answer written as `n` | `n` is the same number, and `0 < n.den` |
| `scale(c, v, f, pair)` | the answer for the problem where both weights of `v` are `pair`, times `f` | `v` is shown, and `pair` is the old pair times `f` |

`start`, `learn`, `index`, and the records `Branch` and `Split`, are those of `components.lib`. `factor` of a branch is the product of the
weights of its literals and, for each free variable, of the sum of its two weights; hidden variables count as 1. The literals under `chosen`
have to be hidden.

Different from `components.lib`: the search may only decide shown variables (there is no `opt`), and a certificate starts from the
formula of the input. `warjun.lib` (section 18) has what is needed around that.

With `--invariants`, evaluating `between` takes `2^(2^n)` steps. Use that option only for a few variables.

## 18. The library `warjun`

It is for what a weighted count needs around the search of `weights`: parts that were counted without weights, other shown
variables, and what Arjun does to a weighted problem. It is proven (`CountsWeighted`). See [docs/weighted-projected.md](docs/weighted-projected.md).

    import weights
    import arjun
    answer Weighted

It has no record of its own. Each function that gives a `Weighted` takes the answer for the problem after a step, and gives the answer
for the problem before it. So a certificate has these lines after the search, in the opposite order, and the last one is for the input.

| Function | Gives | If |
|---|---|---|
| `wany(c, e)` | the `Component` `c` as a `WComponent` with the shown variables and the weights of `e`, with 0 if its number is 0, and 1 otherwise | `c` and `e` have the same formula, and `c.n == 0` or `c` has no variable of `e.show`. The `show` and `opt` of `c` itself do not matter |
| `wreproject(d, c, show)` | the answer for the problem with `show` | `d` says that the smaller of the two sets of shown variables determines the larger, and the variables that only the larger one has have the weights 1 and 1 |
| `wunit(D, i, c, v, side, pair)` | the answer for the problem where `v` has the weights `pair`, times the weight of the literal | clause `i` of `D` is `[v]` (`side` 0) or `[-v]` (`side` 1), `v` is shown, and in `c` this literal has the weight 1 |
| `wequal(D, i, j, c, x, y, flip, px, py)` | the answer for the problem where `x` and `y` have the weights `px` and `py` | clauses `i` and `j` of `D` are `[-x, y]` and `[x, -y]` (`flip` 0) or `[-x, -y]` and `[x, y]` (`flip` 1), both are shown, and in `c`, `x` has 1 and 1 and each literal of `y` has its weight of `py` times that of the literal of `x` that is true with it |
| `wfree(c, v, show)` | the answer for the problem with `show`, times the sum of both weights of `v` | `v` is in no clause, and `show` is the shown variables of `c`, and `v` |
| `wunits(P, lits)` | `P` with a unit clause `[-l]` for each literal `l` of `lits`, after its own clauses. Says nothing about its count | |
| `wzero(c, P, lits)` | the answer for `P`, with the number of `c` | `c` is the answer for `wunits(P, lits)`, and each literal of `lits` has a shown variable and the weight 0 |
| `unweighted(P)` | `Problem(P.formula, P.show)`. Says nothing about its count | |
| `wover(F, show, P)` | `WProblem(F, show, P.weights)`. Says nothing about its count | |
| `keep(D, ids)` | the `Implied` of `D.F` with the clauses `D.clauses[ids[i]]`, in this order | |
| `wmove(r, E, c, P)` | the answer for `P`, with the number of `c` | `r` is a `Reduced` from `unweighted(P)` to `Q` with `k` 0, `E.F` is the formula of `P` and `Q` has the clauses of `E`, the variables of `P` and its shown variables, and `c` is the answer for `Q` with the weights of `P` |

`D` is an `Implied`, so the clauses of a unit or of two equal variables can be learnt ones. `d` comes from `determined` of `arjun.lib`.

A search can decide hidden variables in two ways. If the shown variables determine them, it counts the problem where they are shown
as well, and `wreproject` gives the count of the input. What is left of a component when all its shown variables are set can be
counted by `components.lib`, or by a library that ends in a `Component`, with any `show` and `opt`: `wany` takes only whether the
number is 0.

**Steps that change the clauses.** `arjun.lib` shows that the input `P` and Arjun's output `Q` have the same number of ways, with three
bounds in a circle (`follows`, `define`, `follows`, then `reduce`). For weights that is not enough: `[[1]]` and `[[-1]]` have one way each. But
the first `follows` also says that each model of `P` is one of `Q`. `keep` writes this down as an `Implied`, with the same arguments. So the
ways of `P` are among those of `Q`, and as there are as many, they are the same ways: with the same weights, both have the same weighted
count (`total_move`). Arjun's output has the variables and the shown variables of the input, so the weights of the input are those of the
output. A certificate has this form, as the draft of Ganak with `--unicert` writes it on a weighted input:

    1 := unweighted 0                  the input without weights, for the functions of arjun.lib
    ..                                 Arjun's lines: Q := pick D ids show, a := follows 1 D Q ids
    K := keep D ids                    the clauses of Q, as clauses that follow from the input
    ..                                 Arjun's lines: define, follows, r := reduce a b c
    W := wover (formula Q) decided 0   Q with the weights of the input, where all variables that the search decides are shown
    ..                                 the search of weights.lib: c := wwhole p W
    c := wreproject d c show           if it decides variables that the shown ones determine
    wmove r K c 0

`tools/warjun_cert.py` writes certificates for small CNFs, for the tests, without `wmove`.

## 19. The library `scaled`

`scaled.lib` imports `warjun.lib`, and is for an input with a factor: the reader gives `[P, F]`, with `P` the weighted problem and `F`
the factor of the line `c MUST MULTIPLY BY`. Its answer is `Scaled`, and the claim is `IsScaledCount` of `Meaning/Weighted.lean`: the
answer is `F` times the weighted count of `P`.

    record SProblem(problem: WProblem, factor: Num)
    record Scaled(problem: SProblem, n: Num)
      invariant .. and numEqual(n, numMul(problem.factor, weightedCount(problem.problem)))

| Function | Gives |
|---|---|
| `unscaled(S)` | `S.problem`, the weighted problem, without a claim: all lines of `warjun.lib` use it in place of the input |
| `scaled(c, S)` | `Scaled(S, S.factor · c.n)`, if `c` is the answer for `S.problem` |

The factor is not written by the prover: the answer has to be for the input, so the `S` of `scaled` is the input, address 0. A certificate
for one factor is one for every factor. Ganak writes, with `library scaled input`:

    P := unscaled 0
    ..                                 the certificate of warjun.lib, with P where it has 0
    scaled c 0

## 20. Not specified yet

SBVA, hashes of libraries, limits on time and memory.
