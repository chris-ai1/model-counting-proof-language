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
- An invariant is an expression over the fields. The evaluator never runs it.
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

    library NAME
    ADDRESS := literal TYPE VALUE
    ADDRESS := FUNCTION ADDRESS ...
    delete ADDRESS ...

- Addresses are 0, 1, 2, ... in this order, and are never used again.
- `literal`: the value must have the form of the type. A record with an invariant is refused.
- Call: the type of each argument must be exactly that of the parameter. If the type of the result has no invariant inside, the result must
  have the form of that type, as for `literal`.
- `delete`: the entry must still exist.
- Each command is one line. A checker reads one line at a time, so long data is best cut into several entries.
- At the end of the file, the last entry must be there, and have the type of the answer. Its first field must equal the input. Its
  second field is the answer.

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
- A file is weighted if it has a line `c p weight`, or a line `c t wmc`, `c t pwmc` or `c t wpmc`. Otherwise the value is as above, without `weights`.
- More errors: a weight for a variable that is not shown (Ganak ignores these; here the file has to say what it means), two weights for one
  literal, a denominator 0, weights together with `c t mc` or `c t pmc`, two lines `c t` that differ, and `c MUST MULTIPLY BY`.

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
| `CountsProjected` | `components`, `arjun` | is the number of ways to set the shown variables that are part of a model. The input is the CNF with a list of these |
| `CountsWeighted` | `weights` | is `[re, im, den]`, and `(re + im i) / den` is the weighted count: the sum, over the ways to set the shown variables that are part of a model, of the product of the weights of the literals that are true. The input is the CNF with the shown variables and a pair of weights for each variable. See `Meaning/Weighted.lean` |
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
    1 := literal bool true
    2 := forced 0 1        # x0 is true: 1 model
    3 := free 0            # x0 is free: 2 models
    4 := merge 2 3         # split on x1: 3 models

The input is `[2, [[[1, true], [0, true]]]]`.

## 10. The libraries `cnf` and `components`

`cnf` is the base of `components`, `arjun`, `simplify` and `sat`. It defines `Formula(nvars, clauses)`, `wellFormed`, `holds`, `count` and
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
| `index(D)` | for each literal, the set of clauses with it |
| `empty(D, show, opt)` | the component without variables, `n = 1` |
| `product(x, y)` | two components without a common variable: `x.n * y.n` |
| `split(D, X, p, q, s)` | a decision: the sum of both sides. Given clauses lead to the literals of each side by unit propagation |
| `imply(D, X, p, assumedFalse, b)` | the same with one side |
| `same(F, set)` | a set determines itself, for `opt = show` |
| `whole(p, d, P)`, `unsat(D, i, P)` | the count of `P`; 0 if clause `i` is empty |

A side can also set hidden variables that nothing forces (`chosen`): it is enough that there is one way.

`check --invariants` also evaluates the invariant of each entry. That is only for tests on very small formulas.
A long list of steps can be cut into several calls of `learn`; the clauses keep their numbers.

Open: sets of clauses take one bit for each clause of `F`, which is slow above about 100,000 clauses.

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

## 12. The library `sat`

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

## 13. Not specified yet

SBVA, hashes of libraries, limits on time and memory.

## 14. The library `weights`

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

Different from `components.lib`: the search may only decide shown variables (there is no `opt`), and there is no weighted version of the steps of
Arjun yet, so a certificate starts from the formula of the input.

Open: `between` is the meaning and is never run by the checker, but with `--invariants` it takes `2^(2^n)` steps, so that is for a few variables only.
