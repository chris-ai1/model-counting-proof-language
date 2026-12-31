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

    library   ::= [extends NAME] item*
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
- `answer` names a record of two fields, the input and the answer. A library that extends another one takes it over. A base for others needs none.
- `return` appears once, as the last line of a function.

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

The input is a file with one value.

## 5. What has to be proven

For every function of a library that returns a type with an invariant, also inside a list or a field (`Library.Admitted`):

> If all arguments are valid and the function returns a value, that value is valid.

`check_sound` shows, for all libraries, that an accepted pair of input and answer is then valid for the type of the answer.

`Meaning/Claim.lean` says without the library what an answer means. Each library has a proof of one of the two claims
(`certified` in `theories/*/Theorem.lean`). If a certificate is accepted, the input is a CNF whose variables are all in scope, and:

| Claim | Libraries | The answer |
|---|---|---|
| `CountsModels` | `count`, `clauses`, `components`, `arjun` | is its number of models |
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

    extends count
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

`cnf` is the base of `components`, `arjun` and `sat`. It defines `Formula(nvars, clauses)`, `wellFormed`, `holds`, `count` and
`entails(F, clauses)`, and has no `answer`. So no certificate can name it.

`count` builds formulas, so each step costs as much as the whole formula. `components` keeps the formula `F` fixed, and makes statements
about components of the search. A literal is `v` or `-v` for the variables 1, 2, .., and sets of variables or clauses are integers
with one bit for each element:

    record Implied(F, clauses)                    # clauses that are true in all models of F
    record Component(F, vars, assumedFalse, clauseSet, n)
      invariant extendableCount(F, vars, assumedFalse) <= n and n <= settledCount(F, vars, clauseSet)

- `extendableCount`: in how many ways `vars` can be set in models of `F` where all literals of `assumedFalse` are false.
- `settledCount`: how many ways to set `vars` make the clauses in `clauseSet` true on their own.

If `vars` are all variables, `assumedFalse` is empty and `clauseSet` has all clauses, both are the count of `F`.

| Function | Result |
|---|---|
| `start(F)`, `learn(D, steps)` | clauses, each by unit propagation over the given earlier ones, as in LRAT |
| `index(D)` | for each literal, the set of clauses with it |
| `empty(D)` | the component without variables, `n = 1` |
| `product(x, y)` | two components without a common variable: `x.n * y.n` |
| `split(D, X, p, q, s)` | a decision: the sum of both sides. Given clauses lead to the literals of each side by unit propagation |
| `imply(D, X, p, assumedFalse, b)` | the same with one side |
| `whole(p)`, `unsat(D, i)` | the count of `F`; 0 if clause `i` is empty |

`tools/from_ganak.py` makes such certificates from the circuit and the proof that `ganak --arjun 0 --compile C --uncompressed --certify P`
writes. `check --invariants` also evaluates the invariant of each entry. That is only for tests on very small formulas.

A long list of steps can be cut into several calls of `learn`; the clauses keep their numbers.

Open: sets of clauses take one bit for each clause of `F`, which is slow above about 100,000 clauses.

## 11. The library `arjun`

It is for what Arjun does before the search, for plain counting. It is proven.

    extends components
    record Reduced(F, G, factor)
      invariant wellFormed(F) and wellFormed(G) and count(F) == factor * count(G)

| Function | Result |
|---|---|
| `reduce(F, maxVar, rounds, renaming)` | `F` after the steps below, with new names for the variables |
| `chain(r, s)` | one after the other |
| `result(r)` | `G`, to count it with the functions of `components` |
| `back(r, c)` | the count of `F`, from that of `G` |

Each round of `reduce` has four kinds of steps, in this order:

| Step | Condition | Count |
|---|---|---|
| new variable | it is the AND of given literals | same |
| add or drop a clause | it follows from the others by unit propagation over the hints | same |
| remove variable `x` | the others define `x`, all clauses with it are given, and the clauses left contain all resolvents on `x` | same |
| remove a free variable | it is in no clause | * 2 |

The others define `x` if its clauses contradict each other once `x` and `not x` are both taken to be false. This needs no second copy
of the formula, and no independent set: Arjun only removes variables that those still there define.

`tools/arjun_stages.cpp` runs Arjun as Ganak does and prints the result, `tools/from_arjun.py` makes the certificate from it. It does not
use a log of Arjun: it derives Arjun's clauses, with CaDiCaL where unit propagation is not enough, then removes the variables.

It cuts a long reduction into several calls of `reduce`, joined by `chain`, so that lines stay near 1 MB, unless the formula or a single step is longer.

## 12. The library `sat`

It says whether there is a model, for the results of SAT solvers. It is proven.

    extends cnf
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

DIMACS input, other preprocessing, projection, weights, hashes of libraries, limits on time and memory.
