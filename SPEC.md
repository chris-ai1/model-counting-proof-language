# Specification

A certificate shows that a CNF has a given number of models. It is a list of commands that use the functions of a
library. Lean proves once that these functions are right; after that, a certificate only has to be run.

The exact version of what follows is the code: `Cert/Lang.lean` (language), `Cert/Core.lean` (certificates),
`Cert/Parse.lean` (syntax).

## 1. Parts

| Part | Contains | Trusted? |
|---|---|---|
| Library | records, invariants, definitions, functions | only the definitions behind the invariant of the answer |
| Lean proof | every callable function keeps the invariants | no, Lean checks it |
| Certificate | commands that use one library | no |
| Input | the formula, as data | yes, it is the question |

Also trusted: Lean and its compiler, the parser, and the printing of the answer.

## 2. Core

### Values

    v ::= integer (unbounded) | true | false | [v, ..., v]

A record is the list of its fields.

### Expressions

    e   ::= constant | variable | op1 e | e op2 e | call f(e, ..., e)
    op1 ::= not | len
    op2 ::= add | mul | eq | lt | and | or | get | push | cat | fill

- `eq` compares any two values. All other operators refuse operands of the wrong form.
- `get` refuses an index outside the list.
- `fill(n, v)` is a list of `n` copies of `v`. It refuses `n < 0`.
- `and` and `or` always evaluate both sides, so a refusal on either side refuses.
- `f` is the number of a function. A function can only call those before it.

### Statements

    s ::= skip | s; s | x[e]...[e] := e | require e | if e then s else s | for i < e: s

- An assignment replaces the element at that path. If the last index is the length of the list, it appends. Any other
  index outside the list refuses.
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
                | define NAME(x: type, ...) -> type: block
                | fn NAME(x: type, ...) -> type: block
                | answer NAME
    type      ::= int | bool | list(type) | RECORD
    statement ::= x path := expr | require expr | return expr
                | if expr: block [else: block] | for i < expr: block
    path      ::= ([expr] | .field)*

- Certificates can call an `fn`. They cannot call a `define`, which only gives meaning.
- An invariant is an expression over the fields. The evaluator never runs it.
- `answer` names a record of two fields, the input and the answer. A library that extends another one takes it over.
- `return` appears once, as the last line of a function.

Operators, the loosest first:

    or
    and
    not
    ==  <  <=          (no chains)
    +  -  ++
    *
    x[e]  x.field

Atoms are numbers, `true`, `false`, variables, `(e)`, `[e, ...]`, `len(e)`, `push(list, e)`, `array(n, e)`,
`RECORD(e, ...)` and `function(e, ...)`.

Only the parser knows these:

- `a <= b` is `not (b < a)`, and `a - b` is `a + (-1) * b`.
- `x.field` is an index.
- `x := push(x, e)` appends in place, as `x[len(x)] := e`.
- Expressions are checked for their types, and a variable keeps one type.

## 4. Certificate files

    library NAME
    ADDRESS := literal TYPE VALUE
    ADDRESS := FUNCTION ADDRESS ...
    delete ADDRESS ...
    finish ADDRESS

- Addresses are 0, 1, 2, ... in this order, and are never used again.
- `literal`: the value must have the form of the type. A record with an invariant is refused.
- Call: it must be an `fn`, and the type of each argument must be exactly that of the parameter.
- `delete`: the entry must still exist.
- `finish` is the last line. The entry must have the type of the answer, and its first field must equal the input. Its second
  field is the answer.

The input is a file with one value.

## 5. What has to be proven

For every `fn` of a library (`Library.Admitted`):

> If all arguments are valid and the function returns a value, that value is valid.

`check_sound` shows, for all libraries, that an accepted pair of input and answer is then valid for the type of the answer.

For `count` and `clauses`, `Cert/Proven.lean` also says it without the library:

> If a certificate is accepted, the input is a CNF whose variables are all in scope, and the answer is its number of models.

## 6. Results

| Output | Meaning |
|---|---|
| `PROVEN n` | accepted, and the library equals one with a proof |
| `UNPROVEN n` | accepted with `--unproven`, but the library has no proof |
| `REJECTED ...` | anything else |

## 7. The library `count`

    record Lit(var: int, positive: bool)
    record Formula(size: int, clauses: list(list(Lit)))      # variables 0 .. size-1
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
    finish 4

The input is `[2, [[[1, true], [0, true]]]]`.

## 10. Open problem: whole formulas in every step

An entry contains its whole formula, and no function can change an entry. So the cost of a step depends on the size of the
formula, not on the size of the change:

- `add` compares all clauses with the premises, and copies the list of clauses to append one.
- `drop` builds the list with the clause, and compares all clauses.
- `merge` and `permute` touch every clause. In a long chain of splits, a clause is copied again at each level.
- The premises of a `Follows` are written into the certificate as a literal, once for each different formula. With `n`
  clauses and `k` different formulas, that alone has size `n * k`.

Measured with 1000 pairs of `add` and `drop` on formulas of unit clauses:

| Clauses | Time per step |
|---|---|
| 1000 | 0.09 ms |
| 2000 | 0.16 ms |
| 4000 | 0.32 ms |

Ideas, none decided:

- A function consumes its argument, and changes it in place. This removes the copies.
- `Follows` refers to a formula instead of containing it. This removes the comparisons and the literals.

## 11. Not specified yet

DIMACS input, projection, weights, hashes of libraries, limits on time and memory.
