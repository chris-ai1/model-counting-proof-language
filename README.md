# Certificates with libraries: a prototype

[SPEC.md](SPEC.md) is the specification of the language, the certificates and the libraries.

`./run.sh` builds everything, which checks the proofs, and runs the examples. It needs Lean 4.37.0 (`elan` gets it).

    .lake/build/bin/check examples/five.cert examples/five.input

The certificate is read, checked and forgotten line by line. `-` reads it from the standard input.

| Part | Where | Who relies on it |
|---|---|---|
| Library: definitions, records with invariants, functions, as text | `libraries/*.lib` | the evaluator |
| Proof: every function keeps the invariants | `Count`, `Clauses`, `Parts`, `Arjun`, one for each library | nobody, Lean checks it; any other proof of `Admitted` will do |
| Certificate: names a library, then commands | `examples/*.cert` | nobody, it can only be refused |

## Libraries

- `count.lib` defines what a count is (`define count`), and `Counted`: a formula and a number, with the
  `invariant n == count(formula)`. `empty`, `free`, `forced`, `merge` and `permute` make new ones without counting.
- `clauses.lib` extends it with `Follows`: a formula and a clause that is true in all its models. `add` and `drop` use it
  to change the clauses of a counted formula. The proofs of `count.lib` are used again as they are.
- `parts.lib` counts components of the search over one fixed formula, without building new ones. `tools/from_ganak.py` makes
  certificates for it from the files that `ganak --compile --certify` writes.
- `arjun.lib` is for Arjun's simplification before the search. It extends `parts.lib`, whose proofs are used again as they are.
  `tools/from_arjun.py` makes certificates for it. `examples/hole.cert` is an attack on an earlier version, found by the proof.
- `broken.lib` has a mistake and no proof. `check` accepts 3 for a formula with 2 models: `ACCEPTED` alone says nothing about models.

`define` is for the meaning: certificates cannot call it. The evaluator never looks at an invariant. The Lean
proof shows, for each `fn`: if the invariants hold for the arguments, they hold for the result. A certificate can write data
down (`literal list(int) [2,0,1]`), but not of a type with an invariant.

## The core

A library is read into a small language, `Cert/Lang.lean`. That, and `Cert/Core.lean`, is all that a second checker
has to do again. They know nothing about variables, clauses or counts.
`Cert/Fast.lean` is a faster evaluator, with a proof that it gives the same.

- Data: integers, truth values, lists. A record is a list.
- Expressions: a constant, a variable, one of 13 operators, a call of an earlier function by its number.
- Statements: `x[i].. := e`, `require`, `if`, `for i < n:` with a number of rounds that is fixed at its start, one after the other,
  and nothing.
- Commands: write data down, call a function, delete an entry.

An index outside a list, or data of the wrong form, makes a function refuse, except that `x[len(x)] := e` appends. There is no
recursion, so everything ends. Field names, `<=`, `-`, and types of local variables exist only in the parser;
`x := push(x, e)` is read as `x[len(x)] := e`. Both change the list in place.

## Checker and proofs

Running a certificate and proving a library are independent:

| Command | Needs | Says |
|---|---|---|
| `lake build check` | no library, no proof | `ACCEPTED n`: the library's functions, as they are in `libraries/`, lead to the answer `n` |
| `lake build Arjun` | the proof of `arjun.lib` and of what it extends, no checker | whatever is accepted for this library is right (`Arjun.lean`) |
| `lake build check-arjun` | both | `PROVEN n`: `n` is the count of the input |

`check-arjun` has the library built in, reads no `libraries/`, and prints `PROVEN` only with a Lean proof for this input and answer.
It compares the library that it runs with the proven one. With `check` and `lake build Arjun` alone, it is up to you that both used the same files.

To add a library `foo`, without a change to the checker:

1. Write `libraries/foo.lib`. `check` runs its certificates at once.
2. Prove it: `Foo.lean` ends with `certified : CountsModels foo.lib ..`, like `Arjun.lean`, and lists the axioms. Its other files are in `Foo/`.
   They import another library's proof only if `foo.lib` extends it.
3. For `check-foo`, write `Foo/Check.lean` like `Arjun/Check.lean`.
4. Add a block for it to `lakefile.toml`.

## What is trusted

For `PROVEN`: Lean and its compiler, the reading of the input, and the printing of the answer. And one statement has to be
read, `IsCount` in `Cert/Claim.lean`: the input is a CNF, and the answer is its number of models. It uses the CNFs of `Cert/Model.lean`,
and says how they are written (`Formula.value` or `Formula.signed`, see `certified` of the library). The libraries, their invariants, their parser and
`Admitted` are not trusted: they are steps of the proof.

## Not there yet

Inputs in DIMACS, projection and weights.
