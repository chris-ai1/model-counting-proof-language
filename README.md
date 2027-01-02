# Certificates with libraries: a prototype

[SPEC.md](SPEC.md) is the specification of the language, the certificates and the libraries.

`tests/run.sh` builds everything, which checks the proofs, and runs the examples. It needs Lean 4.37.0 (`elan` gets it).

    .lake/build/bin/check examples/five.cert examples/five.input

Random tests, after `tests/run.sh`; each file says at its top what it takes:

    mkdir -p /tmp/r && python3 tests/random/gen_tables.py 1 300 /tmp/r ok .lake/build/bin/check-tables
    python3 tests/random/mut.py 1 300 /tmp/r gen_tables .lake/build/bin/check-tables
    python3 tests/random/gen_dd.py 1 300 /tmp/r .lake/build/bin/check-diagrams
    python3 tests/random/mut.py 1 300 /tmp/r gen_dd .lake/build/bin/check-diagrams
    python3 tests/random/gen_cover.py 1 300 /tmp/r .lake/build/bin/check-cover
    python3 tests/random/mut.py 1 300 /tmp/r gen_cover .lake/build/bin/check-cover
    python3 tests/random/gen_cubes.py 1 300 /tmp/r .lake/build/bin/check-cubes
    MAXN=5 python3 tests/random/gen_cubes.py 1 300 /tmp/r
    python3 tests/random/mut.py 1 300 /tmp/r gen_cubes .lake/build/bin/check-cubes
    python3 tests/random/gen_cover.py 1 300 /tmp/r .lake/build/bin/check-ganak ganak
    python3 tests/random/gen_cubes.py 1 300 /tmp/r .lake/build/bin/check-ganak ganak
    LIB=ganak python3 tests/random/mut.py 1 300 /tmp/r gen_dd .lake/build/bin/check-ganak
    python3 tests/random/gen_horn.py 1 300 /tmp/r .lake/build/bin/check-horn
    python3 tests/random/gen_layers.py 1 300 /tmp/r .lake/build/bin/check-layers
    LIB=ganak python3 tests/random/gen_layers.py 1 300 /tmp/r .lake/build/bin/check-ganak

The certificate is read, checked and forgotten line by line. `-` reads it from the standard input.
It can be compressed with `gzip` or `zstd`; that costs almost no time, and makes it 4 to 6 times smaller.
The input is a file with data, or a CNF in DIMACS (`examples/projected.cnf`).
Its first line, such as `library count`, names the library, and `check` finds that in `theories/Count/count.lib`. So a certificate can be anywhere.
Run `check` in this directory.

| Directory | Contains | Uses |
|---|---|---|
| `Checker/` | the language, and the program `check` | |
| `Meaning/` | what a CNF, its count, and an answer are | `Checker` |
| `ProofKit/` | what the proofs share, and the common part of the `check-LIBRARY` programs | both |
| `theories/Foo/` | `foo.lib`, its proof (`Theorem.lean`, `Proof/`), the program `check-foo` (`Check.lean`) | all of these, and the theories that it imports |
| `examples/` | certificates and their inputs | |
| `tests/` | `run.sh`, a wrong library, certificates that are refused | |
| `tests/random/` | random formulas with certificates that must give the count of brute force, and certificates with one change | |
| `tools/` | makes certificates from what SAT solvers write | |

| Part | Where | Who relies on it |
|---|---|---|
| Library: records with invariants, functions, as text | `theories/*/*.lib` | the evaluator |
| Proof: every function that returns a type with an invariant keeps it | `theories/*/Theorem.lean` and `Proof/` | nobody, Lean checks it; any other proof of `Admitted` will do |
| Certificate: names a library, then commands | `examples/*.cert` | nobody, it can only be refused |

## Libraries

- `count.lib` defines what a count is (`fn count`), and `Counted`: a formula and a number, with the
  `invariant n == count(formula)`. `empty`, `free`, `forced`, `merge` and `permute` make new ones without counting.
- `clauses.lib` imports it, and adds `Follows`: a formula and a clause that is true in all its models. `add` and `drop` use it
  to change the clauses of a counted formula. The proofs of `count.lib` are used again as they are.
- `cnf.lib` is the base of the next three: what a CNF in DIMACS literals, its models and its count are. It has no answer, so certificates cannot name it.
- `components.lib` counts components of the search over one fixed formula, without building new ones, also with a projection.
- `arjun.lib` is for what Arjun does before the search. It imports `components.lib`, whose proofs are used again as they are. So one
  certificate has both. Ganak writes it: `ganak --unicert F.cert F.cnf`, then `check-arjun F.cert F.cnf`. That also has the steps of
  CryptoMiniSat, which runs inside of Arjun.
- `weights.lib` imports `components.lib`, and has another answer: the weighted count. Each literal of a shown variable has a weight, a rational
  or complex number, written as three integers `[re, im, den]` for `(re + im i) / den`. Its functions are those of the search with weights
  (`wempty`, `wproduct`, `wimply`, `wsplit`, `wwhole`), and `scale` for a factor on both weights of a variable. See section 17 of [SPEC.md](SPEC.md).
- `warjun.lib` imports `weights.lib` and `arjun.lib`, for weighted counts with projection as Arjun and Ganak do them: units, equal and
  free shown variables with their weights, other shown variables, parts below the shown variables that are counted without weights,
  and Arjun's steps that change the clauses (`wmove`: the proof of `arjun.lib` for the same number of ways, with one more line that gives the same ways).
  See section 18 of [SPEC.md](SPEC.md) and [docs/weighted-projected.md](docs/weighted-projected.md).
- `scaled.lib` imports `warjun.lib`, for inputs with a line `c MUST MULTIPLY BY F 0`: the answer is `F` times the weighted count, with the `F`
  of the input (`unscaled`, `scaled`). See section 19 of [SPEC.md](SPEC.md).
- `simplify.lib` is `arjun.lib` with another answer: not a count, but a simpler problem, and by which power of 2 the counts differ. For Arjun on its
  own: `arjun --unicert F.cert F.cnf`, then `check-simplify F.cert F.cnf`.
- `tables.lib` imports `arjun.lib`, and adds counting by tables: `leaf`, `join`, `sumOut`, `anyOut` and `close`, for formulas of small width. The
  certificate says where each variable is in a table, so the checker never searches. `check-tables F.cert F.cnf`.
- `diagrams.lib` imports `components.lib`, and counts with decision diagrams: `ddClause`, `ddAnd`, `ddCofactor`, `ddExists` and `ddCount`. The
  certificate has the new diagram and one step for each pair of nodes that the prover computed. `check-diagrams F.cert F.cnf`.
- `cover.lib` imports `arjun.lib`, for projected counts without a search over the shown variables: `hideBlocked` takes out clauses that are blocked on a
  hidden variable, and `covered` is for a problem where all ways to set the shown variables, or all outside of one cube, are part of a model.
  `check-cover F.cert F.cnf`.
- `cubes.lib` imports `cover.lib`, and adds `cubes`: witnesses that are each for a cube of the shown variables, in families that
  share a part. The count is then at most that of the clauses that rule out what is in no cube. `check-cubes F.cert F.cnf`.
- `ganak.lib` imports `tables.lib`, `diagrams.lib`, `cover.lib`, `cubes.lib` and `layers.lib`, and adds nothing: one certificate can use all of
  them. Its proof is made of their proofs: `ProofKit/Import.lean` carries them over to the new numbers of the functions. `check-ganak F.cert F.cnf`.
- `horn.lib` imports `diagrams.lib`, for projected counts where the hidden variables are gates that clauses force one way (the polarity
  route of Ganak): the gates get their least values, as functions of the other variables given by decision diagrams, and all gates are
  taken out at once. All diagrams share one list of nodes and one list of facts about 'and' and 'or'. `check-horn F.cert F.cnf`.
  `layers.lib` imports `horn.lib` and counts the result layer by layer through the shown variables, without a diagram of the whole.
  `check-layers F.cert F.cnf`. See `docs/ganak-emission-horn.md`.
- `sat.lib` imports only `cnf.lib`, and has another answer: `[true, model]` or `[false, []]`, that is, satisfiable or not. It takes the steps of LRAT proofs. `tools/from_sat.py`
  makes certificates for it from the output of a SAT solver, such as CaDiCaL.
- `tests/Broken/broken.lib` has a mistake and no proof. `check` accepts 3 for a formula with 2 models: `ACCEPTED` alone says nothing about models.

A certificate can call any function. For results with invariants, the Lean proof shows that valid arguments give a valid result.
For plain results, the checker checks the data against the declared type. The optional `--invariants` flag also evaluates each new
record’s invariant, which can be expensive even for small formulas.

Calls can include data directly (`permute 6 [2,0,1]`) when the parameter type has no invariant. The optional `input` in the
library header makes the input file available at address 0.

    cnf ── components ── arjun ── simplify
     │       │            ├───── tables ──────┐
     │       │            └── cover ── cubes ─┼── ganak
     │       ├── diagrams ────────────────────┤
     │       │      └── horn ── layers ───────┘
     │       └── weights ── warjun ── scaled          (warjun also imports arjun)
     └──── sat
    count ── clauses                 small examples, with other literals

A library names those that it uses with `import`, any number of them. Each is read once, however many import it, and all share one set of
names: two records or functions with the same name are an error. What comes out is one list of functions; the core knows nothing about imports.

The proof of a library is used again wherever it is imported. For the import that comes first, the functions keep their numbers, and the proof
applies as it is. For the others, `ProofKit/Import.lean` shows that a function does the same, and keeps the invariants, at its new place:
`Imports lib big at` is checked by computing, and `Imports.admitted` then gives the proof for `big`. So a library that puts several others
together needs proofs only for its own functions.

## The core

A library is read into a small language, `Checker/Lang.lean`. That, and `Checker/Core.lean`, is all that a second checker
has to do again. They know nothing about variables, clauses or counts.
`Checker/Fast.lean` is a faster evaluator, with a proof that it gives the same.

The `check-LIBRARY` programs are 3 to 10 times faster than `check`: their library is compiled. `compile_library foo` (`ProofKit/Compile.lean`)
turns each function into Lean code, with a proof that it gives the same, which Lean checks. If the code meets data that it does not expect, or refuses,
the evaluator runs the function again. The bundled checkers use `compile_library foo strict` so the build fails if any function cannot
be compiled. Without `strict`, the build lists those functions and uses the evaluator for them.

- Data: integers, truth values, lists. A record is a list.
- Expressions: a constant, a variable, one of 13 operators, a call of an earlier function by its number.
- Statements: `x[i].. := e`, `require`, `if`, `for i < n:` with a number of rounds that is fixed at its start, one after the other,
  and nothing.
- Commands: write data down, call a function, delete an entry. The last entry is the answer.

An index outside a list, or data of the wrong form, makes a function refuse. There is no
recursion, so everything ends. Field names, `<=`, `-`, and types of local variables exist only in the parser.
The fast evaluator does `x[i] := e` and `x := push(x, e)` in place, without a copy of the list.

## Checker and proofs

Running a certificate and proving a library are independent:

| Command | Needs | Says |
|---|---|---|
| `lake build check` | no library, no proof | `ACCEPTED n`: the library's functions, as they are in `theories/`, lead to the answer `n` |
| `lake build Arjun` | the proof of `arjun.lib` and of what it imports, no checker | whatever is accepted for this library is right (`theories/Arjun/Theorem.lean`) |
| `lake build check-arjun` | both | `PROVEN n`: `n` is the count of the input. For `check-sat`: whether it has a model. For `check-simplify`: a simpler problem |

`check-arjun` has the library built in, reads no `.lib` file, and prints `PROVEN` only with a Lean proof for this input and answer.
It compares the library that it runs with the proven one. With `check` and `lake build Arjun` alone, it is up to you that both used the same files.

To add a library `foo`, without a change to the checker:

1. Write `theories/Foo/foo.lib`. `check` runs its certificates at once. For a library elsewhere: `--libraries DIR`, with `DIR/Foo/foo.lib`.
2. Prove it: `Theorem.lean` ends with `certified : CountsModels foo.lib ..` (or `CountsProjected`, `CountsWeighted`, `Simplifies`, `DecidesModels`, or a new claim), and lists the axioms. The steps are in `Proof/`. They import another library's proof only if `foo.lib` imports it. For imports after the first one, see `ProofKit/Import.lean`. Proofs name functions, never their numbers: `foo.f.pos` is the number of `f`, and `admitted_by` (`ProofKit/Admit.lean`) proves `foo.lib.Admitted` from one proof for each function by its name, so a proof stays the same when functions are added to an imported library.
3. For `check-foo`, write `Check.lean`, like that of `Arjun`. This also compiles the library; nothing has to be proven for it.
4. Add a block for it to `lakefile.toml`.

## What is trusted

For `PROVEN`: Lean and its compiler, the reading of the input, and the printing of the answer. And one statement has to be
read in `Meaning/Claim.lean`. `IsCount`: the input is a CNF, and the answer is its number of models. `IsProjectedCount`, for `components.lib` and
`arjun.lib`: the input also has a list of variables, and the answer is the number of ways to set these that are part of a model. `IsReduction`, for `simplify.lib`: the
answer is another problem and k, and the count is 2^k times as large. `IsDecided`, for `sat.lib`: the answer is a model, or that there is none.
`IsWeightedCount`, for `weights.lib`, is in `Meaning/Weighted.lean`: the input also has a pair of weights for each variable, and the answer is the sum,
over the ways to set the shown variables that are part of a model, of the product of the weights of their literals. `IsScaledCount`, for `scaled.lib`:
the input also has a factor, and the answer is the factor times that sum. They use the CNFs of `Meaning/Model.lean`,
and say how they are written (`Formula.value` or `Formula.signed`, see `certified` of the library). The libraries, their invariants, their parser and
`Admitted` are not trusted: they are steps of the proof.

## Not there yet

Ganak and Arjun do not write certificates for `warjun.lib` yet: there are drafts (meelgroup/ganak#214 for the search, meelgroup/arjun#70 for
Arjun's steps, which end in `wmove`), and no certificate of them is in the tests. `tools/weighted_cert.py` and `tools/warjun_cert.py` make weighted
certificates for small CNFs, for the tests. Weights of hidden variables do not count, in the reader as in Ganak, and inputs with
`c MUST MULTIPLY BY` have certificates of `scaled.lib`. The reader refuses a weighted input with `c p optshow`, as some of Arjun's outputs
are: Ganak multiplies by the weights of those variables. [PLAN.md](PLAN.md) says what is missing for all runs of Ganak.
