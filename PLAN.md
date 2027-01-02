# Plan: every run of Arjun and Ganak is certified

Corrected on 2026-12-31. The first version said that the solvers log nothing useful. That was wrong: upstream already writes proofs, see below. So the plan now
starts from these, and the solvers need few new logs.

## Goal

1. One run gives **one certificate** in our language, for all components: CryptoMiniSat, Arjun and Ganak. A generic checker, which knows
   nothing about counting, says `PROVEN` for the count of the CNF.
2. A step that cannot be certified is not used, or the run is an error. There is no silent way around this.
3. Checking takes about as long as solving, at most 3 times for the median formula. No solves are lost.

## What upstream has

| Component | Option | What it writes |
|---|---|---|
| Ganak | `--compile C --certify P` | a circuit C, and LRAT-like steps P that show that C has all models. With projection |
| Ganak | `--arjun 0 --certify P` | a proof of the count, only from the direct counters (`spec-count-proof.md`) |
| Arjun | `--certify P` (Ganak: `P.arjun`) | input ⇒ output, definitions, output ⇒ input, changes of the projection (`spec-certify.md`) |
| CryptoMiniSat | used by Arjun | why it deleted or added clauses. Arjun turns this into steps of its own proof |

Each has its own checker, written for its format and proven in Lean, in Ganak's repository. Ours is one small checker for all, where a new kind of
step is a library function with a proof, and no change to the checker. The new option `--unicert` writes our format instead, from the same places in the
solvers. A mistake there cannot make a wrong count pass.

## Shape

    ganak --unicert F.cert F.cnf         check-arjun F.cert F.cnf: PROVEN n

    CryptoMiniSat ─ log ─> Arjun ─ its lines ─> F.cert <─ the search ─ Ganak

    P := the input           Arjun's part:    r := P has 2^k times the count of Q
                             Ganak's part:    c := the count of Q
                             last line:       back r c, the count of P

`arjun.lib` imports `components.lib`, so both parts are in one certificate, and use the same entry `Q`. No step is trusted to
connect them.

## Done

| | Where |
|---|---|
| Search with projection, also deciding variables that the shown ones determine | `components.lib`, proven |
| Arjun's proof, all kinds of lines, with changes of the projection and free variables | `arjun.lib`, proven |
| Arjun alone: the answer is the simpler problem | `simplify.lib`, proven |
| DIMACS as input | `Checker/Dimacs.lean`, trusted |
| The solvers write certificates, without a converter | `--unicert`, for the open pull requests in [Ganak](https://github.com/meelgroup/ganak/pull/205) and [Arjun](https://github.com/meelgroup/arjun/pull/70) |

CryptoMiniSat needs no change: all that Arjun takes from it is in Arjun's proof.

Arjun's part is written before the search. The search logs its clauses and components in a compact form while it runs, and at the end those that the count
needs are written. Writing all of them at once was tried: 41 % more components, check 144 s instead of 103 s, and 2.8 GB instead of 0.2 GB of memory for
the checker, as nobody knows when an entry can be deleted.

Random 3-CNFs, times in seconds on one core:

| Variables, clauses | `ganak`, only the count | `ganak --unicert` | our `check-arjun` | upstream's `certify` | certificate |
|---|---|---|---|---|---|
| 70, 210 | 1.2 | 1.2 | 0.6 | 0.8 | 8 MB |
| 110, 374 | 3.5 | 17.9 | 23.6 | 53.0 | 377 MB, 88 MB with `gzip` |

## What is missing

| | Needs |
|---|---|
| Runs that only count, with cache, restarts, vivification, blocked clauses: `--certify` needs `--compile`, which switches these off | logs in Ganak's search, and the library `search` below |
| SBVA, cover-drop: not covered by `--certify` | SBVA: new variables, `define` may already be enough. Cover-drop stays off |
| Weights | `weights.lib` is there and proven, with rational and complex weights, and the reader takes weighted DIMACS. `warjun.lib`, proven, has Arjun's units, equal and free shown variables with weights, other shown variables, literals with the weight 0, steps that change the clauses (`wmove`), and parts that are counted without weights. Missing: Ganak and Arjun have to write all this (`--unicert`; drafts exist). See [docs/weighted-projected.md](docs/weighted-projected.md) |
| Proofs of the direct counters (`spec-count-proof.md`) | a library for each family of rules, by the number of solves it brings |
| Speed on big formulas: sets of clauses have one bit for each clause of the formula, for each node | `search` |

### `search`: for large runs

Today there is one command per node, each with its own sets. Instead, the checker replays the search on **one state** of flat arrays: values
of literals, number of true literals for each clause, a stack. A certificate is a few big blocks of integers, and one function runs over
each. No step costs more than the same step costs the solver. The language needs no change for this.

The cache is the hard point. Lemmas can remove solutions of a component that fail only because of the rest of the formula, so its count must not be
reused elsewhere. Either as in the compiled runs: a cached component has a lemma with exactly the literals it assumes. Or the
certificate gives an assignment that makes the rest true, so that the count is exact.

## Phases

Each has a result of its own. Always tested on random small formulas against brute force, and with damaged certificates, which must not give
another count.

| | Content | Done when |
|---|---|---|
| 1 | This page's "Done": compiled runs with Arjun, one certificate | pull requests are merged |
| 2 | Measure check time against upstream's checker on large circuits; `search` if it is needed for these | check time at most that of the solver on the median |
| 3 | Runs that only count: log cache hits, restarts and lemmas in Ganak | all solved runs without direct counters are `PROVEN` |
| 4 | Weights, SBVA | default flags for all four kinds of counting |
| 5 | Direct counters | all solved runs |
| 6 | Libraries compiled to Lean code: done, 3 to 10 times faster. A binary format: not worth it, see below | check at most 3 times the solve time |

### Text or binary

Measured on the certificate with 110 variables, only reading, all giving the same commands: the old text 9.9 s, the text of today 4.1 s, the same without brackets 3.4 s,
the same in binary 3.0 s. So binary would save about 1 s of 24 s. Numbers in place of the names of functions save nothing that can be measured.
Compressed, text and binary have about the same size (65 and 60 MB with `gzip -6`).

## Risks

1. Large runs. Measured on random 3-CNFs: checking takes at most 1.3 times as long as `ganak --unicert`, and is faster than upstream's own checker
   (table above). On the large one, only counting is another 5 times faster than `--unicert`, as it may use everything: 7 times as fast as checking.
2. Logs of runs that only count can be 1 to 10 GB per hour (guess).
## To decide

1. Does time for checking count within the 1 h and 3 h?
2. Direct counters: off until phase 5, or allowed and marked `UNCERTIFIED`?
