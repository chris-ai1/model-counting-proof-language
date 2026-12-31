# Plan: every run of Arjun and Ganak is certified

Status: a proposal. Nothing of this is implemented. Costs marked (guess) have not been measured.

## Goal

1. Every run writes a log. An untrusted program, the *elaborator*, turns it into a certificate. The checker says `PROVEN`.
2. A step that cannot be certified is not used. There is no silent way around this: without `PROVEN` a run is an error, and its log is kept.
3. Checking takes about as long as solving. Target: at most 3 times, for the median formula.
4. No solves are lost. Logging costs at most 15 % of the time.

ApproxMC and floating-point weights cannot be certified. ApproxMC is already off by default. Weights are computed as exact rationals, and only
rounded for printing.

## Shape

    Ganak, Arjun, CryptoMiniSat  --raw log-->  elaborator  --certificate-->  check-LIBRARY

- The solvers only log what they did: numbers, no reasoning. This is cheap, and a mistake there cannot make a wrong count pass.
- The elaborator looks ahead and cleans up: it numbers the clauses, drops unused ones, restores the order of the stack, keeps only the
  cache entries that are hit, and proves what has no hints with CaDiCaL. It replaces the Python converters.

## Final statement

For the DIMACS file as it was read, with sampling set S and weights w: the answer is the sum, over all assignments of S that can be extended to
a model, of the product of the weights. Counting without weights and without projection are special cases.
The DIMACS parser becomes part of what is trusted, so it is small, written in Lean, and fuzzed against Ganak's.

## Theories

### `problem`: only the meaning

`Problem(F, S, T, weights)`: S is the sampling set, T adds the variables that S determines (Arjun's optional set).

### `prep`: replaces `arjun`

One function runs over a list of steps, on one clause array. Each step keeps the count, or changes it by a known factor.

| step | what is checked | used for |
|---|---|---|
| derive, drop | the clause follows from the others by unit propagation, with hints | probing, vivification, sparsifying, subsumption, backbone, XOR |
| eliminate x | x is not in T, all resolvents are there | BVE |
| introduce x | the reverse | SBVA |
| shrink, extend | x is determined by S: hints over F and a second, implicit copy | Arjun's minimisation and extension |
| transfer x y | x = y or x = not y | equivalences, weights |
| free x | x is in no clause | factor |
| autarky | each clause that is touched becomes true; no variable of T | autarky |
| rename | a permutation | renumbering |

### `search`: replaces `components` for Ganak

Today there is one command per node of the search tree, each with its own sets of variables and clauses. That is what makes it slow.
Instead, the checker replays the search on **one state** of flat arrays: values of the literals, number of true literals for each clause, a
stack. A certificate is a few big blocks of integers, and one function runs over each.

| step | cost |
|---|---|
| decide, propagate (the clause is named, nothing is searched) | occurrences of the literal |
| lemma with hints, delete | length of the hints |
| component: no open clause leaves these variables | occurrences of its variables |
| free variable, witness for a part without sampling variables | occurrences |
| end of a branch (add) or of a component (multiply) | number of literals undone |
| save, hit | size of the component |
| cube of a restart | length of the cube |

So no step costs more than the same step costs the solver. There are no big sets, no arrays per split, and no copying except once per block.
The language needs no change for this.

**The cache is the hard point.** Lemmas can remove solutions of a component that fail only because of the rest of the formula. Such a count
must not be reused elsewhere. (Ganak knows this problem: `remove_cache_pollutions_of`.) Rule: to save a count, the certificate shows an
assignment that makes the rest true. Then the count is exact, and may be used wherever the same open clauses appear. As the clauses are
compared, not their hash, a hash collision is refused.

## Every feature

| feature | how |
|---|---|
| CryptoMiniSat simplification, SBVA, autarky, Arjun's minimisation and extension | `prep` |
| oracle (vivify, sparsify), cadiback, Gauss-Jordan | proven again by the elaborator with CaDiCaL first; own hints later |
| search, learnt clauses, vivification, cache, both kinds of restart | `search` |
| SAT calls for variables outside of S; `count_using_cms` | witness, or lemmas down to the empty clause |
| dynamic blocked clauses (BCE) | one more step in `search`; off until it is proven |
| table counters (`try_sweep`), BuDDy | replayed as splits and cache hits. If that is too big: a library function that does the table count itself |
| threads | a sum over the cubes, one certificate each, checked in parallel |
| whole-formula counters: grouped, selectors, colouring, placement | off until each has its own library. On by default today, so this can lose solves |
| cover-drop (off by default) | stays off |

## What to know about the code

- CryptoMiniSat already logs proofs with hints (`frat.h`), but switching this on **changes the run**: no renumbering, no backbone, no
  occurrence-based literal removal, no redundant input clauses, and the oracle refuses to run. So we need a log that is separate from
  `frat->enabled()`, and these places have to be done one by one.
- That log is about satisfiability only. It does not say which variable was eliminated by which clauses, or why a clause may go.
- Ganak has a good place for the events of the search: the hooks of `Compiler` (`compiler.hpp`). New: the reason of each propagation, the
  antecedents in conflict analysis and vivification, and numbers for clauses, level-0 units and cache entries.
- `--compile` is not a base: it switches off restarts, vivification, BCE and hashing.

## Phases

Each has a result of its own. Always tested: random small formulas against brute force, and damaged certificates, which must be refused.

| | content | done when |
|---|---|---|
| 0 | Three experiments: speed of the `search` replay on a big trace; size of the assignments for the cache; cost of logging each propagation | the numbers support this plan, or it changes |
| 1 | `search` without weights and projection, proven. Log and elaborator. Ganak with `--arjun 0`, no BCE, no table counters | all solved runs of this configuration are `PROVEN`; check time is known |
| 2 | DIMACS as input, final statement, projection, weights (integers, rationals), restarts | the same, for all four kinds of counting |
| 3 | `prep`, and the logs of Arjun and CryptoMiniSat | default pipeline, without the features of phase 4: at least 95 % `PROVEN`, and a reason for each other run |
| 4 | BCE, table counters, BuDDy, threads, hints from the oracle and cadiback | default flags, except whole-formula counters |
| 5 | Libraries compiled to Lean code (2 to 5 times faster in a prototype), binary format, log always on | check at most 3 times the solve time; no solves lost in 1 h and 3 h |
| 6 | Libraries for the whole-formula counters, by number of solves they bring | 100 % of the solved runs |

## Risks

1. Checking the search may be too slow before phase 5. (Guess: 3 to 20 times the solve time interpreted, 1 to 5 times compiled.) If the experiment is worse,
   compilation moves to phase 1.
2. The assignments for the cache may be large. The alternative is to drop entries like Ganak does; nothing extra to log, but a much harder proof.
3. Proving the oracle's steps again may take longer than the oracle. Then its hints move to phase 3.
4. Logs may be 1 to 10 GB per hour (guess).

## To decide

1. Does time for elaborating and checking count within the 1 h and 3 h?
2. May we patch CryptoMiniSat and cadiback, or only Arjun and Ganak? The plan needs the first for phase 3.
3. Whole-formula counters: off until phase 6 (as planned), or allowed and marked `UNCERTIFIED` until then?
4. Which weights after integers and rationals: complex, polynomials, prime fields?
