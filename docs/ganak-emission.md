# What Ganak writes: overview

One certificate for a run, in one library:

| Header | Lines it can have | Checker | State |
|---|---|---|---|
| `library arjun` | Arjun's part and the search | `check-arjun`: `PROVEN n` | proven; what Ganak writes today |
| `library tables` | the same, and tables | `check-tables`: `PROVEN n` | proven |
| `library diagrams` | the search without Arjun's part, and diagrams | `check-diagrams`: `PROVEN n` | proven |
| `library cover` | Arjun's part, the search, blocked clauses and covers | `check-cover`: `PROVEN n` | proven |
| `library ganak` | all of the above | `check-ganak`: `PROVEN n` | proven, by the proofs of the three |

A checker `check-foo` takes only certificates whose header is `library foo`. So:

- A run that uses only Arjun and the search keeps `library arjun`.
- A run whose route writes table lines has `library tables`, and is then `PROVEN` as well.
- A run that uses diagrams or covers has `library ganak`, and is `PROVEN` with `check-ganak`. Ganak can also write `library ganak`
  for every run: the lines are the same.

The lines of each kind are in `ganak-emission-tables.md`, `ganak-emission-diagrams.md` and `ganak-emission-cover.md`. They are the same
under every header that has them. All of them end in a `Component`, which the existing `product`, `whole` and `back` take. So
different parts of a formula that share no variable can be counted in different ways and multiplied: `examples/ganak.cert` has a table
for one clause and a diagram for another.

## Weights

`ganak.lib` is for counts without weights. `weights.lib` is not imported, and a certificate for a weighted count has
`library weights` and only the lines of the search (`wempty`, `wimply`, `wsplit`, `wproduct`, `wwhole`, ..). Importing it would give
nothing yet. What is missing for a weighted `ganak.lib`:

1. **The answer.** A library has one answer, and the theorem of a `check-LIBRARY` is about that one: `Counted` with
   `CountsProjected` here, `Weighted` with `CountsWeighted` there. So it is a second library, say `wganak.lib`, with `answer Weighted`,
   and a second header. If it imports `weights` first, the proof of `weights` applies as it is, and `ProofKit/Import.lean` carries
   the proofs of the others over, as for `ganak.lib`. This part is short.
2. **A way from a `Component` to a `WComponent`.** Tables, diagrams and covers end in a `Component`: a number between two bounds.
   `wproduct` and `wwhole` take a `WComponent`: the sum of the weights of a set of ways. There is no function from one to the
   other. One that is right and not hard to prove: for a component whose shown variables all have the weights 1 and 1, the number
   of the `Component` is the sum. That covers parts without weights, and parts with only hidden variables.
3. **Weighted tables, diagrams and covers**, for the parts that do have weights. Each is a new function with its own proof, where
   the proofs of today count ways (`countP`) and the new ones add weights: a table entry is a sum of weights in place of a number of
   ways, and `sumOut` of a shown variable multiplies by its two weights; `ddCount` multiplies by the weight of the branch at a node,
   and by the sum of both weights for a variable that a path skips; `covered` gives the product of these sums over the shown
   variables, minus the weight of the cube.
4. **Arjun's part with weights.** `Reduced(P, Q, k)` says that the count of `P` is `2^k` times that of `Q`. With weights the factor of
   a shown variable that goes away is the sum of its two weights, not 2, and a step that defines a shown variable by others has to
   move its weights. `weights.lib` has `scale` and `renumber` for the end of a certificate, but no record like `Reduced`.
   `hideBlocked` only takes out clauses that are blocked on a hidden variable, so it keeps the ways and needs no change.
