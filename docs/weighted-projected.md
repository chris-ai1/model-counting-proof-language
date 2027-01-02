# Weighted counts with projection: what to certify, and how

This is a design note. It says which steps of Arjun and Ganak keep a weighted count with projection, which library function
certifies each, what is proven today, and what is missing. The first part of it is built: `warjun.lib`, with `check-warjun`.

**The count.** Some variables are shown, the others hidden. Each literal of a shown variable has a weight, a rational or complex
number. The weighted count is the sum, over the ways to set the shown variables that are part of a model, of the product of the
weights of the literals that are true. Hidden variables have no weight. `Meaning/Weighted.lean` says this without a library. A weight
that the input gives a hidden variable does not count: Ganak drops it, and the trusted reader takes it as 1 and 1. A line
`c MUST MULTIPLY BY F 0` is a factor: the count is `F` times the weighted count (`IsScaledCount`, `scaled.lib`, section 19 of SPEC.md).

**What was there.** `weights.lib` has the search: `wempty`, `wproduct`, `wimply`, `wsplit`, `wwhole`. A `WComponent` has a
number `x` that is the sum of the weights of a set of ways, and this set is between two bounds: it has all ways that can be part
of a model, and only ways that make the clauses of the component true. The search decides shown variables only, and a certificate
starts from the formula of the input.

## 1. Conclusions

1. **Most of Arjun's weighted steps have one shape:** the weight of each model changes by the same factor. This is one lemma
   (`total_models`), and units and equal variables are two uses of it. They are proven, as are free variables and changes of the
   shown variables.
2. **Changing the shown variables is safe for weights in one case only:** the variables that come or go are determined by the
   other shown ones, and have the weights 1 and 1. This one function, `wreproject`, is also how a search decides hidden variables
   that the shown ones determine. So `WComponent` needs no `opt`, and the proofs of `weights.lib` stay as they are.
3. **A part without shown variables needs no weights at all.** `wany` takes any `Component` for it, also one from tables,
   diagrams, covers or cubes, and uses only whether its number is 0.
4. **A `Component` with shown variables cannot become a `WComponent`,** also not if all weights are 1. It has two bounds for a
   number of ways; a weighted one needs a set of ways. So weighted tables, diagrams and covers need proofs of their own.
5. **Steps that change the clauses need one more fact,** such as the elimination of a hidden variable. The three facts that
   `arjun.lib` proves for them are about numbers of ways. The first of them also says that each model of the input is one of the
   output, so both have the same ways, and `wmove` carries the weighted count over.
6. **Numbers:** exact rationals and complex numbers with one format are enough for all routes. The checker computes sums and
   products itself, as that costs what checking them would. The certificate gives hints where the checker would have to search:
   reduced numbers, models, clauses for unit propagation, and the weights of the input.

## 2. Arjun's steps

A certificate has the search first, then Arjun's steps in the opposite order. Each function takes the answer for the problem after
a step and gives the answer for the problem before it. `D` is an `Implied`, so clauses can be learnt ones.

| Step of Arjun | Keeps the weighted count? | Function | State |
|---|---|---|---|
| A unit `l` of a shown variable (backbone, propagation). Arjun multiplies by the weight of `l` and takes the weights of the variable away | yes: every model has `l`. The weight of the other literal does not matter | `wunit(D, i, c, v, side, pair)` | proven |
| Two shown variables that are equal or opposite (`get_all_binary_xors`). Arjun gives `y` the weights of `y` times those of `x` | yes: in each model the literal of `x` is the one that goes with that of `y` | `wequal(D, i, j, c, x, y, flip, px, py)` | proven |
| A shown variable that is in no clause. Arjun multiplies by the sum of its two weights | yes | `wfree(c, v, show)` | proven |
| A shown variable that the others determine leaves the shown ones, or a hidden one joins them (minimal and extended independent set) | only if its weights are 1 and 1. Otherwise its weight is lost, or counted twice. Arjun keeps every variable with a weight shown | `wreproject(d, c, show)`, with `determined` of `arjun.lib` | proven |
| A shown variable equal to a hidden one, where the hidden one stays | yes, in three steps: the hidden one becomes shown (`wreproject`), takes the weights (`wequal`), and the first one is hidden (`wreproject`) | as above | proven, by the three |
| Clauses change, and the shown variables and their weights stay: a hidden variable is eliminated, clauses are subsumed, strengthened, added or taken away as blocked, new hidden variables are defined (SBVA), and all that CryptoMiniSat does to clauses | yes, if the set of ways stays the same. The same number of ways is not enough: `x` and `-x` have one way each | `wmove(r, E, c, P)`, with `keep`, see below | proven |
| A literal with the weight 0 gets a unit clause for its negation (`set_zero_weight_lits`) | yes, but the set of ways changes: the ways that go have the weight 0 | `wzero(c, P, lits)`, see below | proven |
| A shown variable that can be flipped in each model, together with hidden ones (`flips` of `arjun.lib`) | yes, with the sum of its two weights in place of 2 | `wflips` | missing. Ganak's certified runs do not minimize the shown variables, so this step does not happen there |
| Variables get other numbers | yes | none: a certificate keeps the numbers of the input, as without weights | |

**Why a variable that is shown cannot just go.** Without weights, `reproject` of `arjun.lib` lets determined variables come and
go. With weights, a variable that stops being shown loses its factor. So Arjun first moves the weight (unit: into the factor;
equal: to the other variable), and only then the variable is hidden. The certificate does the same, and `wreproject` checks that
nothing is lost: all variables that go have 1 and 1.

**`wmove`: steps that change clauses.** `arjun.lib` shows that two problems have the same count by three facts in a circle
(`follows`, `define`, `follows`), each of the form "at most as many ways". For weights, one more fact is enough: the first `follows`
checks that each clause of the output `Q` has all literals of a clause that follows from the input `P`. So each model of `P` is a
model of `Q`, and the ways of `P` are among those of `Q`. As both have the same number of ways, and there are finitely many, they
have the same ways, and, with the same weights, the same weighted count (`total_move` in `Proof/Math.lean`).

    fn keep(D: Implied, ids: list(int)) -> Implied          # these clauses of D, which follow from D.F
    fn wmove(r: Reduced, E: Implied, c: Weighted, P: WProblem) -> Weighted

`keep` has the arguments of `pick`, so `E` has exactly the clauses of `Q`, and it needs no new record: the invariant of `Implied` is
the inclusion of models. `wmove` checks that `r` goes from `unweighted(P)` to `Q` with `k` 0, that `E.F` is the formula of `P`, that
`Q` has the clauses of `E` and the variables and shown variables of `P`, and that `c` is the answer for `Q` with the weights of `P`.
Arjun's output keeps the variables and the shown variables of the input (a unit of a shown variable is a unit clause in it, two
equal shown variables are two binary clauses), so the weights of the input are those of the output, and Arjun's own factor and
folded weights are only for Ganak's search. So the certificate keeps Arjun's lines as they are, and adds `unweighted` first and one
`keep` after the first `follows`. The earlier plan had a record `Within` and a function `wfollows`; `keep` does the same without them.

**`wzero(c, P, lits)`: literals with the weight 0.** It takes the unit clauses away again: `c` is the answer for
`wunits(P, lits)`, which is `P` with a unit clause against each of the literals after its own clauses, and the result is the
answer for `P`, with the same number. The checks: each literal has a shown variable, and the weight 0. The ways that come back
are those in which one of the literals is true, and each has the weight 0 (`total_zero`). It is the one function of `warjun.lib`
that changes the formula, and it takes all literals at once, so the formulas are compared one time only. The other steps, and
the search, are then for the formula with the units: such a unit is a `wunit` like any other, and the search never decides its
variable. So a certificate has `wzero` as its last line.

The other way would be a `wsplit` with one side only, for a decision whose other literal has the weight 0. It needs no change
of the formula, but a `WComponent` would then have to allow a way outside its set if the weight of the way is 0, which changes
the invariant of `weights.lib` and all its proofs. It is not needed: a search that does not add the units can decide such a
variable as any other, and gets 0 for one side. Ganak does this with `--unicert`.

## 3. The search

| What Ganak does | Certificate | State |
|---|---|---|
| Decides a shown variable | `wsplit`, `wimply`: each side times the weight of its literals | in `weights.lib` |
| Components | `wproduct` | in `weights.lib` |
| A cache hit | the entry of the component is used again. `wsplit` and `wimply` check that what it assumes holds here, as without weights. A weight depends only on the variables of the component | in `weights.lib` |
| Decides a hidden variable that the shown ones determine (the variables up to `opt_indep_support_end`) | the search is for the problem where these are shown, with the weights 1 and 1. Then `wreproject` | proven |
| Below the shown variables: is there a model? (SAT mode) | yes: the model as `chosen` literals of `wimply`. No: a learnt clause, and the side fails by unit propagation | in `weights.lib` |
| The same part, counted in another way: a search that decides hidden variables, tables, diagrams, covers, cubes | any `Component` for it, with its own `show` and `opt`, and then `wany` | proven |
| A count of 0 | nothing special: 0 is a sum like any other. But a weighted 0 is not "no model", so it must not be logged as a conflict | |

**`wany(c, e)`: from a `Component` to a `WComponent`.** A `Component` says: its number `n` is at least the number of
ways that can be part of a model, and at most the number of ways that make its clauses true. Two cases give a set of ways:

- `n == 0`: no way can be part of a model, so the empty set is between the bounds, and the sum is 0. This holds also with shown variables.
- `n > 0`, and the component has no shown variable: there is one way to set no variable, with the weight 1. It is between the
  bounds, as `n > 0` says that some way makes the clauses true.

The `show` and `opt` of `c` are not used. So the part can be counted as a formula without projection, where every variable may be
decided, and `n` is its number of models. The shown variables and the weights are those of `e`, a `WComponent` of the same formula
such as the one of `wempty`, whose invariant says that the weights are well formed, so `wany` does not check them again.

For a component with shown variables that all have the weights 1 and 1, `n` would be the sum. But this does not follow from the
invariant: the ways that can be part of a model need not be among the ways that make the clauses true, and the two bounds are
about their numbers. To get it, `Component` would have to carry a set, as `WComponent` does, and `components`, `tables`,
`diagrams` and `cover` would have to be proven again. That is not worth it: see the next section.

## 4. Tables, diagrams, covers and cubes with weights

Each needs a record of its own with a set of ways inside, as `WComponent`, and ends in a `WComponent`. The numbers of a
certificate are `Num(re, im, den)`.

| Route | With weights | Numbers in the certificate |
|---|---|---|
| Tables (#178, #197, #198, #203) | an entry is the sum of the weights of a set of ways, for one pattern of the scope. `join` multiplies. `sumOut` of a shown variable `x`: `w(x) * T[x] + w(-x) * T[-x]`. `anyOut` of a hidden variable: the union of two sets, which is not a sum. The rule of `tables.lib` is what saves it: a hidden variable leaves while all shown variables that the table has taken in are still in its scope, so each entry is 0 or 1 and the union is `or` | none: the checker computes the entries, as today. With reduced numbers as hints for long runs |
| Diagrams (#187, #194, #195) | `ddCount`: the value of a node is `w(x) * hi + w(-x) * lo`, and a shown variable that a path skips is the factor `w(x) + w(-x)` | one number for each node, reduced. The checker checks each with two products and a sum |
| Covers and cubes (#194, #196, #203) | a cube of shown variables has the weight: the product of the weights of its literals, times `w(x) + w(-x)` for each shown variable that it does not set. The count is the sum over cubes that share no way | the cubes, and for each a way to set the hidden variables, as today. The checker computes the weights |
| A part with only hidden variables | any of the above without weights, then `wany` | proven |

**Rationals, complex numbers, big numbers.** One format, three integers, is exact for both, and is in the trusted reader and the
claim. Sums and products are not reduced, so denominators grow; `wsame` and `renumber` take the reduced number from the
certificate and compare by cross-multiplication. So the certificate decides where to reduce, and the checker never computes a gcd.

**Integer weights (#177)** need nothing: `scale` multiplies both weights of a variable by a factor.

**CRT and modular counting (#178).** Two ways:

1. The certificate is in exact numbers. Counting modulo primes is how Ganak gets the number fast; the certificate does not
   follow it. No new theory. The checker then does the elimination in big numbers, which can be much slower than Ganak was.
2. A library `crt`: `Residue(problem, p, r)` says that the count, times a fixed denominator, is `r` modulo `p`; `Bound(problem, b)`
   that its size is at most `b`; `crt` gives the number from enough residues. Tables modulo `p` are tables of small numbers.

Take 1 first and measure. Take 2 if the time of the checker is in the arithmetic of big numbers. About 6 to 10 days, and it needs
real weights with a common denominator; complex ones need a prime for which -1 is a square, or two residues.

## 5. Hints, and what the checker computes

The rule: the checker computes what takes one pass, and gets a hint where it would have to search or to compute a gcd.

| What | Who |
|---|---|
| The number of a component after a decision or a product | the checker: one product and one sum |
| The same number with a smaller denominator | a hint, checked by two products (`wsame`, `renumber`) |
| The weights of the input, for `wunit`, `wequal` and `scale` | hints: the checker multiplies and compares. So it never divides, and a weight 0 is no special case |
| That a set of variables determines another | hints for unit propagation in two copies of the formula (`determined`) |
| A model of a part with only hidden variables | a hint (`chosen`) |
| That such a part has no model | learnt clauses with hints, as in LRAT |
| Entries of tables | the checker: computing them costs what checking them would |
| Values of the nodes of a diagram | hints, checked one by one |
| That a variable is in no clause (`wfree`) | the checker: one pass over the clauses. If this is too slow for many variables, a function for a list of them |

## 6. What is built

`theories/Warjun/warjun.lib`, with `answer Weighted`, imports `weights` and `arjun`. All its functions, with `keep` and `wmove`, are
proven in Lean without `sorry`, and `check-warjun` prints `PROVEN`. `theories/Warjun/Proof/Math.lean` has the mathematics, without the language:

| Lemma | Says |
|---|---|
| `ways_any` | the two cases of `wany` |
| `total_models` | if the weight of each model changes by the factor `c`, so does the weighted count |
| `total_unit`, `total_equal` | units and equal variables, from `total_models` |
| `total_unused` | a shown variable in no clause |
| `total_zero` | unit clauses against literals of shown variables with the weight 0 |
| `total_hide`, `total_det` | a determined variable with the weights 1 and 1, and a set of them |
| `total_move` | the same number of ways, and each model of one is one of the other: the same weighted count |

`tools/warjun_cert.py` writes certificates for small CNFs: it takes the steps of section 2 that it can read off the clauses,
searches, and takes the steps back. With `--opt` the search decides hidden variables that a shown one determines, and with
`--any` the part below the shown variables is counted without weights. `tests/random/gen_warjun.py` compares with brute force,
and changes one number in each certificate.

## 7. Next steps

| | Work | Gives |
|---|---|---|
| 1 | Ganak writes `library warjun` for weighted runs of the search (`--unicert` on `c t wmc` and `c t pwmc`), without Arjun: `wsplit`, `wimply`, `wproduct`, models as `chosen`. The places are those of the unweighted lines | begun in meelgroup/ganak#214, a draft, with `--arjun 0`. No certificate of it is in the tests here yet |
| 2 | `wzero`: unit clauses against literals of weight 0 | done. Ganak's search with `--unicert` does not add these units, so it needs `wzero` only once Arjun's part is written |
| 3 | Arjun writes `wunit`, `wequal`, `wfree` and `wreproject` at the places where it changes weights (`SimplifiedCNF::get_cnf` and around it) | not needed for Ganak's certified runs: its Arjun output keeps all shown variables, so `wmove` covers units and equal variables, too. Needed for Arjun's minimization of the shown variables (`wflips`, and `wreproject` with weights other than 1 and 1) |
| 4 | `wmove`, for steps that change clauses | `keep` and `wmove` are done and proven, with `examples/warjun-move.cert` in the form of Ganak's `--unicert`. Arjun and Ganak writing it on weighted inputs is in drafts (meelgroup/arjun#70, and the Ganak branch `cert/weighted`), which the tests here do not run |
| 5 | Weighted tables | 4 to 6 days. #178, weighted cases of #197, #198, #203 |
| 6 | Weighted diagrams and covers | 6 to 10 days. #187, #194 with weights, #199 needs parity as well |
| 7 | `crt`, if 5 is too slow in big numbers | 6 to 10 days |
