# What Ganak writes for `horn` and `layers`

`horn.lib` and `layers.lib` are for the polarity route of Ganak: the hidden variables are gates, each with a literal that clauses
force, the route computes the least value of each gate as a function of the shown variables, and counts the assignments of the
shown variables under which no test fails. `horn.lib` is the part about the gates, `layers.lib` is the count.

**State:** both are proven. `check-horn` and `check-layers` are the checkers with the proofs built in, and print `PROVEN n`.
`ganak.lib` imports `layers.lib`, so `check-ganak` has the proof too. `tests/random/gen_horn.py` and `gen_layers.py` compare them
with brute force. How the proofs go is at the end.

The header of the certificate is `library layers`, which imports `horn`, which imports `diagrams`.

## The idea

A gate `y` has a forced literal `lit[y]`, which is `y` or `-y`. A clause *forces* `y` if it has `lit[y]` and no forced literal of
another gate. The gates have an order in which each comes after the gates that its forcing clauses read. For an assignment of the
variables that are no gates, the *least assignment* goes through the gates in this order and makes `lit[y]` true exactly if one
of the clauses that force `y` has all other literals false. The certificate gives the forcing clauses and the order at the start
(`hornStart`), and everything else is about this one assignment:

- `func[y]`: a decision diagram over the shown variables that is true where `lit[y]` is true in the least assignment. Only the
  gates that a test reads get one (`hornForce`).
- a *part*: some clauses with a node `bad`. No model makes `bad` true, and where it is false, the clauses are true in the least
  assignment. A clause joins a part by one of four rules, the first three without any diagram:
  - `hornForcing`: it forces a gate. It is true in the least assignment by how that is made.
  - `hornCovered`: it has the other literal of a gate, and each clause that forces the gate has the negation of one of its
    literals. This is the 'covered' clause of the polarity counter.
  - `hornTrue`: one of its literals is true where the part is not bad, for example what unit propagation fixed.
  - `hornClause`: a test. The part becomes bad where the clause is false in the least assignment.
- `out`: a node that no model makes true, which is what unit propagation finds (`hornExclude`). A shown variable that is fixed
  there (`hornFix`) is a constant in all later diagrams.

So the count of the formula is the number of assignments of the shown variables where `out` and all bad nodes are false.
`layers.lib` counts them without ever building the diagram of this 'and': it goes through the shown variables in the order of the
diagrams, and keeps the set of states of one layer, a state being the list of the nodes that are not yet decided.

## Nodes and facts

All diagrams are nodes of one list. Node 0 is false, node 1 is true, a node is `[variable, lo, hi]` and names nodes before it.

    m := literal list(Node) [[v,lo,hi], ..]
    h := hornGrow h m                         the nodes go to the end of the list

All that the certificate says about 'and' and 'or' of two nodes is one list of facts, which every later line can use by its
number. A pair of nodes needs one fact, however often it is met. This is what keeps the certificate small: in the first draft
each 'and' had its own list of steps, and the same pairs were written again and again.

    f := literal list(Fact) [[both,a,b,v,r,lo,hi], ..]
    h := hornFacts h f

Node `r` is the 'and' (`both` is `true`) or the 'or' of `a` and `b`. With `v` 0 the fact is plain: one of the two is node 0 or 1,
or they are the same. Else `lo` and `hi` are the numbers of earlier facts, for what `a`, `b` and `r` become once variable `v` is
false, and once it is true. The order of `a` and `b` does not matter, neither in a fact nor where it is used.

## The lines

    h := hornStart D show opt lit gates forcing order place
                                              lit[v]: the forced literal of v, 0 if v is no gate; gates: their set;
                                              forcing[v]: the clauses that force v; order: the gates with such clauses, each after
                                              those that its clauses read; place[v]: the place of v in order. One part, number 0.
    h := hornPart h p                         one more part, the same as part p
    h := hornForce h y atoms ws ors           func[y]: the 'or' of the bodies of the clauses forcing[y]
    h := hornForcing h y j p                  clause forcing[y][j] joins part p
    h := hornCovered h i t hits p             clause i joins part p; its literal at place t is the other literal of a gate
    h := hornTrue h i t p x w                 clause i joins part p; its literal at place t is true where p is not bad
    h := hornClause h i atoms ws p x w        clause i joins part p, which is now bad where node x is true as well
    h := hornUpper h y i atoms ws z w         a smaller upper function for gate y, from clause i, which has its other literal
    h := hornWiden h y z w                    a larger one: node z
    h := hornExclude h p w                    'out' is now true where part p is bad as well
    h := hornFix h l x w                      literal l of a shown variable is true where 'out' is false
    h := hornJoin h p q w                     part q joins part p and is empty afterwards

For a clause, `atoms` has one number for each literal: for a shown variable that is not fixed, the node that is true where the
literal is false, and 0 otherwise. `ws` has the numbers of the facts that build its three nodes, in the order of the literals:
for a forced literal two, the 'or' into `lo` and the 'or' into `up`, and for any other literal one, the 'and' into the body. The
comments in `horn.lib` say which facts each function reads in `w`.

A clause with forced literals that forces no gate (`hornClause` with `x` not the body) is true where its part is not bad if its
body is inside the functions of its forced literals. If not, it is a test: then the gates of its forced literals need an upper
function (`hornUpper`), and `x` is the body outside these.

## The count

Either one part becomes a `Relation` of `diagrams.lib`, which `ddCount` counts:

    x := hornRelation h p vs r w              r: the node that is true where part p is not bad and 'out' is false

or, without a diagram for all parts together:

    s := sweepStart h ps vs order rank        one state: 'out' and the bad nodes of the parts ps. order: the shown variables
                                              in the order of the diagrams; rank[v]: the place of v in it
    s := sweepStep s m succ                   the last chunk goes to the next layer, which has m states. succ has a number
                                              for each next state that is not dead, first with the variable false: 0 if
                                              the state is new, else its place + 1
    s := sweepSplit s at                      the last chunk becomes two: less is kept at once
    s := sweepEnd s                           the last chunk is at the end: its states without nodes are counted
    c := sweepCount s                         a Component, once no chunk is left; then `whole` as for any other count

A state is the list of the nodes that are neither 0 nor 1: node 0 leaves it, and a state with node 1 is dead. The checker makes
the states of the next layer itself, from `succ`: two states that are given the same place must have the same nodes. So the
checker keeps the states of two layers. The prover numbers the states of a layer as it meets them, so a new state needs only a
`0`, and a dead one nothing: the certificate has a place only where two states meet.

## Sizes

On the 24 inputs that the polarity route added (Ganak PR 187), the certificate has about 40 bytes for each node and fact and
about 15 bytes for each state. See the Ganak pull request for the table.

## The proof and the plan

`horn.lib` is proven as the others are: `theories/Horn/Proof/*.lean`, `theories/Horn/Theorem.lean` (`Cert.Horn.certified`, with
the standard axioms only), and the sealed checker `check-horn`. The mathematics is about a model of the library in Lean (`Gates`,
`FactOk`, `HornD.Ok`): `Facts.lean` (`facts_sound`) and `Math.lean` (`least_free`, `least_gate`, `least_below`, `forcing_true`,
`covered_true`). `Ok.lean` says what the invariant of `Horn` is (`horn_iff`), `Meaning.lean` and `Rows.lean` that the helper
functions compute it, `Sem.lean` what it means row by row (`RowP`), and `Keeps.lean`, `Parts.lean`, `Sides.lean`, `Force.lean` and
`Relation.lean` that each function keeps it. `Admitted.lean` puts them together. The steps:

1. Facts. If `factsOk`, then for each fact the value of `r` is the 'and' or the 'or' of the values of `a` and `b`, under every
   assignment: by induction on the number of the fact, with `ev_below` of `Diagrams/Proof/Math.lean` for the step at `v`.
   `look` then gives this for the node it returns.
2. The least assignment `least`: (a) it is the given assignment on the variables that are no gates; (b) for a gate `y`, `lit[y]`
   is true in it if and only if a clause of `forcing[y]` has all other literals false in it, by induction along `order`, since
   `forcingOk` puts the gates that these clauses read before `y`; (c) in a model, `lit[y]` is true wherever it is true in the
   least assignment of that model: the forcing clauses are clauses of the formula.
3. `sides`: where `out` is false, `body` is true exactly where all literals that are no heads are false in the least assignment;
   `lo` is true only where a head is true in it; and in a model, a true head makes `up` true.
4. Each function keeps `horned`: `hornForce` by 2b and 3; `hornForcing` by 2b; `hornCovered` by 2b, with the hit of the clause
   that fires; `hornTrue` and `hornClause` by 3 and 2c; `hornUpper` by 3 and 2c; `hornExclude` and `hornFix` because all that is
   said is said where `out` is false, and `out` only grows.
5. `hornRelation`: the least assignment is the value of the hidden variables that `RelOk.ways` asks for.

`layers.lib` is proven the same way: `theories/Layers/Proof/*.lean`, `theories/Layers/Theorem.lean` (`Cert.Layers.certified`,
with the standard axioms only), and `check-layers`. `Math.lean` has the mathematics of a state (`Alive`, `next`, `Dead`, `waysN`,
`Ranked`), `Meaning.lean` what the helper functions compute (`waysFrom_run`, `pending_run`, `chunksOk_run`, `ranked_facts`),
`Ok.lean` the invariant of `Sweep` (`sweep_iff`) and the link from `waysFrom` to `waysN`, and `Start.lean` and `Step.lean` that
each function keeps it. The steps:

1. `alive_step`: under one assignment, a state is alive exactly if its next state, for the value that the variable of the layer
   has, is not dead and alive.
2. `Ranked.ways_split`: the ways from a state at level `L` are the sum of the ways at level `L + 1` from its two next states that
   are not dead, with `ev_rank` of `Diagrams/Proof/Rel.lean`, since `ranked` puts each node before those below it and `chunksOk`
   keeps the nodes of a chunk at or after its level. `Ranked.ways_end`: at the end, a state has one way if all its nodes are
   node 0, and none otherwise.
3. `sweepStep` keeps `done + pending`: each pair of a state and a side that is not dead adds its number to exactly one place of the
   next layer, and that place has the same state or was free with number 0 (`chunkT_add`). So the sum over the new layer is the
   sum over the old one of the two terms of step 2. `sweepSplit` keeps it because the two pieces are the old chunk
   (`chunkT_split`), and `sweepEnd` by `ways_end`.
4. `sweepStart`: `pending` of the one state is the number of assignments of the shown variables where `out` and all bad nodes are
   false. By `horned` this is between the two bounds of a `Component`: `count_okP`, which is `count_ok` for any property of
   assignments, with the least assignment as the way. `sweepCount`: with no chunk left, `done` is between the two bounds.
