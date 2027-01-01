# What Ganak writes for `horn`

`horn.lib` is for the polarity route of Ganak: the hidden variables are gates, each with a literal that clauses force, the route
computes the least value of each gate as a function of the shown variables, and counts the assignments of the shown variables
under which no test fails.

**State:** a draft. The library has no Lean proof yet, so there is no `check-horn`, and `check` prints `ACCEPTED n`, which proves
nothing. `tests/random/gen_horn.py` compares it with brute force, under `check --invariants`, which evaluates the invariant of
every entry. The proof plan is at the end.

The header of the certificate is `library horn`, which imports `diagrams`.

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

All parts are joined (`hornJoin`), and the one that is left becomes a `Relation` of `diagrams.lib`, which `ddCount` counts:

    x := hornRelation h p vs r w              r: the node that is true where part p is not bad and 'out' is false

## Proof plan

The library is to be proven as the others are: `theories/Horn/Proof/*.lean`, then `check-horn`, and the import into `ganak.lib`.

What is proven so far, without `sorry` and with the standard axioms only, is the mathematics of steps 1 and 2 below and of the
two rules without diagrams: `theories/Horn/Proof/Facts.lean` (`facts_sound`) and `theories/Horn/Proof/Math.lean` (`least_free`,
`least_gate`, `least_below`, `forcing_true`, `covered_true`). They are about a model of the library in Lean (`Gates`, `FactOk`).
That the text of the library computes the same, and steps 3 to 5, are not written, so the checker still says ACCEPTED.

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
