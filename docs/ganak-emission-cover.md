# What Ganak writes for `cover`

`cover.lib` is for the routes of Ganak #194 that count a projected problem without a search over the shown variables: hidden blocked
clauses, and witness covers with at most one rejected cube. This page says which lines Ganak has to write.

**State:** the library runs and is tested against brute force, but it has no Lean proof yet. So there is no `check-cover`, and
`check F.cert F.cnf` prints `ACCEPTED n`, not `PROVEN n`.

## The header

`library cover`. It imports `arjun`, so all lines that Ganak writes today stay valid. Once `ganak.lib` is there, the header is
`library ganak` and the lines below stay as they are.

## Hidden blocked clauses

    D := start F                          F := formula P, as today
    X := index D
    d := literal list(Drop) [[2,0,[]]]
    R := hideBlocked X P d                Reduced(P, Q, 0)
    Q := left R                           the problem without these clauses
    ..                                    a count c of Q, by any means
    back R c                              the count of P

A drop is `[clause, place, others]`:

- `clause` is the number of the clause in `P`, and `place` the place of the pivot in it. The pivot's variable is not shown.
- `others` has one `[clause, place]` for each clause that has the negated pivot and was not dropped before: the literal at `place`
  of that clause is not the negated pivot, and its negation is in the dropped clause. More entries do no harm.
- Drops are done in the order of the list. A clause is blocked by those that are still there at its turn, so write them in the
  order in which the elimination took them out. Restoring them "in reverse" is what the proof does; there is nothing to write for it.
- `Q` keeps the number of variables and the order of the clauses that stay.

## Witness covers

For a problem where every way to set the shown variables is part of a model, or every way outside of one cube.

    s := literal int 10                   the shown variables as a set, as for 'empty'
    D := start F
    r := literal list(Rup) [..]           only with a cube: a proof of its negation from F
    D := learn D r
    g := literal Formula [8,[..]]         the question
    U := start g
    u := literal list(Rup) [..]           its refutation; the last clause is empty
    U := learn U u
    b := literal bool true                is there a rejected cube?
    c := literal list(int) [-1,-3]        the cube: literals of shown variables, ascending by variable. [] without one
    a := literal int 2                    the number of its negation among the clauses of D. Any number without a cube
    w := literal list(list(int)) [[2,-4],[-2,-4]]     the witnesses: literals of hidden variables
    y := literal list(Why) [..]           one reason for each clause of the question
    e := literal int 9                    the number of the empty clause in U
    p := covered D s s b c a w U y e      a Component with all variables and all clauses
    d := same F s
    whole p d P

The negation of the cube in `D` must have its literals in the order of the cube: `[1,3]` for the cube `[-1,-3]`.

### The question

With `n` variables and `m` clauses in `F`, and `r` witnesses, the question has `n + r * m` variables. Variable
`n + 1 + j * m + c` says: witness `j` leaves clause `c` false. Its clauses, each with a reason `[kind, witness, clause, place]`:

| Reason | Clause | When |
|---|---|---|
| `[0,0,0,0]` | the negation of the cube | only with a cube |
| `[1,j,0,0]` | `n+1+j*m`, `n+1+j*m+1`, .. for all `m` clauses, in this order | once for each witness |
| `[2,j,c,p]` | `-(n+1+j*m+c)` | the literal at place `p` of clause `c` is in witness `j` |
| `[3,j,c,p]` | `-(n+1+j*m+c)`, `-l` | `l` is the literal at place `p` of clause `c`, and its variable is shown |

A prover writes, for each witness and each clause: reason 2 if the witness makes the clause true, else reason 3 for each of its shown
literals. It can leave clauses out, as long as the question stays without an answer. Then it refutes the question with a SAT solver and
writes the proof as `learn` steps, as for Arjun's part.

### Rules that the checker enforces

- A witness has no literal of a shown variable, and no variable twice with different signs. It need not set all hidden variables.
- The cube has shown variables only, strictly ascending.
- The number is `2^shown`, or `2^shown - 2^(shown - length of the cube)`. "Shown" are the shown variables among `1 .. n`.

## Cost

`hideBlocked` works with sets of clauses as numbers, one bit for each clause, as `split` does. `covered` takes a fixed number of steps
for each literal of the question and of the witnesses, plus `n` for each witness.

## Example

`examples/cover.cert` with `examples/cover.cnf`: clauses `1 2`, `-2 3` and `4 1`, shown 1 and 3, count 3. The clause `4 1` is blocked
on 4. Two witnesses, and the cube `-1 -3` is rejected. Refused, in `tests/`: `cover-pivot.cert` (the pivot is shown),
`cover-why.cert` (a reason that does not fit), `cover-all.cert` (the cube is not claimed).

## Not there

More than one rejected cube (inclusion-exclusion), witnesses that are functions of shown variables (gates, tables), groups and guards,
and the union of two diagrams: for the last one, see `diagrams`. No weights.
