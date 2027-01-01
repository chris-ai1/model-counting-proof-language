# What Ganak writes for `diagrams`

`diagrams.lib` is for routes that build decision diagrams (BDDs) from the clauses, take hidden variables out, and count. This page says
which lines Ganak has to write.

**State:** the library runs and is tested against brute force, but it has no Lean proof yet. So there is no `check-diagrams`, and
`check F.cert F.cnf` prints `ACCEPTED n`, not `PROVEN n`. The format below is what the proof is being written for.

## The header

`library diagrams`. It imports `components`, not `arjun`, so a certificate with this header cannot have Arjun's lines. Once `ganak.lib`
is there, which imports all libraries, the header is `library ganak` and the lines below stay as they are.

## A diagram

`literal list(Node) [[0,0,0],[0,0,0],[2,0,1],[1,2,1]]`: node 0 is false, node 1 is true, both written as `[0,0,0]`. Each other node is
`[var, lo, hi]`, with `lo` and `hi` smaller than its own number. Each relation has its own list; nodes are not shared between lists.
A diagram may be reduced or not.

## The lines

`D`, `show`, `opt` are as for `empty`: the entry of `start F`, and the sets of shown and optional variables as numbers.

    i := literal int 0
    o := literal list(int) [1,0]          places of the clause, in the order of the chain: the first is at the top
    p := literal list(int) [1,0]          for each place of the clause, where it is in o
    x := ddClause D show opt i o p

    vs := literal list(int) [4,5]         variables that are in no clause
    x := ddTrue D show opt vs

    n := literal list(Node) [..]          the new diagram
    s := literal list(Step) [..]          one step for each pair of nodes that 'apply' computed
    z := ddAnd x y n s

    v := literal int 2
    f := literal bool false
    t := literal bool true
    n0 := literal list(Node) [..]
    s0 := literal list(Move) [..]
    c0 := ddCofactor x v f n0 s0          x with v false
    c1 := ddCofactor x v t n1 s1          x with v true
    z := ddExists x c0 c1 n s             the 'or' of the two: v is hidden now. s is a list(Step)

    r := literal list(int) [0,1,3,2]      the rank of each variable; r[0] is not used
    c := literal list(int) [0,4,2,3]      for each node, the number of ways to set the shown variables of x for which it is true
    p := ddCount x r c                    a Component

After `ddCount`, the component is used as today: `d := same F show`, then `whole p d P`.

### Steps of `ddAnd` and `ddExists`

A step is `[a, b, v, r, lo, hi]`: node `r` of the new diagram stands for node `a` of the first diagram with node `b` of the second.

- `v == 0`: a plain step. For `ddAnd`: `a == 0` or `b == 0`, and `r == 0`; or `a == 1`, `b == 1` and `r == 1`. For `ddExists`:
  `a == 0`, `b == 0` and `r == 0`; or `a == 1` or `b == 1`, and `r == 1`. `lo` and `hi` are not used; write 0.
- else `v` is the variable that `apply` branches on, and `lo`, `hi` are the numbers of earlier steps in this list. Step `lo` must
  be for the pair that `a`, `b` become once `v` is false, and its `r` must be what `r` becomes. "Becomes" is: the node below on that
  side, if the node tests `v`; else the node itself. The same for `hi` with true.
- The last step is for the two roots, and its `r` is the root of the new diagram.

This is the computed table of `apply`, in the order in which its entries are finished. There is no step for the cases that a BDD
package short-cuts, such as `and(x, 1) = x`: the two diagrams have separate lists, so these pairs need steps too.

### Steps of `ddCofactor`

A step is `[a, r, lo, hi]`: node `r` of the new diagram stands for node `a` of `x`.

- `a < 2`: `r == a`.
- `a` tests `v`: `r` is the `r` of step `hi` (for `hi` true) or of step `lo`, which is the step for the node below `a` on that side.
  Both numbers must be earlier steps; the one that is not used can be the same as the other.
- else: `lo` and `hi` are the steps for the two nodes below `a`, and their `r` are the two nodes below `r`, or `r` itself if `r` does
  not test the variable of `a` (a reduced node).
- The last step is for the root of `x`.

## Rules that the checker enforces

- `ddClause`: `o` has each place of the clause. A clause with the same variable twice gives a chain that tests it twice; `ddCount`
  refuses such a diagram, so leave tautologies out (`whole` accepts that) and remove repeated literals before.
- `ddAnd`: a variable that is hidden in one relation is not a variable of the other. So a variable is taken out only after all
  clauses with it are in.
- `ddCount`: no hidden variable is shown; each node tests a shown variable of `x`; along each edge the rank grows;
  `counts[0] == 0`, `counts[1] == 2^(number of shown variables of x)`, and `2 * counts[i] == counts[lo] + counts[hi]`.
  So every variable that is not shown must have been taken out with `ddExists` before the count.
- For `whole`, the component must have all variables: use `ddTrue` for those that are in no clause, and `ddAnd` it in.

## Cost

Each step takes a fixed number of look-ups. `ddExists` compares the node list of `x` with those in the two cofactors, which is linear.
The numbers in `counts` have as many bits as there are shown variables.

## Example

`examples/diagrams.cert` with `examples/diagrams.cnf`: clauses `1 2` and `-2 3`, shown 1 and 3, count 3. Refused, in `tests/`:
`diagrams-count.cert` (a wrong count), `diagrams-step.cert` (a wrong step), `diagrams-shown.cert` (a shown variable was taken out),
`diagrams-early.cert` (a variable was taken out before all its clauses were in).

## Not there

No weights. No `or` of two relations for different clauses (a union). A relation is for clauses of the formula as it is, not for a
component below decisions of the search.
