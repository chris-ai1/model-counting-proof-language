# What Ganak writes for `tables`

`tables.lib` is for counting by tables (dynamic programming over a tree decomposition). This page says which lines Ganak has to write.
The library and all its functions are proven; `check-tables F.cert F.cnf` prints `PROVEN n`.

## The header

The first line is `library tables`, not `library arjun`. `tables` imports `arjun`, so all lines that Ganak writes today stay as they
are. `check-arjun` refuses such a certificate, and `check-tables` refuses one that says `library arjun`. When `ganak.lib` is there, which
imports all libraries, the line will be `library ganak`, and nothing else changes.

## The lines

After Arjun's part there is an entry for the formula that is counted (`F := formula P`) and one for its clauses (`D := start F`), as
today. `show` and `opt` are entries with the sets of shown and optional variables as numbers, bit `v` for variable `v`, as for `empty`.

    c := literal int 0                    which clause
    s := literal list(int) [1,2]          its scope: variables, ascending
    a := literal list(int) [0,1]          for each literal of the clause, the place of its variable in the scope
    t := leaf D show opt c s a

    s := literal list(int) [1,2,3]        the scope of the join: all variables of both scopes, ascending
    a := literal list(int) [0,1]          for each variable of the first scope, its place in the new one
    b := literal list(int) [1,2]          the same for the second
    t := join t1 t2 s a b

    k := literal int 1                    a place in the scope
    t := sumOut t k                       the variable there leaves; it is in opt
    t := anyOut t k                       the variable there leaves; it is not shown

    c := close t                          the scope is empty: a Component, as split and product give it

Entry `j` of a table is for the values where `scope[k]` is true iff bit `k` of `j` is set. Ganak does not write the numbers of a table:
the checker computes them. Ganak only has to give the order of the steps.

## Rules that the checker enforces

- Scopes are ascending, without repeats, and within `1..nvars`.
- `leaf`: the scope has all variables of the clause. It may have more. A variable that is in no clause must be in the scope of some
  leaf, or it is not counted.
- `join`: the new scope is exactly the union. Variables that both tables have taken in (also ones that have left) must be in both scopes.
  So a variable leaves only after all tables with it are joined: the running intersection property of a tree decomposition.
- `sumOut`: the variable is in `opt`. Without a projection, `show` and `opt` are all variables, and only `sumOut` is used.
- `anyOut`: the variable is not in `show`, and all shown variables that the table has taken in are still in its scope. So below a bag,
  hidden variables leave before shown ones. If a decomposition cannot do that, use the search for this part.
- `close`: the scope is empty.
- After `close`, the component is used as today. For the whole formula: `d := same F show`, then `whole c d P`. Parts of the formula that
  share no variable can each have their tables, with `product` of what `close` gives.

## Cost

A table with `w` variables in its scope has `2^w` numbers. `leaf` takes about `2^w` times the length of the clause, `join` about `2^w`
times `w`, `sumOut` and `anyOut` `2^w`. The checker never searches for a variable in a scope. Delete tables that are no longer used
(`delete t1 t2`), as for components.

## Examples

`examples/tables.cert` with `examples/tables.cnf`: 3 variables, clauses `1 2` and `-2 3`, count 4.

    library tables
    0 := literal Problem [[3,[[1,2],[-2,3]]],[1,2,3]]
    1 := formula 0
    2 := start 1
    3 := literal int 14
    4 := literal int 0
    5 := literal list(int) [1,2]
    6 := literal list(int) [0,1]
    7 := leaf 2 3 3 4 5 6
    8 := literal int 1
    9 := literal list(int) [2,3]
    10 := leaf 2 3 3 8 9 6
    11 := literal list(int) [1,2,3]
    12 := literal list(int) [1,2]
    13 := join 7 10 11 6 12
    14 := sumOut 13 8
    15 := sumOut 14 4
    16 := sumOut 15 4
    17 := close 16
    18 := same 1 3
    19 := whole 17 18 0

`examples/tables-projected.cert`: the same clauses, only 1 and 3 are shown, count 3. Entry 3 is `literal int 10`, and variable 2 leaves
first, with `14 := anyOut 13 8`.

Refused, in `tests/`: `tables-place.cert` (a wrong place in `at`), `tables-hidden.cert` (`sumOut` of a hidden variable),
`tables-order.cert` (a shown variable leaves before a hidden one), `tables-open.cert` (`close` with a scope).

## Not there

A table is for clauses of the formula as it is, and `close` gives a component without assumptions. So tables can count the whole
formula after Arjun, or parts of it that share no variable, but not a component below decisions of the search. Numbers have no weights.
