#!/bin/sh
# Builds everything, which checks the proofs, and runs the examples. Fails if one gives another result.
cd "$(dirname "$0")/.." && lake build ProofKit check check-count check-clauses check-components check-arjun check-simplify check-tables check-diagrams check-cover check-cubes check-ganak check-sat check-weights check-horn check-layers || exit 1
lake env lean tests/CompiledCover.lean || exit 1
bad=0
t() {
  want=$1; bin=$2; shift 2
  got=$(.lake/build/bin/$bin "$@")
  if [ "$got" = "$want" ]; then echo "ok    $bin $*: $got"; else echo "WRONG $bin $*: $got"; bad=1; fi
}
# Both say the same, but only the second one has the proof.
both() {
  n=$1; lib=$2; shift 2
  t "ACCEPTED $n" check "$@"
  t "PROVEN $n" check-$lib "$@"
}
both 24 count examples/five.cert examples/five.input
both 4 clauses examples/shared.cert examples/shared.input
both 21 components examples/components.cert examples/components.input
both 21 components --invariants examples/components.cert examples/components.input
both 22 arjun examples/arjun.cert examples/arjun.input
both 22 arjun --invariants examples/arjun.cert examples/arjun.input
both 8 arjun examples/projected.cert examples/projected.input
both "[[[6, [[1, -3], [4, 3]]], [1, 3, 4]], 1]" simplify --invariants examples/simplify.cert examples/simplify.input
both 4 tables examples/tables.cert examples/tables.input
both 4 tables --invariants examples/tables.cert examples/tables.input
both 3 tables examples/tables-projected.cert examples/tables-projected.input
both 3 tables --invariants examples/tables-projected.cert examples/tables-projected.input
# The same inputs as DIMACS files
both 21 components examples/components.cert examples/parts.cnf
both 22 arjun examples/arjun.cert examples/arjun.cnf
both 8 arjun examples/projected.cert examples/projected.cnf
both "[[[6, [[1, -3], [4, 3]]], [1, 3, 4]], 1]" simplify examples/simplify.cert examples/simplify.cnf
both 4 tables examples/tables.cert examples/tables.cnf
both 3 tables examples/tables-projected.cert examples/tables-projected.cnf
both "[true, [1, 2, 3, 4]]" sat examples/sat.cert examples/sat.input
both "[true, [1, 2, 3, 4]]" sat --invariants examples/sat.cert examples/sat.input
both "[false, []]" sat examples/unsat.cert examples/unsat.input
both "[false, []]" sat --invariants examples/unsat.cert examples/unsat.input
t "REJECTED 4 := derive .. is refused" check-sat tests/pivot.cert examples/unsat.input
t "REJECTED the last entry is not an answer for this input" check examples/five.cert examples/shared.input
t "REJECTED 6 := permute .. is refused" check tests/refused.cert tests/broken.input
t "REJECTED 3 := define .. is refused" check tests/hole.cert tests/hole.input
t "REJECTED 3 := define .. is refused" check-arjun tests/hole.cert tests/hole.input
t "REJECTED 5 := flips .. is refused" check-arjun tests/flip.cert tests/hole.input
t "REJECTED 8 := imply .. is refused" check-components tests/chosen.cert tests/hole.input
# Without addresses, and with data inside of calls
both 24 count tests/short.cert examples/five.input
t "REJECTED 2 := free .. is refused" check-count tests/again.cert examples/five.input
t "REJECTED tests/far.cert, line 3: there is no entry -2" check-count tests/far.cert examples/five.input
t "REJECTED 0 := free .. is refused" check-count tests/data.cert examples/five.input
# Compressed, and cut off
tmp=$(mktemp -d)
gzip -c examples/arjun.cert > "$tmp/a"
both 22 arjun "$tmp/a" examples/arjun.cnf
(cat examples/arjun.cert; echo '# cut off'; seq 99999) | gzip -c | head -c 9000 > "$tmp/b"
.lake/build/bin/check-arjun "$tmp/b" examples/arjun.cnf 2> /dev/null | grep -q '^REJECTED' && echo "ok    cut off" || { echo "WRONG cut off"; bad=1; }
rm -r "$tmp"
# Tables: a wrong place for a variable; a hidden variable that is added up; a shown variable that left too early; a table that is not done.
t "REJECTED 7 := leaf .. is refused" check-tables tests/tables-place.cert examples/tables.input
t "REJECTED 14 := sumOut .. is refused" check-tables tests/tables-hidden.cert examples/tables-projected.input
t "REJECTED 15 := anyOut .. is refused" check-tables tests/tables-order.cert examples/tables-projected.input
t "REJECTED 16 := close .. is refused" check-tables tests/tables-open.cert examples/tables-projected.input
t "REJECTED the library 'arjun' is not the one that is proven" check-tables examples/arjun.cert examples/arjun.input
# Diagrams: a wrong count; a wrong step; a shown variable that was taken out; a variable taken out too early.
both 3 diagrams --invariants examples/diagrams.cert examples/diagrams.cnf
both 3 diagrams examples/diagrams.cert examples/diagrams.input
t "REJECTED 30 := ddCount .. is refused" check-diagrams tests/diagrams-count.cert examples/diagrams.input
t "REJECTED 16 := ddAnd .. is refused" check-diagrams tests/diagrams-step.cert examples/diagrams.input
t "REJECTED 30 := ddCount .. is refused" check-diagrams tests/diagrams-shown.cert examples/diagrams.input
t "REJECTED 27 := ddAnd .. is refused" check-diagrams tests/diagrams-early.cert examples/diagrams.input
t "REJECTED the library 'components' is not the one that is proven" check-diagrams examples/components.cert examples/components.input
# Cover: a shown pivot; a reason that does not fit its clause; a cube that is not claimed.
both 3 cover --invariants examples/cover.cert examples/cover.cnf
both 3 cover examples/cover.cert examples/cover.input
t "REJECTED 5 := hideBlocked .. is refused" check-cover tests/cover-pivot.cert examples/cover.input
t "REJECTED 22 := covered .. is refused" check-cover tests/cover-why.cert examples/cover.input
t "REJECTED 22 := covered .. is refused" check-cover tests/cover-all.cert examples/cover.input
t "REJECTED the library 'arjun' is not the one that is proven" check-cover examples/arjun.cert examples/arjun.cnf
# Cubes: a place that is not a literal of the base; a witness that leaves a clause false; a cube with a hidden variable; a witness
# that sets a shown variable; one that is against its base; a question that has not all cubes.
both 3 cubes --invariants examples/cubes.cert examples/cover.cnf
both 3 cubes examples/cubes.cert examples/cover.input
t "REJECTED 25 := cubes .. is refused" check-cubes tests/cubes-place.cert examples/cover.input
t "REJECTED 25 := cubes .. is refused" check-cubes tests/cubes-open.cert examples/cover.input
t "REJECTED 25 := cubes .. is refused" check-cubes tests/cubes-hidden.cert examples/cover.input
t "REJECTED 25 := cubes .. is refused" check-cubes tests/cubes-shown.cert examples/cover.input
t "REJECTED 25 := cubes .. is refused" check-cubes tests/cubes-both.cert examples/cover.input
t "REJECTED 25 := cubes .. is refused" check-cubes tests/cubes-question.cert examples/cover.input
t "REJECTED the library 'cover' is not the one that is proven" check-cubes examples/cover.cert examples/cover.cnf
# Horn, with the invariant of every entry evaluated and without. Wrong: a fact with another node; a fixed literal that is not; a gate that
# is not the one; a test whose part is not bad enough; a covered clause at another place; a literal that is not true; an upper function
# that is too small; a relation with another root.
both 4 horn --invariants examples/horn.cert examples/horn.input
both 4 horn examples/horn.cert examples/horn.input
t "REJECTED 13 := hornFacts .. is refused" check-horn tests/horn-fact.cert examples/horn.input
t "REJECTED 27 := hornFix .. is refused" check-horn tests/horn-fix.cert examples/horn.input
t "REJECTED 32 := hornForce .. is refused" check-horn tests/horn-force.cert examples/horn.input
t "REJECTED 20 := hornClause .. is refused" check-horn tests/horn-clause.cert examples/horn.input
t "REJECTED 63 := hornCovered .. is refused" check-horn tests/horn-covered.cert examples/horn.input
t "REJECTED 77 := hornTrue .. is refused" check-horn tests/horn-true.cert examples/horn.input
t "REJECTED 54 := hornUpper .. is refused" check-horn tests/horn-upper.cert examples/horn.input
t "REJECTED 86 := hornRelation .. is refused" check-horn tests/horn-relation.cert examples/horn.input
# hornStart: a shown gate, a gate that is no variable, a gate twice in the order, a forcing clause with two forced literals, two
# gates that wait for each other. Then a node that tests a gate, a wrong fact, a part that is not there, a part joined with itself.
for f in shown gates twice both cycle; do t "REJECTED 9 := hornStart .. is refused" check-horn tests/horn-$f.cert examples/horn.input; done
t "REJECTED 11 := hornGrow .. is refused" check-horn tests/horn-grow.cert examples/horn.input
t "REJECTED 23 := hornExclude .. is refused" check-horn tests/horn-exclude.cert examples/horn.input
t "REJECTED 56 := hornPart .. is refused" check-horn tests/horn-part.cert examples/horn.input
t "REJECTED 69 := hornJoin .. is refused" check-horn tests/horn-join.cert examples/horn.input
t "REJECTED 82 := hornWiden .. is refused" check-horn tests/horn-widen.cert examples/horn.input
t "REJECTED the library 'diagrams' is not the one that is proven" check-horn examples/diagrams.cert examples/diagrams.input
# Layers: a state at the place of another one; an order that is not that of the diagrams.
both 3 layers --invariants examples/layers.cert examples/layers.input
both 3 layers examples/layers.cert examples/layers.input
t "REJECTED 155 := sweepStep .. is refused" check-layers tests/layers-step.cert examples/layers.input
t "REJECTED 152 := sweepStart .. is refused" check-layers tests/layers-order.cert examples/layers.input
# sweepEnd before the end, sweepCount with a chunk left, a wrong step after a split
t "REJECTED 161 := sweepEnd .. is refused" check-layers tests/layers-end.cert examples/layers.input
t "REJECTED 165 := sweepCount .. is refused" check-layers tests/layers-count.cert examples/layers.input
t "REJECTED 160 := sweepStep .. is refused" check-layers tests/layers-split.cert examples/layers.input
t "REJECTED the library 'horn' is not the one that is proven" check-layers examples/horn.cert examples/horn.input
# ganak.lib has all of them: the same certificates under its name, and one that uses a table and a diagram for two parts of a formula.
both 6 ganak --invariants examples/ganak.cert examples/ganak.cnf
both 6 ganak examples/ganak.cert examples/ganak.input
both 4 ganak tests/ganak-tables.cert examples/tables.cnf
both 3 ganak tests/ganak-diagrams.cert examples/diagrams.cnf
both 3 ganak tests/ganak-cover.cert examples/cover.cnf
both 3 ganak tests/ganak-cubes.cert examples/cover.cnf
both 3 ganak tests/ganak-layers.cert examples/layers.input
both 3 ganak --invariants tests/ganak-layers.cert examples/layers.input
# Its proof is that of its imports, carried over to new numbers of functions. So the wrong certificates are refused under its name too.
t "REJECTED 16 := close .. is refused" check-ganak tests/ganak-tables-open.cert examples/tables-projected.input
t "REJECTED 16 := ddAnd .. is refused" check-ganak tests/ganak-diagrams-step.cert examples/diagrams.input
t "REJECTED 30 := ddCount .. is refused" check-ganak tests/ganak-diagrams-count.cert examples/diagrams.input
t "REJECTED 5 := hideBlocked .. is refused" check-ganak tests/ganak-cover-pivot.cert examples/cover.input
t "REJECTED 22 := covered .. is refused" check-ganak tests/ganak-cover-why.cert examples/cover.input
t "REJECTED 25 := cubes .. is refused" check-ganak tests/ganak-cubes-open.cert examples/cover.input
t "REJECTED 25 := cubes .. is refused" check-ganak tests/ganak-cubes-question.cert examples/cover.input
t "REJECTED 155 := sweepStep .. is refused" check-ganak tests/ganak-layers-step.cert examples/layers.input
t "REJECTED the library 'cover' is not the one that is proven" check-ganak examples/cover.cert examples/cover.cnf
# Certificates can call all functions, but what a helper returns is no Component, whatever it says.
both 3 components tests/meaning.cert tests/helper.input
t "REJECTED 10 := whole .. is refused" check-components tests/helper.cert tests/helper.input
# A library with a mistake: no proof, so no PROVEN.
t "ACCEPTED 3" check --libraries tests tests/broken.cert tests/broken.input
t "REJECTED this checker is for another library, not 'broken'" check-count tests/broken.cert tests/broken.input
t "REJECTED the library 'components' is not the one that is proven" check-arjun examples/components.cert examples/components.input
t "REJECTED there is no library 'broken'" check tests/broken.cert tests/broken.input
t "REJECTED cnf.lib: the library has no 'answer'" check tests/base.cert tests/broken.input
# Imports: a library that two others share is read once; clashes of names, two answers and circles are errors.
t "ACCEPTED 22" check --libraries tests tests/diamond.cert examples/arjun.cnf
t "REJECTED open.lib, the imported libraries have different answers, so 'answer' has to name one" check --libraries tests tests/open.cert examples/arjun.cnf
t "REJECTED clash.lib, sat.lib, line 59: 'start' exists already" check --libraries tests tests/clash.cert examples/arjun.cnf
t "REJECTED loop.lib, line 1: 'loop' imports itself" check --libraries tests tests/loop.cert examples/arjun.cnf
t "REJECTED late.lib, line 5: 'import' has to come first" check --libraries tests tests/late.cert examples/arjun.cnf
# Weights: rational, decimal and complex ones, with and without projection. The count is (re + im i) / den as [re, im, den].
both "[10, 0, 21]" weights examples/weighted.cert examples/weighted.cnf
both "[10, 0, 21]" weights --invariants examples/weighted.cert examples/weighted.cnf
both "[59, -51, 40]" weights examples/complex.cert examples/complex.cnf
both "[59, -51, 40]" weights --invariants examples/complex.cert examples/complex.cnf
both "[21, 0, 10]" weights examples/wprojected.cert examples/wprojected.cnf
both "[10, 0, 3]" weights --invariants examples/scaled.cert examples/scaled.cnf
# A wrong number, a wrong pair of scaled weights, a denominator 0, a shown literal as 'chosen', a decision on a hidden variable.
t "REJECTED 14 := wsame .. is refused" check-weights tests/wsame.cert examples/weighted.cnf
t "REJECTED 19 := scale .. is refused" check-weights tests/wscale.cert examples/scaled.cnf
t "REJECTED 21 := renumber .. is refused" check-weights tests/wzero.cert examples/scaled.cnf
t "REJECTED 9 := wimply .. is refused" check-weights tests/wchosen.cert examples/weighted.cnf
t "REJECTED 17 := wsplit .. is refused" check-weights tests/whidden.cert examples/wprojected.cnf
# The weights are part of the input: a certificate for other weights is none for this file.
t "REJECTED the last entry is not an answer for this input" check-weights examples/weighted.cert examples/scaled.cnf
t "REJECTED the library 'components' is not the one that is proven" check-weights examples/components.cert examples/parts.cnf
# Weighted files that the reader refuses.
t "REJECTED tests/whide.cnf: 'c p weight': variable 2 is not shown" check examples/weighted.cert tests/whide.cnf
t "REJECTED tests/wtwice.cnf: two weights for the literal 1" check examples/weighted.cert tests/wtwice.cnf
t "REJECTED tests/wplain.cnf: there are weights, but a line 'c t' says that there are none" check examples/weighted.cert tests/wplain.cnf
t "REJECTED tests/wdiv.cnf: '1/0' is no weight" check examples/weighted.cert tests/wdiv.cnf
exit $bad
