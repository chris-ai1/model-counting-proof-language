#!/bin/sh
# Builds everything, which checks the proofs, and runs the examples. Fails if one gives another result.
cd "$(dirname "$0")/.." && lake build ProofKit check check-count check-clauses check-components check-arjun check-simplify check-tables check-diagrams check-cover check-cubes check-ganak check-sat check-weights check-warjun check-scaled check-horn check-layers || exit 1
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
# A weight of a hidden variable does not count, as in Ganak: 2 has the weights 1 and 1.
both "[2, 0, 1]" warjun tests/whide.cert tests/whide.cnf
t "REJECTED tests/wtwice.cnf: two weights for the literal 1" check examples/weighted.cert tests/wtwice.cnf
t "REJECTED tests/wplain.cnf: there are weights, but a line 'c t' says that there are none" check examples/weighted.cert tests/wplain.cnf
t "REJECTED tests/wdiv.cnf: '1/0' is no weight" check examples/weighted.cert tests/wdiv.cnf
t "REJECTED tests/woptshow-twice.cnf: two lines 'c p optshow'" check examples/weighted.cert tests/woptshow-twice.cnf
# warjun: what Arjun does to a weighted problem (a unit, opposite variables, a variable in no clause, other shown variables), then
# the search. The second one also decides a hidden variable that a shown one determines, and counts what is left below the shown
# variables without weights (wany).
both "[35, -7, 24]" warjun examples/warjun.cert examples/warjun.cnf
both "[35, -7, 24]" warjun examples/warjun-any.cert examples/warjun.cnf
# A certificate of weights.lib is one of warjun.lib, if its first line says so; the checkers are for one library each.
t "REJECTED this checker is for another library, not 'warjun'" check-weights examples/warjun.cert examples/warjun.cnf
# The wrong literal of a unit, a variable that is in a clause as free, equal in place of opposite, wrong weights for the two,
# a variable that is hidden although its weights are not 1 and 1, a part with a shown variable as one without.
t "REJECTED 96 := wunit .. is refused" check-warjun tests/wunit-side.cert examples/warjun.cnf
t "REJECTED 66 := wfree .. is refused" check-warjun tests/wfree-used.cert examples/warjun.cnf
t "REJECTED 89 := wequal .. is refused" check-warjun tests/wequal-flip.cert examples/warjun.cnf
t "REJECTED 89 := wequal .. is refused" check-warjun tests/wequal-pair.cert examples/warjun.cnf
t "REJECTED 79 := wreproject .. is refused" check-warjun tests/wreproject-weight.cert examples/warjun.cnf
t "REJECTED 27 := wany .. is refused" check-warjun tests/wany-shown.cert examples/warjun.cnf
# A show list that is neither of the two of 'determined', a variable that is shown already, a show list without the variable, a
# unit whose literal has a weight that is not 1.
t "REJECTED 79 := wreproject .. is refused" check-warjun tests/wreproject-show.cert examples/warjun.cnf
t "REJECTED 67 := wfree .. is refused" check-warjun tests/wfree-twice.cert examples/warjun.cnf
t "REJECTED 66 := wfree .. is refused" check-warjun tests/wfree-show.cert examples/warjun.cnf
t "REJECTED 97 := wunit .. is refused" check-warjun tests/wunit-twice.cert examples/warjun.cnf
# The weight of the literal that is false in all models does not change the count, but it is part of the input.
t "REJECTED the last entry is not an answer for this input" check-warjun tests/wunit-other.cert examples/warjun.cnf
# Literals with the weight 0 (wzero): the count is that of the problem with unit clauses against them. The first certificate has
# Arjun's steps for that problem, the second one only the search, for the problem that wunits makes.
both "[3, 0, 14]" warjun examples/warjun-zero.cert examples/warjun-zero.cnf
both "[3, 0, 14]" warjun examples/warjun-zero-plain.cert examples/warjun-zero.cnf
# Unit clauses against other literals than the ones named, a literal whose weight is not 0, a literal of a hidden variable.
t "REJECTED 33 := wzero .. is refused" check-warjun tests/wzero-units.cert examples/warjun-zero.cnf
t "REJECTED 33 := wzero .. is refused" check-warjun tests/wzero-weight.cert examples/warjun-zero.cnf
t "REJECTED 33 := wzero .. is refused" check-warjun tests/wzero-hidden.cert examples/warjun-zero.cnf
# Arjun's steps that change the clauses (wmove), as Ganak writes them with --unicert: Arjun's certificate, one keep after the
# first follows, the search for Arjun's output with the weights of the input, and wmove at the end.
both "[21, 0, 8]" warjun examples/warjun-move.cert examples/warjun-move.cnf
# keep without one of the clauses of Arjun's output, or with one clause twice: then the clauses are not those of the output.
t "REJECTED 26 := wmove .. is refused" check-warjun tests/wmove-keep.cert examples/warjun-move.cnf
t "REJECTED 26 := wmove .. is refused" check-warjun tests/wmove-more.cert examples/warjun-move.cnf
# keep with a clause that D does not have. wmove with a reduction by a factor 2 (flips), with E about the clauses of Arjun's
# output, with c for other weights (scale), and with r that ends in a problem with more variables (chain).
t "REJECTED 6 := keep .. is refused" check-warjun tests/keep-range.cert examples/warjun-move.cnf
t "REJECTED 12 := wmove .. is refused" check-warjun tests/wmove-flip.cert tests/wmove-flip.cnf
t "REJECTED 29 := wmove .. is refused" check-warjun tests/wmove-formula.cert examples/warjun-move.cnf
t "REJECTED 27 := wmove .. is refused" check-warjun tests/wmove-weights.cert examples/warjun-move.cnf
t "REJECTED 28 := wmove .. is refused" check-warjun tests/wmove-nvars.cert examples/warjun-move.cnf
# Weights of hidden variables do not count: the certificate of warjun.cnf is one of whidden.cnf.
both "[35, -7, 24]" warjun examples/warjun.cert examples/whidden.cnf
# With weights, the variables of 'c p optshow' are shown too, as in Ganak, which prints 1 and 2/5 (tests/woptshow2.cnf also has a
# hidden variable with a weight). Without the line the count is 2, so the first certificate is none for that file.
both "[1, 0, 1]" weights tests/woptshow.cert tests/woptshow.cnf
both "[2, 0, 5]" weights tests/woptshow2.cert tests/woptshow2.cnf
t "REJECTED the last entry is not an answer for this input" check-weights tests/woptshow.cert tests/woptshow-none.cnf
# scaled: a line 'c MUST MULTIPLY BY f 0'. The count is f times the weighted count, with the factor of the input; the last line counts.
both "[-7, 147, 48]" scaled examples/factor.cert examples/factor.cnf
both "[0, 0, 3]" scaled tests/scaled-zero.cert tests/scaled-zero.cnf
both "[-28, 0, 12]" scaled tests/scaled-negative.cert tests/scaled-negative.cnf
# Another factor in the input; an input without a factor; a certificate of warjun.lib for an input with a factor.
t "REJECTED the last entry is not an answer for this input" check-scaled examples/factor.cert tests/scaled-factor.cnf
t "REJECTED the last entry is not an answer for this input" check-scaled examples/factor.cert examples/warjun.cnf
t "REJECTED the last entry is not an answer for this input" check-warjun examples/warjun.cert examples/factor.cnf
t "REJECTED this checker is for another library, not 'scaled'" check-warjun examples/factor.cert examples/factor.cnf
t "REJECTED tests/scaled-bad.cnf: a factor has to be 'c MUST MULTIPLY BY FACTOR 0'" check examples/factor.cert tests/scaled-bad.cnf
exit $bad
