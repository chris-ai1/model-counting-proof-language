#!/bin/sh
# Builds everything, which checks the proofs, and runs the examples. Fails if one gives another result.
cd "$(dirname "$0")" && lake build check check-count check-clauses check-parts check-arjun || exit 1
bad=0
t() {
  want=$1; bin=$2; shift 2
  got=$(.lake/build/bin/$bin "$@")
  if [ "$got" = "$want" ]; then echo "ok    $bin $*: $got"; else echo "WRONG $bin $*: $got"; bad=1; fi
}
e=examples
# Both say the same, but only the second one has the proof.
both() {
  n=$1; lib=$2; shift 2
  t "ACCEPTED $n" check "$@"
  t "PROVEN $n" check-$lib "$@"
}
both 24 count $e/five.cert $e/five.input
both 4 clauses $e/shared.cert $e/shared.input
both 21 parts $e/parts.cert $e/parts.input
both 21 parts --invariants $e/parts.cert $e/parts.input
both 22 arjun $e/arjun.cert $e/arjun.input
both 22 arjun --invariants $e/arjun.cert $e/arjun.input
t "REJECTED the last entry is not an answer for this input" check $e/five.cert $e/shared.input
t "REJECTED 6 := permute .. is refused" check $e/refused.cert $e/broken.input
t "REJECTED 4 := reduce .. is refused" check $e/hole.cert $e/hole.input
t "REJECTED 4 := reduce .. is refused" check-arjun $e/hole.cert $e/hole.input
# A library with a mistake: no proof, so no PROVEN.
t "ACCEPTED 3" check $e/broken.cert $e/broken.input
t "REJECTED this checker is for another library, not 'broken'" check-count $e/broken.cert $e/broken.input
t "REJECTED the library 'parts' is not the one that is proven" check-arjun $e/parts.cert $e/parts.input
exit $bad
