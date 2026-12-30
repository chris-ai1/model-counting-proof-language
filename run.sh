#!/bin/sh
# Builds everything, which checks the proofs, and runs the examples. Fails if one gives another result.
cd "$(dirname "$0")" && lake build || exit 1
bad=0
t() {
  want=$1; shift
  got=$(.lake/build/bin/check "$@")
  if [ "$got" = "$want" ]; then echo "ok    $*: $got"; else echo "WRONG $*: $got"; bad=1; fi
}
e=examples
t "PROVEN 24" $e/five.cert $e/five.input
t "PROVEN 4" $e/shared.cert $e/shared.input
t "REJECTED the last entry is not an answer for this input" $e/five.cert $e/shared.input
t "REJECTED 6 := permute .. is refused" $e/refused.cert $e/broken.input
t "REJECTED library 'broken' has no proof" $e/broken.cert $e/broken.input
t "UNPROVEN 3" --unproven $e/broken.cert $e/broken.input
t "PROVEN 21" $e/parts.cert $e/parts.input
t "PROVEN 21" --invariants $e/parts.cert $e/parts.input
t "PROVEN 22" $e/arjun.cert $e/arjun.input
t "PROVEN 22" --invariants $e/arjun.cert $e/arjun.input
t "REJECTED 4 := reduce .. is refused" $e/hole.cert $e/hole.input
exit $bad
