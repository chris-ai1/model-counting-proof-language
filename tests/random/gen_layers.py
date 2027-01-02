# Random small formulas whose hidden variables are gates, with a certificate for layers.lib: as gen_horn.py, but the clauses
# go to several parts, and these are swept together (sweepStart, sweepStep, sweepSplit, sweepEnd, sweepCount).
# python3 tests/random/gen_layers.py SEED N OUTDIR [BINARY]     from the top of the repository, after tests/run.sh
# With LIB=ganak, the certificates name ganak.lib, which imports layers.lib: for .lake/build/bin/check-ganak.
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_horn
gen_horn.LAYERS = True
gen_horn.LIB = os.environ.get("LIB")
gen_horn.main()
