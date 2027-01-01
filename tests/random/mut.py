# Changes one number or truth value in a right certificate that one of the gen_*.py here writes. The checker must refuse it, or still
# give the right count: all that it prints is "same count" or "refused".
# python3 tests/random/mut.py SEED N OUTDIR gen_tables [BINARY]     from the top of the repository, after tests/run.sh
# BINARY is ".lake/build/bin/check --invariants" if left out; ".lake/build/bin/check-tables" is the checker with the proof.
# LIB=ganak in the environment: the certificates name that library in place of their own. Then BINARY can be check-ganak.
import random, re, subprocess, sys, collections
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import importlib
generator = importlib.import_module(sys.argv[4])
binary = sys.argv[5].split() if len(sys.argv) > 5 else [".lake/build/bin/check", "--invariants"]
rnd = random.Random(int(sys.argv[1])); N = int(sys.argv[2]); out = sys.argv[3]
res = collections.Counter()
for it in range(N):
    n = rnd.randint(1, 4); m = rnd.randint(1, 4)
    cls = [[rnd.choice([-1, 1]) * v for v in rnd.sample(range(1, n+1), rnd.randint(1, min(3, n)))] for _ in range(m)]
    show = sorted(rnd.sample(range(1, n+1), rnd.randint(0, n)))
    c = generator.cert(n, cls, show, rnd)
    if isinstance(c, tuple):
        if not c[1]: continue
        c = c[0]
    lines = c.split("\n")
    if os.environ.get("LIB"): lines[0] = "library " + os.environ["LIB"]
    cand = [i for i, l in enumerate(lines) if i > 1 and ("literal list" in l or "literal int" in l or "literal bool" in l)]
    i = rnd.choice(cand)
    if "bool" in lines[i]:
        lines[i] = lines[i].replace("true", "X").replace("false", "true").replace("X", "false")
    else:
        head, val = lines[i].rsplit(" ", 1)
        nums = list(re.finditer(r"-?\d+", val))
        if not nums: continue
        k = rnd.choice(nums); new = int(k.group()) + rnd.choice([-2, -1, 1, 2])
        lines[i] = head + " " + val[:k.start()] + str(new) + val[k.end():]
    open(f"{out}/m.cert", "w").write("\n".join(lines)); open(f"{out}/m.input", "w").write(f"[[{n},{cls}],{show}]")
    proc = subprocess.run(binary + [f"{out}/m.cert", f"{out}/m.input"], capture_output=True, text=True)
    result = proc.stdout.strip()
    want = generator.brute(n, cls, show) if hasattr(generator, "brute") else len(generator.proj(n, cls, show))
    if proc.returncode == 0 and result in (f"ACCEPTED {want}", f"PROVEN {want}"):
        res["same count"] += 1
    elif proc.returncode == 1 and result.startswith("REJECTED "):
        res["refused"] += 1
    else:
        # Stop before the next iteration overwrites the failing input and certificate.
        sys.exit(f"case {it}, expected {want} or rejection, got {result!r} "
                 f"(exit {proc.returncode})\n{proc.stderr}See {out}/m.cert and {out}/m.input")
print(dict(res))
