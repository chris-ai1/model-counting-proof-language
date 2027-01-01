# Random small formulas, with a certificate for tables.lib. The count must be that of brute force.
# python3 tests/random/gen_tables.py SEED N OUTDIR [bad [BINARY]]     from the top of the repository, after tests/run.sh
# With "bad" in place of "ok", some certificates have a mistake, and the checker may refuse them, but never give another count.
# BINARY is ".lake/build/bin/check" if left out; ".lake/build/bin/check-tables" is the checker with the proof.
# LIB=ganak in the environment: the certificates name that library in place of tables. Then BINARY can be check-ganak.
import random, itertools, subprocess, sys, os
def brute(n, cls, show):
    seen = set()
    for bits in itertools.product([False, True], repeat=n):
        if all(any((bits[abs(l)-1] if l > 0 else not bits[abs(l)-1]) for l in c) for c in cls):
            seen.add(tuple(bits[v-1] for v in show))
    return len(seen)
def cert(n, cls, show, rnd, order_bad=False):
    L = ["library tables"]
    def add(s):
        L.append(f"{len(L)-1} := {s}"); return len(L)-2
    P = add("literal Problem " + f"[[{n},{[list(c) for c in cls]}],{show}]".replace(" ", ""))
    F = add(f"formula {P}")
    D = add(f"start {F}")
    S = sum(1 << v for v in show)
    s = add(f"literal int {S}")
    tabs = []
    free = [v for v in range(1, n+1) if not any(abs(l) == v for c in cls for l in c)]
    for i, c in enumerate(cls):
        vs = sorted(set(abs(l) for l in c) | (set(free) if i == 0 else set()) | set(rnd.sample(range(1, n+1), rnd.randint(0, 1))))
        at = [vs.index(abs(l)) for l in c]
        ii = add(f"literal int {i}")
        sc = add(f"literal list(int) {vs}".replace(", ", ","))
        a = add(f"literal list(int) {at}".replace(", ", ","))
        tabs.append((add(f"leaf {D} {s} {s} {ii} {sc} {a}"), vs))
    rnd.shuffle(tabs)
    t, vs = tabs[0]
    for u, ws in tabs[1:]:
        U = sorted(set(vs) | set(ws))
        sc = add(f"literal list(int) {U}".replace(", ", ","))
        a = add(f"literal list(int) {[U.index(v) for v in vs]}".replace(", ", ","))
        b = add(f"literal list(int) {[U.index(v) for v in ws]}".replace(", ", ","))
        t = add(f"join {t} {u} {sc} {a} {b}"); vs = U
    hidden = [v for v in vs if v not in show]; shown = [v for v in vs if v in show]
    rnd.shuffle(hidden); rnd.shuffle(shown)
    seq = hidden + shown
    if order_bad: rnd.shuffle(seq)
    for v in seq:
        k = add(f"literal int {vs.index(v)}")
        t = add(f"{'sumOut' if v in show else 'anyOut'} {t} {k}")
        vs = [w for w in vs if w != v]
    c = add(f"close {t}")
    d = add(f"same {F} {s}")
    add(f"whole {c} {d} {P}")
    return "\n".join(L) + "\n"
if __name__ == "__main__":
    rnd = random.Random(int(sys.argv[1])); N = int(sys.argv[2]); out = sys.argv[3]; bad = len(sys.argv) > 4 and sys.argv[4] == "bad"
    ok = 0; refused = 0
    for it in range(N):
        n = rnd.randint(1, 5); m = rnd.randint(1, 5)
        cls = [[rnd.choice([-1, 1]) * rnd.randint(1, n) for _ in range(rnd.randint(1, 3))] for _ in range(m)]
        show = sorted(rnd.sample(range(1, n+1), rnd.randint(0, n)))
        open(f"{out}/t.cert", "w").write(cert(n, cls, show, rnd, bad).replace("library tables", "library " + os.environ.get("LIB", "tables"), 1))
        open(f"{out}/t.input", "w").write(f"[[{n},{cls}],{show}]")
        r = subprocess.run([sys.argv[5] if len(sys.argv) > 5 else ".lake/build/bin/check", "--invariants", f"{out}/t.cert", f"{out}/t.input"], capture_output=True, text=True).stdout.strip()
        want = brute(n, cls, show)
        if r in (f"ACCEPTED {want}", f"PROVEN {want}"): ok += 1
        elif bad and r.startswith("REJECTED") and "is refused" in r: refused += 1
        else:
            print("MISMATCH", n, cls, show, r, want); sys.exit(1)
    print("ok", ok, "refused", refused)
