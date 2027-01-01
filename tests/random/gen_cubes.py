# Random small formulas, with a certificate for cubes.lib: hidden blocked clauses go out, and then 'cubes' says that the count is
# at most that of Q, the clauses over the shown variables that rule out what is in no model. The witnesses are from brute force, in
# random families, with cubes and literals that are as small as a random order of tries makes them. If Q leaves all, or all outside
# of one cube, 'covered' counts it, and the count must be that of brute force. If not, the certificate stops after 'reduce', and the
# checker must say that there is no answer.
# python3 tests/random/gen_cubes.py SEED N OUTDIR [BINARY [LIBRARY]]     from the top of the repository, after tests/run.sh
# BINARY is ".lake/build/bin/check --invariants" if left out; ".lake/build/bin/check-cubes" is the checker with the proof.
# MAXN=5 in the environment: at most 5 variables and not 6. --invariants takes minutes on some formulas with 6.
import random, itertools, subprocess, sys, collections
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_cover import models, proj, refute, J, blocked_drops, cover_lines
def witnesses(n, cls, show, rnd):
    """(cube, lits) for each shown assignment of a model that no earlier cube has, both made small."""
    hidden = [v for v in range(1, n+1) if v not in show]; out = []
    pm = sorted(proj(n, cls, show)); rnd.shuffle(pm)
    for x in pm:
        if any(all(x[show.index(abs(l))] == (l > 0) for l in cube) for cube, _ in out) and rnd.random() < 0.8: continue
        b = rnd.choice([b for b in models(n, cls) if tuple(b[v-1] for v in show) == x])
        lits = [v if b[v-1] else -v for v in range(1, n+1)]
        order = list(lits); rnd.shuffle(order)
        for l in order:
            if rnd.random() < 0.3: continue
            rest = [k for k in lits if k != l]
            if all(any(k in rest for k in c) for c in cls): lits = rest
        out.append(([l for l in lits if abs(l) in show], [l for l in lits if abs(l) in hidden]))
    return out
def families(cls, wits, rnd):
    """The witnesses in random families: base, place of a literal of the base in each clause or -1, and the rest of each witness."""
    groups = [[] for _ in range(rnd.randint(1, 3))]
    for w in wits: rnd.choice(groups).append(w)
    out = []
    for g in groups:
        base = [l for l in (g[0][1] if g else []) if all(l in w[1] for w in g) and rnd.random() < 0.7]
        places = []
        for c in cls:
            at = [p for p, l in enumerate(c) if l in base]
            places.append(rnd.choice(at) if at and rnd.random() < 0.8 else -1)
        out.append([base, places, [[cube, [l for l in lits if l not in base]] for cube, lits in g]])
    return out
def cert(n, cls, show, rnd, lib="cubes"):
    L = [f"library {lib}"]
    def add(s):
        L.append(f"{len(L)-1} := {s}"); return len(L)-2
    P = add("literal Problem " + J([[n, cls], show]))
    F = add(f"formula {P}"); D = add(f"start {F}"); X = add(f"index {D}")
    drops, rest = blocked_drops(n, cls, show, rnd) if rnd.random() < 0.7 else ([], cls)
    d = add(f"literal list(Drop) {J(drops)}"); R = add(f"hideBlocked {X} {P} {d}")
    S = add(f"left {R}"); F2 = add(f"formula {S}"); D2 = add(f"start {F2}")
    # Q: one clause for each way to set the shown variables that is in no model
    miss = sorted(set(itertools.product([False, True], repeat=len(show))) - proj(n, rest, show))
    ids = []; at = len(rest)
    for x in miss:
        st = refute(n, rest, [v if x[k] else -v for k, v in enumerate(show)])
        a = add(f"literal list(Rup) {J(st)}"); D2 = add(f"learn {D2} {a}"); at += len(st); ids.append(at - 1)
    qs = [[-v if x[k] else v for k, v in enumerate(show)] for x in miss]
    i = add(f"literal list(int) {J(ids)}"); sh = add(f"literal list(int) {J(show)}"); Q = add(f"pick {D2} {i} {sh}")
    a1 = add(f"follows {S} {D2} {Q} {i}")
    nn = add(f"literal int {n}"); e = add("literal list(Def) []"); a2 = add(f"define {Q} {nn} {e}")
    wits = witnesses(n, rest, show, rnd); fam = families(rest, wits, rnd)
    asked = qs + [[-l for l in w[0]] for f in fam for w in f[2]]
    st = refute(n, asked, [])
    f = add(f"literal list(Family) {J(fam)}"); g = add(f"literal Formula {J([n, asked])}"); U = add(f"start {g}")
    if st:
        a = add(f"literal list(Rup) {J(st)}"); U = add(f"learn {U} {a}")
    ee = add(f"literal int {len(asked) + len(st) - 1}")
    a3 = add(f"cubes {Q} {S} {f} {U} {ee}"); red = add(f"reduce {a1} {a2} {a3}")
    FQ = add(f"formula {Q}"); DQ = add(f"start {FQ}"); s = add(f"literal int {sum(1 << v for v in show)}")
    c = cover_lines(add, n, qs, show, DQ, s, Q, rnd)
    if c is None: return "\n".join(L) + "\n", False, len(wits)
    dd = add(f"same {FQ} {s}"); w = add(f"whole {c} {dd} {Q}"); b = add(f"back {red} {w}"); add(f"back {R} {b}")
    return "\n".join(L) + "\n", True, len(wits)
if __name__ == "__main__":
    rnd = random.Random(int(sys.argv[1])); N = int(sys.argv[2]); out = sys.argv[3]
    binary = sys.argv[4].split() if len(sys.argv) > 4 else [".lake/build/bin/check", "--invariants"]
    lib = sys.argv[5] if len(sys.argv) > 5 else "cubes"
    res = collections.Counter()
    for it in range(N):
        n = rnd.randint(1, int(os.environ.get("MAXN", "6"))); m = rnd.randint(1, 6)
        cls = [[rnd.choice([-1, 1]) * v for v in rnd.sample(range(1, n+1), rnd.randint(1, min(3, n)))] for _ in range(m)]
        show = sorted(rnd.sample(range(1, n+1), rnd.randint(0, n)))
        text, full, nw = cert(n, cls, show, rnd, lib)
        open(f"{out}/t.cert", "w").write(text); open(f"{out}/t.input", "w").write(J([[n, cls], show]))
        r = subprocess.run(binary + [f"{out}/t.cert", f"{out}/t.input"], capture_output=True, text=True).stdout.strip()
        want = len(proj(n, cls, show))
        if full and r in (f"ACCEPTED {want}", f"PROVEN {want}"): res["counted"] += 1
        elif not full and r == "REJECTED the last entry is not an answer for this input": res["only at most"] += 1
        else:
            print("MISMATCH", n, cls, show, r, want); sys.exit(1)
        res["witnesses"] += nw
    print(dict(res))
