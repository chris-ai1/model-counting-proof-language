# Random small formulas, with a certificate for cover.lib: hidden blocked clauses go out, and then 'covered' counts, if all ways to set
# the shown variables are part of a model, or all outside of one cube. The count must be that of brute force. If 'covered' does not
# fit, the certificate stops after hideBlocked, and the checker must say that there is no answer.
# python3 tests/random/gen_cover.py SEED N OUTDIR [BINARY [LIBRARY]]     from the top of the repository, after tests/run.sh
# BINARY is ".lake/build/bin/check --invariants" if left out; ".lake/build/bin/check-cover" is the checker with the proof.
# BCE=0.5 in the environment: take blocked clauses out in only half of the cases.
import random, itertools, subprocess, sys, collections
def models(n, cls):
    for bits in itertools.product([False, True], repeat=n):
        if all(any((bits[abs(l)-1] if l > 0 else not bits[abs(l)-1]) for l in c) for c in cls): yield bits
def proj(n, cls, show): return set(tuple(b[v-1] for v in show) for b in models(n, cls))
def refute(n, clauses, assumptions):
    """RUP steps that end with the negation of the assumptions. None if there is a model."""
    cls = [list(c) for c in clauses]; steps = []
    def rec(dec):
        val = {}
        for l in assumptions + dec:
            if val.get(abs(l), l > 0) != (l > 0): 
                return None  # contradictory assumptions: not used
            val[abs(l)] = l > 0
        hints = []; changed = True
        while changed:
            changed = False
            for i, c in enumerate(cls):
                free = [l for l in c if abs(l) not in val]; true = any(val.get(abs(l)) == (l > 0) for l in c)
                if true: continue
                if not free:
                    hints.append(i); cls.append([-l for l in assumptions + dec]); steps.append((cls[-1], hints)); return len(cls) - 1
                if len(set(free)) == 1:
                    val[abs(free[0])] = free[0] > 0; hints.append(i); changed = True
        un = [v for v in range(1, n+1) if v not in val]
        if not un: raise Sat()
        a = rec(dec + [un[0]]); b = rec(dec + [-un[0]])
        cls.append([-l for l in assumptions + dec]); steps.append((cls[-1], [a, b])); return len(cls) - 1
    rec([])
    return steps
class Sat(Exception): pass
import os
BCE = float(os.environ.get('BCE', '1'))
def J(x): return str(x).replace(" ", "").replace("(", "[").replace(")", "]").replace("True", "true").replace("False", "false")
def blocked_drops(n, cls, show, rnd):
    alive = set(range(len(cls))); drops = []
    progress = True
    while progress:
        progress = False
        order = list(alive); rnd.shuffle(order)
        for i in order:
            c = cls[i]
            for p, l in enumerate(c):
                if abs(l) in show: continue
                others = []; ok = True
                for j in sorted(alive):
                    if -l in cls[j]:
                        q = [k for k, x in enumerate(cls[j]) if -x in c and x != -l]
                        if not q: ok = False; break
                        others.append([j, rnd.choice(q)])
                if ok:
                    drops.append([i, p, others]); alive.discard(i); progress = True; break
            if progress: break
    return drops, [cls[i] for i in sorted(alive)]
def cover_lines(add, n, cls, show, D, s, P, rnd):
    """Lines for 'covered' on this problem, or None if it is not all, or all but one cube."""
    pm = proj(n, cls, show); allx = set(itertools.product([False, True], repeat=len(show)))
    miss = allx - pm
    some = bool(miss); reject = []
    if some:
        fixed = [k for k in range(len(show)) if len(set(x[k] for x in miss)) == 1]
        if len(miss) != 1 << (len(show) - len(fixed)): return None
        x0 = next(iter(miss)); reject = [show[k] if x0[k] else -show[k] for k in fixed]
    hidden = [v for v in range(1, n+1) if v not in show]
    wit = []
    for x in sorted(pm):
        if any(all(any(((l > 0) == (x[show.index(abs(l))] if abs(l) in show else w[abs(l)])) for l in c) for c in cls) for w in wit): continue
        b = next(b for b in models(n, cls) if tuple(b[v-1] for v in show) == x)
        wit.append({v: b[v-1] for v in hidden})
    m = len(cls); r = len(wit); G = []; why = []
    if some: G.append([-l for l in reject]); why.append([0, 0, 0, 0])
    for j, w in enumerate(wit):
        first = n + 1 + j * m
        G.append([first + c for c in range(m)]); why.append([1, j, 0, 0])
        for c in range(m):
            for p, l in enumerate(cls[c]):
                if abs(l) in show: G.append([-(first + c), -l]); why.append([3, j, c, p])
                elif w[abs(l)] == (l > 0): G.append([-(first + c)]); why.append([2, j, c, p])
    at = 0
    if some:
        st = refute(n, cls, reject)
        a = add(f"literal list(Rup) {J(st)}"); D = add(f"learn {D} {a}"); at = len(cls) + len(st) - 1
    st = refute(n + r * m, G, [])
    g = add(f"literal Formula {J([n + r * m, G])}"); U = add(f"start {g}")
    a = add(f"literal list(Rup) {J(st)}"); U = add(f"learn {U} {a}")
    so = add(f"literal bool {J(some)}"); rj = add(f"literal list(int) {J(reject)}"); aa = add(f"literal int {at}")
    ws = add(f"literal list(list(int)) {J([[v if w[v] else -v for v in hidden] for w in wit])}")
    wy = add(f"literal list(Why) {J(why)}"); ee = add(f"literal int {len(G) + len(st) - 1}")
    return add(f"covered {D} {s} {s} {so} {rj} {aa} {ws} {U} {wy} {ee}")
def cert(n, cls, show, rnd, lib="cover"):
    L = [f"library {lib}"]
    def add(s):
        L.append(f"{len(L)-1} := {s}"); return len(L)-2
    P = add("literal Problem " + J([[n, cls], show]))
    F = add(f"formula {P}"); D = add(f"start {F}"); X = add(f"index {D}")
    drops, rest = blocked_drops(n, cls, show, rnd) if rnd.random() < BCE else ([], cls)
    d = add(f"literal list(Drop) {J(drops)}"); R = add(f"hideBlocked {X} {P} {d}")
    Q = add(f"left {R}"); F2 = add(f"formula {Q}"); D2 = add(f"start {F2}")
    s = add(f"literal int {sum(1 << v for v in show)}")
    c = cover_lines(add, n, rest, show, D2, s, Q, rnd)
    if c is None: return "\n".join(L) + "\n", False, len(drops)
    dd = add(f"same {F2} {s}"); w = add(f"whole {c} {dd} {Q}"); add(f"back {R} {w}")
    return "\n".join(L) + "\n", True, len(drops)
if __name__ == "__main__":
    rnd = random.Random(int(sys.argv[1])); N = int(sys.argv[2]); out = sys.argv[3]
    binary = sys.argv[4].split() if len(sys.argv) > 4 else [".lake/build/bin/check", "--invariants"]
    lib = sys.argv[5] if len(sys.argv) > 5 else "cover"
    res = collections.Counter()
    for it in range(N):
        n = rnd.randint(1, 5); m = rnd.randint(1, 5)
        cls = [[rnd.choice([-1, 1]) * v for v in rnd.sample(range(1, n+1), rnd.randint(1, min(3, n)))] for _ in range(m)]
        show = sorted(rnd.sample(range(1, n+1), rnd.randint(0, n)))
        text, full, nd = cert(n, cls, show, rnd, lib)
        open(f"{out}/t.cert", "w").write(text); open(f"{out}/t.input", "w").write(J([[n, cls], show]))
        r = subprocess.run(binary + [f"{out}/t.cert", f"{out}/t.input"], capture_output=True, text=True).stdout.strip()
        want = len(proj(n, cls, show))
        if full and r in (f"ACCEPTED {want}", f"PROVEN {want}"): res["counted"] += 1
        elif not full and r == "REJECTED the last entry is not an answer for this input": res["only blocked clauses"] += 1
        else:
            print("MISMATCH", n, cls, show, r, want); sys.exit(1)
        res["drops"] += nd
    print(dict(res))
