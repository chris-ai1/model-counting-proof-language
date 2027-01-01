# Random small formulas, with a certificate for diagrams.lib that a small BDD package writes. The count must be that of brute force.
# python3 tests/random/gen_dd.py SEED N OUTDIR [BINARY [LIBRARY]]     from the top of the repository, after tests/run.sh
# BINARY is ".lake/build/bin/check --invariants" if left out; ".lake/build/bin/check-diagrams" is the checker with the proof.
import random, itertools, subprocess, sys
def brute(n, cls, show):
    seen = set()
    for bits in itertools.product([False, True], repeat=n):
        if all(any((bits[abs(l)-1] if l > 0 else not bits[abs(l)-1]) for l in c) for c in cls):
            seen.add(tuple(bits[v-1] for v in show))
    return len(seen)
class Dd:
    def __init__(self):
        self.nodes = [(0,0,0),(0,0,0)]; self.uniq = {}
    def mk(self, v, lo, hi):
        if lo == hi: return lo
        k = (v, lo, hi)
        if k not in self.uniq:
            self.uniq[k] = len(self.nodes); self.nodes.append(k)
        return self.uniq[k]
def below(nodes, a, v, hi):
    d = nodes[a]
    return (d[2] if hi else d[1]) if d[0] == v else a
def combine(xs, rx, ys, ry, rank, both):
    out = Dd(); steps = []; memo = {}
    def rec(a, b):
        if (a, b) in memo: return memo[(a, b)]
        if both and (a == 0 or b == 0): s = (a, b, 0, 0, 0, 0)
        elif both and a == 1 and b == 1: s = (a, b, 0, 1, 0, 0)
        elif not both and (a == 1 or b == 1): s = (a, b, 0, 1, 0, 0)
        elif not both and a == 0 and b == 0: s = (a, b, 0, 0, 0, 0)
        else:
            v = min([xs[a][0]] * (a >= 2) + [ys[b][0]] * (b >= 2), key=lambda u: rank[u])
            lo = rec(below(xs, a, v, False), below(ys, b, v, False)); hi = rec(below(xs, a, v, True), below(ys, b, v, True))
            s = (a, b, v, out.mk(v, steps[lo][3], steps[hi][3]), lo, hi)
        steps.append(s); memo[(a, b)] = len(steps) - 1
        return memo[(a, b)]
    k = rec(rx, ry)
    assert k == len(steps) - 1
    return out.nodes, steps[k][3], steps
def cofactor(xs, rx, v, hi):
    out = Dd(); steps = []; memo = {}
    def rec(a):
        if a in memo: return memo[a]
        if a < 2: s = (a, a, 0, 0)
        else:
            e = xs[a]
            if e[0] == v:
                c = rec(e[2] if hi else e[1]); s = (a, steps[c][1], c, c)
            else:
                lo = rec(e[1]); h = rec(e[2]); s = (a, out.mk(e[0], steps[lo][1], steps[h][1]), lo, h)
        steps.append(s); memo[a] = len(steps) - 1
        return memo[a]
    k = rec(rx)
    return out.nodes, steps[k][1], steps
def lit(x): return str([list(t) for t in x]).replace(" ", "")
def cert(n, cls, show, rnd, lib="diagrams"):
    L = [f"library {lib}"]
    def add(s):
        L.append(f"{len(L)-1} := {s}"); return len(L)-2
    P = add("literal Problem " + f"[[{n},{[list(c) for c in cls]}],{show}]".replace(" ", ""))
    F = add(f"formula {P}"); D = add(f"start {F}")
    S = sum(1 << v for v in show); s = add(f"literal int {S}")
    T = add("literal bool true"); Fa = add("literal bool false")
    perm = list(range(1, n+1)); rnd.shuffle(perm)
    rank = [0] * (n+1)
    for r, v in enumerate(perm): rank[v] = r + 1
    def conj(x, y):
        nodes, root, steps = combine(x[1], x[2], y[1], y[2], rank, True)
        a = add(f"literal list(Node) {lit(nodes)}"); b = add(f"literal list(Step) {lit(steps)}")
        return (add(f"ddAnd {x[0]} {y[0]} {a} {b}"), nodes, root, x[3] | y[3])
    def exists(x, v):
        cs = []
        for hi in (False, True):
            nodes, root, steps = cofactor(x[1], x[2], v, hi)
            a = add(f"literal list(Node) {lit(nodes)}"); b = add(f"literal list(Move) {lit(steps)}"); vv = add(f"literal int {v}")
            cs.append((add(f"ddCofactor {x[0]} {vv} {T if hi else Fa} {a} {b}"), nodes, root))
        nodes, root, steps = combine(cs[0][1], cs[0][2], cs[1][1], cs[1][2], rank, False)
        a = add(f"literal list(Node) {lit(nodes)}"); b = add(f"literal list(Step) {lit(steps)}")
        return (add(f"ddExists {x[0]} {cs[0][0]} {cs[1][0]} {a} {b}"), nodes, root, x[3])
    todo = list(range(len(cls))); rnd.shuffle(todo)
    cur = None; done = set(); gone = set()
    for i in todo:
        c = cls[i]
        order = sorted(range(len(c)), key=lambda p: rank[abs(c[p])])
        inv = [order.index(p) for p in range(len(c))]
        ii = add(f"literal int {i}"); o = add(f"literal list(int) {order}".replace(", ", ",")); iv = add(f"literal list(int) {inv}".replace(", ", ","))
        nodes = [(0,0,0),(0,0,0)]; root = 0
        for t in range(len(order)):
            l = c[order[len(order)-1-t]]
            nodes.append((-l, 1, root) if l < 0 else (l, root, 1)); root = t + 2
        r = (add(f"ddClause {D} {s} {s} {ii} {o} {iv}"), nodes, root, set(abs(l) for l in c))
        cur = r if cur is None else conj(cur, r)
        done.add(i)
        for v in sorted(cur[3] - gone):
            if v not in show and all(j in done for j in range(len(cls)) if any(abs(l) == v for l in cls[j])) and rnd.random() < 0.5:
                cur = exists(cur, v); gone.add(v)
    for v in sorted(cur[3] - gone):
        if v not in show: cur = exists(cur, v); gone.add(v)
    free = [v for v in range(1, n+1) if v not in cur[3]]
    if free:
        f = add(f"literal list(int) {free}".replace(", ", ","))
        cur = conj(cur, (add(f"ddTrue {D} {s} {s} {f}"), [(0,0,0),(0,0,0)], 1, set(free)))
    nodes = cur[1]; size = len(show)
    counts = [0, 1 << size]
    for (v, lo, hi) in nodes[2:]: counts.append((counts[lo] + counts[hi]) // 2)
    rk = add(f"literal list(int) {rank}".replace(", ", ",")); ct = add(f"literal list(int) {counts}".replace(", ", ","))
    c = add(f"ddCount {cur[0]} {rk} {ct}")
    d = add(f"same {F} {s}")
    add(f"whole {c} {d} {P}")
    return "\n".join(L) + "\n"
if __name__ == "__main__":
    rnd = random.Random(int(sys.argv[1])); N = int(sys.argv[2]); out = sys.argv[3]
    binary = sys.argv[4].split() if len(sys.argv) > 4 else [".lake/build/bin/check", "--invariants"]
    lib = sys.argv[5] if len(sys.argv) > 5 else "diagrams"
    ok = 0
    for it in range(N):
        n = rnd.randint(1, 5); m = rnd.randint(1, 5)
        cls = [[rnd.choice([-1, 1]) * v for v in rnd.sample(range(1, n+1), rnd.randint(1, min(3, n)))] for _ in range(m)]
        show = sorted(rnd.sample(range(1, n+1), rnd.randint(0, n)))
        open(f"{out}/t.cert", "w").write(cert(n, cls, show, rnd, lib))
        open(f"{out}/t.input", "w").write(f"[[{n},{cls}],{show}]")
        r = subprocess.run(binary + [f"{out}/t.cert", f"{out}/t.input"], capture_output=True, text=True).stdout.strip()
        want = brute(n, cls, show)
        if r in (f"ACCEPTED {want}", f"PROVEN {want}"): ok += 1
        else:
            print("MISMATCH", n, cls, show, r, want); sys.exit(1)
    print("ok", ok)
