# Random small formulas whose hidden variables are gates, with a certificate for horn.lib: each gate gets its function
# (hornForce) and its upper bound (hornUpper, hornWiden), each clause joins a part (hornForcing, hornCovered, hornTrue, hornClause,
# hornPart, hornJoin), the part becomes
# a relation (hornRelation), and ddCount counts it. Nodes and facts come as they are needed (hornGrow, hornFacts). The count must be that of brute force. Then the certificate is damaged in one place: the checker must
# refuse it, or give the same count. The gates read each other in a random order, and sometimes a hidden variable is no gate.
# python3 tests/random/gen_horn.py SEED N OUTDIR [BINARY]     from the top of the repository, after tests/run.sh
# BINARY is ".lake/build/bin/check --invariants" if left out; ".lake/build/bin/check-horn" is the checker with the proof.
# gen_layers.py is the same for layers.lib: the parts are not joined, but swept together.
import random, itertools, subprocess, sys, re

def brute(n, cls, show):
    seen = set()
    for bits in itertools.product([False, True], repeat=n):
        if all(any(bits[abs(l) - 1] == (l > 0) for l in c) for c in cls):
            seen.add(tuple(bits[v - 1] for v in show))
    return len(seen)

class Dd:
    """All diagrams in one list, and all facts about 'and' and 'or' in another. Variables are tested in ascending order."""
    def __init__(self):
        self.nodes = [(0, 0, 0), (0, 0, 0)]; self.unique = {}; self.facts = []; self.memo = {}
    def mk(self, v, lo, hi):
        if lo == hi: return lo
        k = (v, lo, hi)
        if k not in self.unique:
            self.unique[k] = len(self.nodes); self.nodes.append(k)
        return self.unique[k]
    def below(self, a, v, hi):
        d = self.nodes[a]
        return (d[2] if hi else d[1]) if d[0] == v else a
    def fact(self, both, a, b):
        """The number of the fact for 'and' or 'or' of a and b"""
        if a > b: a, b = b, a     # one fact for both orders
        if (both, a, b) in self.memo: return self.memo[(both, a, b)]
        r = None
        if both:
            if a == 0 or b == 0: r = 0
            elif a == 1: r = b
            elif b == 1 or a == b: r = a
        else:
            if a == 1 or b == 1: r = 1
            elif a == 0: r = b
            elif b == 0 or a == b: r = a
        if r is not None: s = (both, a, b, 0, r, 0, 0)
        else:
            v = min(self.nodes[x][0] for x in (a, b) if x > 1)
            lo = self.fact(both, self.below(a, v, False), self.below(b, v, False))
            hi = self.fact(both, self.below(a, v, True), self.below(b, v, True))
            s = (both, a, b, v, self.mk(v, self.facts[lo][4], self.facts[hi][4]), lo, hi)
        self.facts.append(s); self.memo[(both, a, b)] = len(self.facts) - 1
        return len(self.facts) - 1
    def op(self, both, a, b):
        w = self.fact(both, a, b)
        return self.facts[w][4], w
    def neg(self, a):
        memo = {0: 1, 1: 0}
        def rec(a):
            if a not in memo:
                d = self.nodes[a]; memo[a] = self.mk(d[0], rec(d[1]), rec(d[2]))
            return memo[a]
        return rec(a)
    def value(self, a, bits):
        while a > 1:
            d = self.nodes[a]; a = d[2] if bits[d[0] - 1] else d[1]
        return a == 1

def J(x): return str(x).replace(" ", "").replace("(", "[").replace(")", "]").replace("True", "true").replace("False", "false")

def generate(rnd):
    """Shown variables 1 .. nx, then gates, and sometimes a hidden variable that is no gate and in no clause. Returns n, show,
    clauses, the forced literal of each gate, for each gate its clauses, and the order of the gates"""
    nx = rnd.randint(2, 4); ng = rnd.randint(1, 4); free = rnd.random() < 0.2; n = nx + ng + free
    vs = list(range(nx + 1, n + 1))
    if free: vs.remove(rnd.choice(vs))
    lit = {v: rnd.choice([-1, 1]) * v for v in vs}
    perm = list(lit); rnd.shuffle(perm)     # each gate reads only gates before it here
    def atoms(before, most):
        """Literals that are no forced literals: of shown variables, and the other literal of earlier gates"""
        pool = [s * v for v in range(1, nx + 1) for s in (-1, 1)] + [-lit[z] for z in before]
        return rnd.sample(pool, rnd.randint(0, min(most, len(pool))))
    cls = []; forcing = {}
    for y in perm:
        forcing[y] = []
        before = perm[:perm.index(y)]
        for _ in range(rnd.choice([0, 1, 1, 2, 3])):
            c = [lit[y]] + atoms(before, 3)
            if rnd.random() < 0.1: c.append(lit[y])     # a literal twice
            rnd.shuffle(c)
            forcing[y].append(len(cls)); cls.append(c)
        # The other direction, so that the gate is exact: if each clause has one more literal, a clause with all of them
        if forcing[y] and all(len(set(cls[i])) == 2 for i in forcing[y]) and rnd.random() < 0.6:
            cls.append([-lit[y]] + [-l for i in forcing[y] for l in set(cls[i]) if l != lit[y]])
            if before and rnd.random() < 0.3: cls[-1].append(-lit[rnd.choice(before)])     # and the other literal of a gate
    for v in range(1, nx + 1):     # what unit propagation fixes
        if rnd.random() < 0.15: cls.append([rnd.choice([-1, 1]) * v])
    for _ in range(rnd.randint(0, 4)):
        c = atoms(list(lit), 3)
        if rnd.random() < 0.5:     # with forced literals: it has a certificate only if it is true anyway
            c += [lit[z] for z in rnd.sample(list(lit), rnd.randint(1, min(3, ng)))]
            rnd.shuffle(c)
        if c or rnd.random() < 0.05: cls.append(c)
    return n, list(range(1, nx + 1)), cls, lit, forcing, perm

def cert(n, show, cls, lit, forcing, perm, rnd, layers=False):
    """The lines of a certificate, or None if there is none. layers: for layers.lib, the parts are swept and not joined."""
    L = [f"library {LIB}" if LIB else "library layers" if layers else "library horn"]
    def add(s):
        L.append(f"{len(L) - 1} := {s}"); return len(L) - 2
    P = add("literal Problem " + J([[n, cls], show]))
    F = add(f"formula {P}"); D = add(f"start {F}")
    S = sum(1 << v for v in show); s = add(f"literal int {S}")
    G = sum(1 << v for v in lit)
    order = [y for y in perm if forcing[y]]; place = [0] * (n + 1)
    for k, y in enumerate(order): place[y] = k
    h = add(f"hornStart {D} {s} {s} " + " ".join(str(add(f"literal {t} {J(x)}")) for t, x in (("list(int)", [0] + [lit.get(v, 0) for v in range(1, n + 1)]),
            ("int", G), ("list(list(int))", [[]] + [forcing.get(v, []) for v in range(1, n + 1)]), ("list(int)", order), ("list(int)", place))))
    dd = Dd(); done = [2, 0]
    def grow():
        nonlocal h
        if done[0] < len(dd.nodes):
            h = add(f"hornGrow {h} " + str(add("literal list(Node) " + J(dd.nodes[done[0]:])))); done[0] = len(dd.nodes)
        if done[1] < len(dd.facts):
            h = add(f"hornFacts {h} " + str(add("literal list(Fact) " + J(dd.facts[done[1]:])))); done[1] = len(dd.facts)
    func = {y: 0 for y in lit}; up = {y: 1 for y in lit}; fixv = {}; E = [0]; bad = [0]; units = []
    def sides(c, skip):
        """body, lo, up, atoms, facts, heads"""
        body, lo, hi, at, ws, heads = 1, 0, 0, [], [], 0
        for l in c:
            v = abs(l); at.append(0)
            if l == skip: continue
            if lit.get(v) == l:
                heads += 1
                lo, w = dd.op(False, lo, func[v]); ws.append(w)
                hi, w = dd.op(False, hi, up[v]); ws.append(w)
            else:
                if v in lit: x = func[v]
                elif v in fixv: x = 0 if fixv[v] == l else 1
                else: x = at[-1] = dd.mk(v, 0, 1) if l < 0 else dd.mk(v, 1, 0)
                body, w = dd.op(True, body, x); ws.append(w)
        return body, lo, hi, at, ws, heads
    def lists(*xs): return " ".join(str(add(f"literal {t} {J(x)}")) for t, x in xs)
    # The gates, in the order in which they are forced
    # Unit clauses of shown variables, some of them: into part 0, which 'out' then takes in, and the literal is fixed
    for i, c in enumerate(cls):
        if len(c) == 1 and abs(c[0]) not in lit and abs(c[0]) not in fixv and rnd.random() < 0.7:
            l = c[0]; body, _, _, at, ws, _ = sides(c, 0)
            w = [dd.fact(True, body, 0), dd.fact(True, body, body)]
            nb, w2 = dd.op(False, bad[0], body); w.append(w2)
            grow()
            h = add(f"hornClause {h} " + lists(("int", i), ("list(int)", at), ("list(int)", ws), ("int", 0), ("int", body), ("list(int)", w)))
            bad[0] = nb
            E[0], w = dd.op(False, E[0], bad[0])
            grow()
            h = add(f"hornExclude {h} " + lists(("int", 0), ("int", w)))
            if rnd.random() < 0.8:
                w = dd.fact(True, body, E[0])
                grow()
                h = add(f"hornFix {h} " + lists(("int", l), ("int", body), ("int", w)))
                fixv[abs(l)] = l
            units.append(i)
    known = set()
    for y in perm:
        # A gate whose other literal is in no clause needs no function
        if rnd.random() < 0.3 and not any(-lit[y] in c for c in cls): continue
        u = 0; ats = []; wss = []; ors = []
        for i in forcing[y]:
            body, _, _, at, ws, _ = sides(cls[i], lit[y])
            ats.append(at); wss.append(ws)
            u, w = dd.op(False, u, body); ors.append(w)
        grow()
        h = add(f"hornForce {h} " + lists(("int", y), ("list(list(int))", ats), ("list(list(int))", wss), ("list(int)", ors)))
        func[y] = u; known.add(y)
    # The clauses that force a gate are true as they are
    for y in sorted(lit):
        for j in range(len(forcing[y])):
            h = add(f"hornForcing {h} " + lists(("int", y), ("int", j), ("int", 0)))
    rest = [i for i in range(len(cls)) if not any(i in f for f in forcing.values()) and i not in units]
    # Upper bounds, from the clauses with the other literal. Twice, so that the bounds of later gates get to earlier ones.
    uppers = 0
    for _ in range(2):
        for y in sorted(lit):
            for i in range(len(cls)):
                if -lit[y] not in cls[i] or lit[y] in cls[i]: continue
                body, _, hi, at, ws, _ = sides(cls[i], -lit[y])
                z, _ = dd.op(False, dd.neg(body), hi)
                new, w2 = dd.op(True, up[y], z)
                if new == up[y] and rnd.random() < 0.7: continue
                w = [dd.fact(False, z, body), dd.fact(True, z, hi), w2]
                grow()
                h = add(f"hornUpper {h} " + lists(("int", y), ("int", i), ("list(int)", at), ("list(int)", ws), ("int", z), ("list(int)", w)))
                up[y] = new; uppers += 1
                if rnd.random() < 0.3:     # a wider upper bound
                    z, _ = dd.op(False, up[y], dd.mk(rnd.choice(show), rnd.randint(0, 1), rnd.randint(0, 1)))
                    w = dd.fact(True, up[y], z)
                    grow()
                    h = add(f"hornWiden {h} " + lists(("int", y), ("int", z), ("int", w)))
                    up[y] = z
    tests = 0; covered = [0]; trues = [0]
    def clause(i, p):
        nonlocal h, tests
        for t, l in enumerate(cls[i]):     # covered: each clause that forces the gate has the negation of a literal
            y = abs(l)
            if lit.get(y) != -l or rnd.random() < 0.2: continue
            hits = []
            for j in forcing[y]:
                hit = [(a, b) for a, m in enumerate(cls[j]) for b, k in enumerate(cls[i]) if m == -k and m != lit[y]]
                if not hit: break
                hits += list(rnd.choice(hit))
            else:
                h = add(f"hornCovered {h} " + lists(("int", i), ("int", t), ("list(int)", hits), ("int", p)))
                covered[0] += 1
                return True
        for t, l in enumerate(cls[i]):     # true where the part is not bad, because of one literal
            v = abs(l)
            if rnd.random() < 0.2 or (v in lit and v not in known): continue
            if fixv.get(v) == l: x = 0; w = 0; ok = True
            elif v not in lit:
                x = dd.mk(v, 0, 1) if l < 0 else dd.mk(v, 1, 0); r, w = dd.op(True, x, bad[p]); ok = r == x
            elif lit[v] == l:
                x = 0; r, w = dd.op(False, func[v], bad[p]); ok = r == 1
            else:
                x = 0; r, w = dd.op(True, func[v], bad[p]); ok = r == func[v]
            if ok:
                grow()
                h = add(f"hornTrue {h} " + lists(("int", i), ("int", t), ("int", p), ("int", x), ("int", w)))
                trues[0] += 1
                return True
        body, lo, hi, at, ws, heads = sides(cls[i], 0)
        x, _ = dd.op(True, body, dd.neg(hi))
        w = [dd.fact(True, x, hi), dd.fact(True, x, body)]
        nb, w2 = dd.op(False, bad[p], x); w.append(w2)
        if x != body:
            m, w3 = dd.op(False, lo, nb)
            r, w4 = dd.op(True, body, m)
            if r != body: return False
            w += [w3, w4]
        if heads and x != 0: tests += 1
        grow()
        h = add(f"hornClause {h} " + lists(("int", i), ("list(int)", at), ("list(int)", ws), ("int", p), ("int", x), ("list(int)", w)))
        bad[p] = nb
        return True
    if layers:
        # The clauses go to some parts, which are not joined: they are swept together
        for i in rest:
            if bad[-1] == 0 or rnd.random() < 0.3:     # a new part: as the last one
                h = add(f"hornPart {h} " + lists(("int", len(bad) - 1))); bad.append(bad[-1])
            if not clause(i, rnd.randrange(len(bad))): return None
        grow()
        ps = list(range(len(bad))); rnd.shuffle(ps)
        order = list(show); rank = [0] * (n + 1)
        for i, v in enumerate(order): rank[v] = i
        sw = add(f"sweepStart {h} " + lists(("list(int)", ps), ("list(int)", list(range(1, n + 1))), ("list(int)", order), ("list(int)", rank)))
        stack = [(0, [tuple([E[0]] + [bad[p] for p in ps])], [1])]; done = 0
        while stack:
            level, states, counts = stack[-1]
            if level == len(order):
                done += sum(c for t, c in zip(states, counts) if all(a == 0 for a in t))
                sw = add(f"sweepEnd {sw}"); stack.pop(); continue
            if len(states) > 1 and rnd.random() < 0.3:
                at = rnd.randint(0, len(states))
                stack[-1] = (level, states[at:], counts[at:]); stack.append((level, states[:at], counts[:at]))
                sw = add(f"sweepSplit {sw} " + lists(("int", at))); continue
            x = order[level]; index = {}; nstates = []; ncounts = []; succ = []
            for t, c in zip(states, counts):
                for side in (False, True):
                    nt = [dd.below(a, x, side) for a in t]
                    if 1 in nt: continue
                    nt = tuple(a for a in nt if a > 1)
                    if nt not in index: index[nt] = len(nstates); nstates.append(nt); ncounts.append(0); succ.append(0)
                    else: succ.append(index[nt] + 1)
                    ncounts[index[nt]] += c
            sw = add(f"sweepStep {sw} " + lists(("int", len(nstates)), ("list(int)", succ)))
            stack[-1] = (level + 1, nstates, ncounts)
        c = add(f"sweepCount {sw}")
        add(f"whole {c} {add(f'same {F} {s}')} {P}")
        return L, done, tests, uppers, covered[0] + 1000 * trues[0]
    # Part 0 has what is there so far. All clauses go to part 1 in the end
    h = add(f"hornPart {h} " + lists(("int", 0))); bad.append(bad[0])
    for i in rest:
        if rnd.random() < 0.3:
            h = add(f"hornPart {h} " + lists(("int", 0))); p = len(bad); bad.append(bad[0])
            if not clause(i, p): return None
            nb, w = dd.op(False, bad[1], bad[p])
            grow()
            h = add(f"hornJoin {h} " + lists(("int", 1), ("int", p), ("int", w)))
            bad[1] = nb; bad[p] = 0
        elif not clause(i, 1): return None
    m, w0 = dd.op(False, bad[1], E[0])
    r = dd.neg(m)
    w = [w0, dd.fact(True, r, m), dd.fact(False, r, m)]
    grow()
    rel = add(f"hornRelation {h} " + lists(("int", 1), ("list(int)", list(range(1, n + 1))), ("int", r), ("list(int)", w)))
    rank = [0] + list(range(1, n + 1))
    counts = [0, 1 << len(show)]
    for d in dd.nodes[2:]: counts.append((counts[d[1]] + counts[d[2]]) // 2)
    c = add(f"ddCount {rel} " + lists(("list(int)", rank), ("list(int)", counts)))
    add(f"whole {c} {add(f'same {F} {s}')} {P}")
    return L, counts[r], tests, uppers, covered[0] + 1000 * trues[0]

def damage(lines, rnd):
    """One number in one line of data becomes another"""
    for _ in range(100):
        k = rnd.randrange(2, len(lines))
        if " := literal " not in lines[k]: continue
        head, data = lines[k].rsplit(" ", 1)
        nums = list(re.finditer(r"-?\d+", data))
        if not nums: continue
        m = rnd.choice(nums); old = int(m.group())
        new = rnd.choice([old + 1, old - 1, 0, 1, -old, rnd.randint(0, 9)])
        if new == old: continue
        return lines[:k] + [head + " " + data[:m.start()] + str(new) + data[m.end():]] + lines[k + 1:]
    return None

def main():
    seed, cases, outdir = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    binary = (sys.argv[4] if len(sys.argv) > 4 else ".lake/build/bin/check --invariants").split()
    rnd = random.Random(seed)
    stats = {"accepted": 0, "no certificate": 0, "count 0": 0, "damaged, refused": 0, "damaged, same count": 0, "tests with forced literals": 0, "upper bounds": 0, "covered": 0, "true by a literal": 0}
    def run(lines, n, show, cls):
        open(f"{outdir}/h.cert", "w").write("\n".join(lines) + "\n")
        open(f"{outdir}/h.input", "w").write(J([[n, cls], show]) + "\n")
        return subprocess.run(binary + [f"{outdir}/h.cert", f"{outdir}/h.input"], capture_output=True, text=True).stdout.strip()
    for case in range(cases):
        n, show, cls, lit, forcing, perm = generate(rnd)
        res = cert(n, show, cls, lit, forcing, perm, rnd, LAYERS)
        if res is None:
            stats["no certificate"] += 1; continue
        lines, claimed, tests, uppers, cov = res
        stats["tests with forced literals"] += tests; stats["upper bounds"] += uppers; stats["covered"] += cov % 1000; stats["true by a literal"] += cov // 1000
        want = brute(n, cls, show)
        got = run(lines, n, show, cls)
        if claimed != want or got.split() != ["ACCEPTED", str(want)] and got.split() != ["PROVEN", str(want)]:
            sys.exit(f"WRONG case {case} of seed {seed}: the checker says {got!r}, the prover {claimed}, brute force {want}; see {outdir}/h.cert")
        stats["accepted"] += 1; stats["count 0"] += want == 0
        for _ in range(3):
            bad = damage(lines, rnd)
            if bad is None: continue
            got = run(bad, n, show, cls)
            if got.startswith("REJECTED"): stats["damaged, refused"] += 1
            elif got.split()[1:] == [str(want)]: stats["damaged, same count"] += 1
            else: sys.exit(f"WRONG case {case} of seed {seed}: a damaged certificate gives {got!r}, the count is {want}; see {outdir}/h.cert")
    print(f"ok    gen_{'layers' if LAYERS else 'horn'} seed {seed}: {stats}")

LAYERS = False
LIB = None     # another library for the header, such as ganak, which imports these
if __name__ == "__main__": main()
