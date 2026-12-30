#!/usr/bin/env python3
"""Makes a certificate for arjun.lib from the stages that arjun_stages prints: the input, its simplified form, and that with new
variables (SBVA). How Arjun got there is not needed: this derives its clauses, then removes the variables that it removed.

usage: from_arjun.py CADICAL F.cnf STAGES OUT        writes OUT.cert (up to the simplified formula), OUT.input, OUT.cnf
       from_arjun.py join OUT COUNT.cert             COUNT.cert, of from_ganak.py, is for OUT.cnf: writes OUT.full.cert, with the count of F
"""
import heapq, json, os, re, subprocess, sys, tempfile
from collections import defaultdict

sh = lambda x: json.dumps(x, separators=(",", ":"))


def die(m):
    sys.exit("from_arjun: " + m)


def read_cnf(lines):
    n, cs, cur = 0, [], []
    for line in lines:
        t = line.split()
        if not t or t[0] in ("c", "map", "mult", "stage"):
            continue
        if t[0] == "p":
            n = int(t[2])
            continue
        for x in map(int, t):
            if x:
                cur.append(x)
            else:
                cs.append(list(dict.fromkeys(cur)))
                cur = []
    return n, cs


class Work:
    """The clauses as the checker has them, and the rounds so far."""

    def __init__(self, n, cs, cadical):
        self.cls, self.live, self.occ, self.watch = [], [], defaultdict(set), defaultdict(list)
        self.ids, self.units, self.empty = defaultdict(set), set(), set()
        self.used, self.rounds, self.stage = set(range(1, n + 1)), [], 9
        self.cadical, self.calls, self.top = cadical, 0, n
        for c in cs:
            self.push(c)

    def push(self, c):
        i = len(self.cls)
        self.cls.append(list(c))
        self.live.append(True)
        for l in c:
            self.occ[l].add(i)
        for l in c[:2]:
            self.watch[l].append(i)
        self.ids[frozenset(c)].add(i)
        if len(c) == 1:
            self.units.add(i)
        if not c:
            self.empty.add(i)
        return i

    def kill(self, i):
        self.live[i] = False
        for l in self.cls[i]:
            self.occ[l].discard(i)
        self.ids[frozenset(self.cls[i])].discard(i)
        self.units.discard(i)
        self.empty.discard(i)

    # Emitting. The parts of a round are done in this order.
    def round(self, stage):
        if stage < self.stage:
            self.rounds.append([[], [], [], []])
        self.stage = stage
        return self.rounds[-1][stage]

    def add(self, c, hints):
        self.round(1).append([-1, list(c), hints])
        return self.push(c)

    def drop(self, i, hints):
        self.round(1).append([i, [], hints])
        self.kill(i)

    def new(self, on, lits):
        self.round(0).append([on, lits])
        for l in lits:
            self.push([-on, l])
        self.push([on] + [-l for l in lits])
        self.used.add(abs(on))
        self.top = max(self.top, abs(on))

    # Hints for the clause by unit propagation, or None. skip: a clause not to use. both: this variable and its negation are false.
    def rup(self, c, skip=-1, both=0):
        if self.empty - {skip}:
            return [min(self.empty)]
        cls, live, watch = self.cls, self.live, self.watch
        false, trail, why = set(), [], {}
        for l in c:
            if -l in false:
                return []
            if l not in false:
                false.add(l)
                trail.append(l)
        if both:
            false |= {both, -both}
            trail += [both, -both]
        bad = -1

        def unit(i):
            u = [l for l in cls[i] if l not in false]
            if not u:
                return i
            if len(u) == 1 and -u[0] not in false:
                false.add(-u[0])
                trail.append(-u[0])
                why[-u[0]] = i
            return -1
        for i in list(self.units):
            if i != skip:
                bad = unit(i)
                if bad >= 0:
                    break
        q = 0
        while bad < 0 and q < len(trail):
            f = trail[q]
            q += 1
            ws, keep = watch[f], []
            for at, i in enumerate(ws):
                if not live[i]:
                    continue
                if i == skip:
                    keep.append(i)
                    continue
                d = cls[i]
                if len(d) == 1:
                    keep.append(i)
                    continue
                if d[0] == f:
                    d[0], d[1] = d[1], d[0]
                if d[1] != f:                  # an old entry
                    continue
                o = d[0]
                if o not in false and -o in false and abs(o) != both:
                    keep.append(i)
                    continue
                for k in range(2, len(d)):
                    if d[k] not in false:
                        d[1], d[k] = d[k], d[1]
                        watch[d[1]].append(i)
                        break
                else:
                    keep.append(i)
                    if o in false:
                        bad = i
                        keep.extend(ws[at + 1:])
                        break
                    if -o not in false:
                        false.add(-o)
                        trail.append(-o)
                        why[-o] = i
            watch[f] = keep
        if bad < 0:
            return None
        need, hints = set(cls[bad]), [bad]
        for f in reversed(trail):
            if f in need and f in why:
                hints.append(why[f])
                need.update(l for l in cls[why[f]] if l != -f)
        return hints[::-1]

    # The same with lemmas, by CaDiCaL: [(clause, hints)], where a hint -1-k is lemma k. None if it does not follow.
    def solve(self, c, skip=-1, both=0):
        self.calls += 1
        ids = [i for i in range(len(self.cls)) if self.live[i] and i != skip]
        var, back = {}, [0]

        def name(l):
            v = abs(l)
            if v not in var:
                var[v] = len(back)
                back.append(v)
            return var[v] if l > 0 else -var[v]
        lines = [" ".join(str(name(l)) for l in self.cls[i] if abs(l) != both) + " 0" for i in ids]
        lines += [f"{-name(l)} 0" for l in c]
        with tempfile.TemporaryDirectory() as d:
            with open(d + "/f", "w") as f:
                f.write(f"p cnf {len(back) - 1} {len(lines)}\n" + "\n".join(lines) + "\n")
            r = subprocess.run([self.cadical, "-q", "--lrat", "--no-binary", d + "/f", d + "/p"], capture_output=True)
            if r.returncode == 10:
                return None
            if r.returncode != 20:
                die("CaDiCaL: " + r.stderr.decode())
            steps = {}
            for line in open(d + "/p"):
                t = line.split()
                if t[1] == "d":
                    continue
                x = list(map(int, t[1:]))
                z = x.index(0)
                steps[int(t[0])] = (x[:z], x[z + 1:-1])
                if z == 0:
                    last = int(t[0])
                    break
            else:
                last = next(k + 1 for k, l in enumerate(lines) if l.strip() == "0")
        need = {last}
        for i in sorted(steps, reverse=True):
            if i in need:
                need.update(steps[i][1])
        res, place = [], {}

        def hints(hs):
            if any(h < 0 for h in hs):
                die("a step of CaDiCaL that is not implied")
            return [ids[h - 1] if h <= len(ids) else -1 - place[h] for h in hs if h <= len(ids) or h > len(lines)]
        for i in sorted(need):
            if i in steps:
                ls = [(1 if l > 0 else -1) * back[abs(l)] for l in steps[i][0]]
                place[i] = len(res)
                res.append((list(dict.fromkeys(list(c) + ls)), hints(steps[i][1])))
        return res or [(list(c), [ids[last - 1]])]

    # c is there, or is added; lemmas go again.
    def derive(self, c):
        if self.ids[frozenset(c)]:
            return min(self.ids[frozenset(c)])
        h = self.rup(c)
        if h is not None:
            return self.add(c, h)
        res = self.solve(c)
        if res is None:
            die(f"clause {c} does not follow")
        return self.lemmas(res, True)

    def lemmas(self, res, keep):
        at = []
        for c, hs in res:
            at.append(self.add(c, [at[-1 - h] if h < 0 else h for h in hs]))
        self.todo = [(at[k], [at[-1 - h] if h < 0 else h for h in res[k][1]]) for k in range(len(at))]
        if keep:
            last = self.todo.pop()[0]
            self.forget()
            return last

    def forget(self):
        for i, hs in reversed(self.todo):
            self.drop(i, hs)

    def remove(self, i, hard):
        c = self.cls[i]
        h = self.rup(c, i)
        if h is not None:
            self.drop(i, h)
            return True
        if not hard:
            return False
        res = self.solve(c, i)
        if res is None:
            die(f"clause {c} cannot go")
        *res, (_, hs) = res
        self.lemmas(res, False)
        at = [j for j, _ in self.todo]
        self.drop(i, [at[-1 - h] if h < 0 else h for h in hs])
        self.forget()
        return True

    def inside(self, r):
        """A clause that is there and has only literals of r."""
        if self.empty:
            return min(self.empty)
        s = set(r)
        for l in r:
            for i in self.occ[l]:
                if len(self.cls[i]) <= len(s) and s.issuperset(self.cls[i]):
                    return i
        return -1

    def eliminate(self, x):
        """False if the others do not define x."""
        h = self.rup([], both=x)
        proof = [([], h)] if h is not None else self.solve([], both=x)
        if proof is None:
            return False
        core = {h for _, hs in proof for h in hs if h >= 0}
        yes, no = sorted(self.occ[x]), sorted(self.occ[-x])
        gy, gn = [i for i in yes if i in core], [i for i in no if i in core]
        made = []

        def resolvent(a, b):
            r = list(dict.fromkeys([l for l in self.cls[a] if l != x] + [l for l in self.cls[b] if l != -x]))
            if any(-l in r for l in r):
                return -2
            i = self.inside(r)
            if i < 0:
                i = self.add(r, [a, b])
                made.append(i)
            return i
        for a in yes:
            if a not in core:
                for b in gn:
                    resolvent(a, b)
                self.remove(a, True)
        for b in no:
            if b not in core:
                for a in gy:
                    resolvent(a, b)
                self.remove(b, True)
        into = [max(0, resolvent(a, b)) for a in gy for b in gn]
        base = len(self.cls)
        self.round(2).append([x, gy, gn, into, [[c, [base - 1 - h if h < 0 else h for h in hs]] for c, hs in proof]])
        for i in gy + gn:
            self.kill(i)
        self.used.discard(x)
        for i in made:
            if self.live[i]:
                self.remove(i, False)
        return True


LINE = 1000000                                            # about how long a line may get


def pieces(n, cs, rounds, names):
    """Cuts the rounds, for several calls of reduce: (rounds, top, names) for each. Every call starts with the clauses that are
    there, numbered from 0, and the variables that are there, numbered from 1."""
    limit = max(LINE, len(sh(cs)))                        # a call costs as much as reading the formula
    size = lambda x: sum(map(size, x)) + 2 if isinstance(x, list) else len(str(x)) + 1
    text, count = dict(enumerate(cs)), len(cs)            # the clauses that are there
    var, at, top, made, res, long = {v: v for v in range(1, n + 1)}, {i: i for i in text}, n, len(cs), [], 0
    lit = lambda l: var[l] if l > 0 else -var[-l]

    def push(c):
        nonlocal count, made
        text[count], at[count] = c, made
        count, made = count + 1, made + 1

    def close(names):
        nonlocal res, top, var, at, made, long
        out = [0] * (top + 1)
        for v, k in var.items():
            out[k] = names[v]
        yield res, top, out
        var = {v: names[v] for v in var}
        at = {i: k for k, i in enumerate(text)}
        top, made, res, long = len(var), len(text), [], 0
    last = 9
    for r in rounds:
        for stage in range(4):
            for x in r[stage]:
                if long > limit:
                    yield from close({v: k + 1 for k, v in enumerate(sorted(var))})
                    last = 9
                if stage < last:
                    res.append([[], [], [], []])
                last = stage
                if stage == 0:
                    on, ls = x
                    top += 1
                    var[abs(on)] = top
                    y = [lit(on), list(map(lit, ls))]
                    for l in ls:
                        push([-on, l])
                    push([on] + [-l for l in ls])
                elif stage == 1:
                    d, c, hs = x
                    y = [at[d] if d >= 0 else -1, list(map(lit, c)), [at[h] for h in hs]]
                    if d >= 0:
                        del text[d], at[d]
                    else:
                        push(c)
                elif stage == 2:
                    v, yes, no, into, proof = x
                    y = [var[v], [at[i] for i in yes], [at[i] for i in no], [at.get(i, 0) for i in into],
                         [[list(map(lit, c)), [at[h] if h < count else made + h - count for h in hs]] for c, hs in proof]]
                    for i in yes + no:
                        del text[i], at[i]
                    del var[v]
                else:
                    y = var.pop(x)
                res[-1][stage].append(y)
                long += size(y) if isinstance(y, list) else 8
    yield from close(names)


def stages(name):
    res, cur, first = {}, None, set()
    for line in open(name):
        if line.startswith("input"):
            first = set(map(int, line.split()[1:]))
        elif line.startswith("stage"):
            cur = res[line.split()[1]] = dict(map={}, lines=[])
        elif line.startswith("map"):
            _, v, l = line.split()
            cur["map"][int(v)] = int(l)
        elif line.startswith("mult"):
            cur["mult"] = int(line.split()[1])
        else:
            cur["lines"].append(line)
    for s in res.values():
        s["n"], s["cs"] = read_cnf(s["lines"])
    return res, first


def convert(cadical, cnf, stage, out):
    n, cs = read_cnf(open(cnf))
    st, first = stages(stage)
    one, two = st["simplified"], st["sbva"]
    w = Work(n, cs, cadical)
    for i, c in enumerate(cs):
        if any(-l in c for l in c):
            w.drop(i, [])
    if [] in one["cs"]:
        one = two = dict(map={}, n=0, cs=[[]])
    old = {}                                              # variable of the output -> of the input
    for v, l in one["map"].items():
        if l > 0:
            old.setdefault(l, v)
    for v, l in one["map"].items():
        if l < 0 and -l not in old:
            y = w.top + 1
            w.new(y, [-v])
            old[-l] = y
    lost = [v for v in range(1, one["n"] + 1) if v not in old]
    if lost:
        die(f"{len(lost)} variables of the output are not in the input")
    tr = lambda c: [old[l] if l > 0 else -old[-l] for l in c]

    goal = [tr(c) for c in sorted(one["cs"], key=len)]
    for c in goal:
        w.derive(c)
    want = {frozenset(c) for c in goal}
    size0 = sum(w.live)
    for i in range(len(w.cls)):                           # what is not needed any more
        if w.live[i] and (frozenset(w.cls[i]) not in want or len(w.ids[frozenset(w.cls[i])]) > 1):
            w.remove(i, False)
    print(f"# {len(want)} clauses derived, {size0} -> {sum(w.live)}, {w.calls} calls", file=sys.stderr, flush=True)

    keep, wait = set(old.values()), []

    def cost(x):                                          # those that define the others come last
        a, b = len(w.occ[x]), len(w.occ[-x])
        if any(len(w.cls[i]) == 1 for l in (x, -x) for i in w.occ[l]):
            return x in first, -1
        return x in first, a * b
    heap = [(cost(x), x) for x in w.used - keep]
    heapq.heapify(heap)
    while heap:
        k, x = heapq.heappop(heap)
        now = cost(x)
        if now != k:
            heapq.heappush(heap, (now, x))
            continue
        if not w.occ[x] and not w.occ[-x] and not w.empty or not w.eliminate(x):
            wait.append(x)
    for i in range(len(w.cls)):
        if w.live[i] and (frozenset(w.cls[i]) not in want or len(w.ids[frozenset(w.cls[i])]) > 1):
            w.remove(i, True)
    for x in wait:
        if w.occ[x] or w.occ[-x]:
            die(f"variable {x} is neither defined nor free")
        w.round(3).append(x)
        w.used.discard(x)
    if one["cs"] != [[]] and 2 ** len(wait) != one["mult"]:
        print(f"# the factor is 2^{len(wait)}, Arjun has {one['mult']}", file=sys.stderr)

    # Variables that SBVA made: the last one has its definition as it was made, those before it once that one is gone.
    now, made = {frozenset(c) for c in two["cs"]}, []
    for y in range(two["n"], one["n"], -1):
        mine = [c for c in now if y in c or -y in c]
        on, ls = next(((on, [-l for l in c if l != on]) for c in sorted(mine, key=lambda c: -len(c)) for on in (y, -y)
                       if on in c and all(frozenset((-on, -l)) in now for l in c if l != on)), (0, []))
        if not on:
            die(f"no definition of the new variable {y}")
        made.append((y, on, ls))
        now.difference_update(mine)
        for c in mine:
            if -on in c:                                  # -on: one of its literals is false, on: all are true
                rs = [(c - {-on}) | {-l for l in ls}]
            else:
                rs = [(c - {on}) | {l} for l in ls]
            now.update(r for r in map(frozenset, rs) if not any(-l in r for l in r))
    for y, on, ls in reversed(made):
        v = w.top + 1
        old[y] = v
        w.new(v if on > 0 else -v, tr(ls))
    goal = [list(c) for c in two["cs"]]
    if two is not one:
        goal = [tr(c) for c in goal]
        for c in sorted(goal, key=len):
            w.derive(c)
        want = {frozenset(c) for c in goal}
        for i in range(len(w.cls)):
            if w.live[i] and (frozenset(w.cls[i]) not in want or len(w.ids[frozenset(w.cls[i])]) > 1):
                w.remove(i, True)

    names = [0] * (w.top + 1)
    for new, v in old.items():
        names[v] = new
    sign = lambda c: [names[l] if l > 0 else -names[-l] for l in c]
    # The order of literals is that of the clause when it was added
    text = {i: c for i, c in enumerate(cs)}
    at = len(cs)
    for r in w.rounds:
        for on, ls in r[0]:
            for l in ls:
                text[at] = [-on, l]
                at += 1
            text[at] = [on] + [-l for l in ls]
            at += 1
        for d, c, _ in r[1]:
            if d < 0:
                text[at] = c
                at += 1
    assert at == len(w.cls)
    res = [sign(text[i]) for i in range(at) if w.live[i]]
    with open(out + ".cnf", "w") as f:
        f.write(f"p cnf {two['n']} {len(res)}\n" + "".join(" ".join(map(str, c + [0])) + "\n" for c in res))
    with open(out + ".input", "w") as f:
        f.write(sh([n, cs]) + "\n")
    with open(out + ".cert", "w") as f:
        f.write(f"library arjun\n0 := literal Formula {sh([n, cs])}\n")
        F, R, a = 0, None, 1                              # the formula now, how it came from the first one, the next address
        for rounds, top, to in pieces(n, cs, w.rounds, names):
            f.write(f"{a} := literal int {top}\n{a + 1} := literal list(Round) {sh(rounds)}\n{a + 2} := literal list(int) {sh(to)}\n"
                    f"{a + 3} := reduce {F} {a} {a + 1} {a + 2}\ndelete {F} {a} {a + 1} {a + 2}\n")
            a += 4
            if R is not None:
                f.write(f"{a} := chain {R} {a - 1}\ndelete {R} {a - 1}\n")
                a += 1
            F, R, a = a, a - 1, a + 1
            f.write(f"{F} := result {R}\n")
    steps = [s for r in w.rounds for s in r[1]]
    print(sh(dict(vars=n, clauses=len(cs), to_vars=two["n"], to_clauses=len(res), rounds=len(w.rounds), steps=len(steps),
                  hints=sum(len(s[2]) for s in steps), gone=sum(len(r[2]) for r in w.rounds), free=len(wait), new=two["n"] - one["n"], cadical=w.calls)))


def join(out, count):
    lines = open(out + ".cert").read().splitlines()
    p = open(count).read().splitlines()
    if p[0] != "library components" or not p[1].startswith("0 := literal Formula "):
        die("not a certificate of from_ganak.py")
    F, _, _, R = lines[-1].split()                        # F := result R
    move = lambda a: str(int(a) + int(F))
    for line in p[2:]:                                    # its address 0 is the result
        t = line.split(" ", 4)
        if t[0] == "delete":
            lines.append("delete " + " ".join(map(move, line.split()[1:])))
        elif t[2] == "literal":
            lines.append(move(t[0]) + line[len(t[0]):])
        else:
            t = line.split()
            lines.append(f"{move(t[0])} := {t[2]} " + " ".join(map(move, t[3:])))
    a = int(lines[-1].split()[0]) + 1                      # the last entry is the count of the result
    lines.append(f"{a} := back {R} {a - 1}")
    with open(out + ".full.cert", "w") as f:
        f.write("\n".join(lines) + "\n")


if sys.argv[1] == "join":
    join(*sys.argv[2:])
else:
    convert(*sys.argv[1:])
