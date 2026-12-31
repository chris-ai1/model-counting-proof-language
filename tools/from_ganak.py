#!/usr/bin/env python3
"""Turns what `ganak --compile C --certify P F.cnf` writes into one certificate for arjun.lib: P.arjun, if it is there, says what Arjun did
before the search, and P what the search did. Projected counting too.

usage: from_ganak.py BDNNF F.cnf C P OUT    (BDNNF: Ganak's tool that prints C and P; writes OUT.cert and OUT.input)
"""
import json, os, subprocess, sys
from from_arjun import Writer, arjun_part, read_cnf, sh


def die(m):
    sys.exit("from_ganak: " + m)


def read_circuit(tool, name):
    """The nodes: (True, children, literals, free variables) for an AND, (False, arcs) for an OR, where an arc has literals and a child.
    Node 0 is false and node 1 true."""
    nodes, root = {}, None
    ref = lambda x: 0 if x == "F" else 1 if x == "T" else int(x)
    p = subprocess.Popen([tool, "dump", name], stdout=subprocess.PIPE, text=True)
    for line in p.stdout:
        t = line.split()
        if t[0] == "root":
            root = ref(t[1])
        elif t[0].isdigit() and t[1] == "and":
            kids, units, free = [], [], []
            to = kids
            for x in t[2:]:
                if x == "units":
                    to = units
                elif x == "free":
                    to = free
                else:
                    to.append(ref(x))
            nodes[int(t[0])] = (True, kids, units, free)
        elif t[0].isdigit():
            arcs, lits = [], []
            it = iter(t[2:])
            for x in it:
                if x == "->":
                    arcs.append((lits, ref(next(it))))
                    lits = []
                elif x != ";":
                    lits.append(int(x))
            nodes[int(t[0])] = (False, arcs)
    return nodes, root


def read_proof(tool, name, n):
    """The steps: (node, literals, hints, is it also about a child). Node 0: a clause. Node None: what the circuit says about a node."""
    steps, p = {}, subprocess.Popen([tool, "dump-proof", name], stdout=subprocess.PIPE, text=True)
    for line in p.stdout:
        t = line.split()
        if len(t) < 2 or not t[0].isdigit() or t[1] in ("d", "r"):
            continue
        if t[1] == "n":
            steps[int(t[0])] = (None, None, int(t[2]), False)
            continue
        x = list(map(int, t[1:]))
        z = x.index(0)
        node = [l - n + 1 for l in x[:z] if l > n]
        steps[int(t[0])] = (node[0] if node else 0, [l for l in x[:z] if abs(l) <= n], x[z + 1:-1], any(l < -n for l in x[:z]))
    return steps


def search_part(w, Q, n, cs, show, opt, det, nodes, root, steps):
    """The count of the problem at Q, which has the clauses cs. The search decides variables of opt; det says that the shown ones
    determine these. Gives the address of the Counted."""
    m = len(cs)
    small, big = set(show), set(opt)
    clause = lambda i: cs[i - 1] if i <= m else steps[i][1]
    is_clause = lambda i: i <= m or steps[i][0] == 0
    mask = lambda s: sum(1 << v for v in s)

    def learnt(hints):
        """The learnt clauses behind these hints, and the place of each clause."""
        used, todo = set(), [h for h in hints if h > m]
        while todo:
            i = todo.pop()
            if i not in used:
                if not is_clause(i):
                    die("a clause depends on a node")
                used.add(i)
                todo.extend(h for h in steps[i][2] if h > m)
        place = {i: i - 1 for i in range(1, m + 1)}
        for k, i in enumerate(sorted(used)):
            place[i] = m + k
        return [[steps[i][1], [place[h] for h in steps[i][2]]] for i in sorted(used)], place

    F = w.put(f"formula {Q}")
    if root == 0:
        last = max((i for i, s in steps.items() if s[0] == 0 and not s[1]), default=None)
        if last is None and [] not in cs:
            die("no proof that there is no model")
        used, place = learnt([last] if last else [])
        D = w.learn(w.put(f"start {F}"), used)
        x = w.put(f"literal int {place[last] if last else cs.index([])}")
        return w.put(f"unsat {D} {x} {Q}")

    # What a node is about: the variables below it.
    below = {0: 0, 1: 0}
    for i in sorted(nodes):
        x = nodes[i]
        if x[0]:
            below[i] = mask({abs(l) for l in x[2]} | set(x[3]))
            for k in x[1]:
                below[i] |= below[k]
        else:
            below[i] = 0
            for lits, k in x[1]:
                below[i] |= mask({abs(l) for l in lits}) | below[k]

    # The lemmas of a node: it is true if the literals are false. Those about its own variables, or a child, are only steps to others.
    lemmas = {}
    for i, s in steps.items():
        if s[0] and not s[3] and not any(below[s[0]] >> abs(l) & 1 for l in s[1]):
            lemmas.setdefault(s[0], []).append(i)
    lemma = {i for l in lemmas.values() for i in l}

    def sources(i):
        """The clauses, and the lemmas of other nodes, behind step i."""
        cl, kid, todo, seen = [], {}, list(steps[i][2]), {i}
        node = steps[i][0]
        while todo:
            j = todo.pop()
            if j in seen or j > m and j not in steps:      # the step that says that the root is false
                continue
            seen.add(j)
            if is_clause(j):
                cl.append(j)
            elif steps[j][0] is not None:
                if j in lemma and steps[j][0] != node:
                    kid.setdefault(steps[j][0], j)
                if j not in lemma or nodes[steps[j][0]][0] or steps[j][0] == node:
                    todo.extend(steps[j][2])
        return cl, kid

    def flat(c, lits, free, kids):
        todo = [c]
        while todo:
            c = todo.pop()
            if c == 0:
                die("a branch without models")
            if c == 1:
                continue
            x = nodes[c]
            if x[0]:
                todo.extend(x[1])
                lits.extend(x[2])
                free.extend(x[3])
            elif c not in lemmas and len(x[1]) == 2 and all(k == 1 and len(l) == 1 for l, k in x[1]):
                free.append(abs(x[1][0][0][0]))
            else:
                kids.append(c)

    def propagate(outer, start, cl):
        """What is true if the literals of outer are false, the clause that gives each literal, and their order."""
        true, order, why, left, changed = {-l for l in outer} | set(start), [], {}, cl, True
        while changed:
            changed, rest = False, []
            for i in left:
                open_ = {l for l in clause(i) if -l not in true}
                if len(open_) == 1:
                    l = open_.pop()
                    if l not in true:
                        true.add(l)
                        why[l] = i
                        order.append(i)
                        changed = True
                elif open_:
                    rest.append(i)
            left = rest
        return true, why, order

    def plan(node, step):
        """How to make the component for this lemma: what it assumes, the decision, and the branches (literals, chosen ones, free variables,
        hints, components)."""
        if step is None:                                   # the root is not decided
            outer, arcs = [], [([], node)]
            cl, kid = sources(max(i for i, s in steps.items() if s[0] == 0 and not s[1]))
        else:
            outer = steps[step][1]
            cl, kid = sources(step)
            arcs = [a for a in nodes[node][1] if a[1] != 0]
        cl.sort()
        parts = []
        for lits, c in arcs:
            ls, fr, ks = list(lits), [], []
            flat(c, ls, fr, ks)
            for k in ks:
                if k not in kid and k not in lemmas:
                    die(f"node {k} has no lemma")
            parts.append((sorted(ls, key=abs), sorted(fr), [(k, kid.get(k) or lemmas[k][-1]) for k in ks]))

        def branch(start, part):
            ls, fr, ks = part
            true, why, order = propagate(outer, start, cl)
            chosen = [l for l in ls if l not in true and abs(l) not in small]
            ls = [l for l in ls if l not in chosen]
            todo = ls + [-l for k in ks for l in steps[k[1]][1]]
            if not all(l in true for l in todo):
                return None
            used = set()
            while todo:
                l = todo.pop()
                if l in why and why[l] not in used:
                    used.add(why[l])
                    todo.extend(-x for x in clause(why[l]) if x != l)
            return ls, chosen, fr, [i for i in order if i in used], ks
        if len(parts) == 1:
            b = branch([], parts[0])
            if b is None:
                die(f"node {node}: its only branch does not follow by unit propagation")
            return outer, None, [b]
        if len(parts) == 2:
            for d in parts[0][0]:
                if -d in parts[1][0] and abs(d) in big:
                    a, b = branch([d], parts[0]), branch([-d], parts[1])
                    if a and b:
                        return outer, d, [a, b]
        die(f"node {node}: no decision explains its {len(parts)} branches")

    plans, vars_, order, uses = {}, {}, [], {}
    if root != 1:
        start = (root, None) if nodes[root][0] else (root, max(i for i in lemmas[root] if not steps[i][1]))
        stack = [(start, False)]
        while stack:
            key, done = stack.pop()
            if done:
                for b in plans[key][2]:
                    v = mask(abs(l) for l in b[0] + b[1]) | mask(b[2])
                    for k in b[4]:
                        v |= vars_[k]
                        uses[k] = uses.get(k, 0) + 1
                    vars_[key] = vars_.get(key, 0) | v
                order.append(key)
            elif key not in plans:
                plans[key] = plan(*key)
                stack.append((key, True))
                stack.extend((k, False) for b in plans[key][2] for k in b[4] if k not in plans)

    used, place = learnt([h for k in order for b in plans[k][2] for h in b[3]])
    D = w.learn(w.put(f"start {F}"), used)
    X = w.put(f"index {D}")
    s, o = w.put(f"literal int {mask(small)}"), w.put(f"literal int {mask(big)}")
    unit = w.put(f"empty {D} {s} {o}")
    if det is None:
        det = w.put(f"same {F} {s}")
    addr = {}

    def product(ks):
        """The product, and if it is a new component."""
        ks = sorted(ks, key=lambda k: vars_[k].bit_count())
        a = addr[ks[0]] if ks else unit
        for i, k in enumerate(ks[1:]):
            b = w.put(f"product {a} {addr[k]}")
            if i:
                w.delete(a)
            a = b
        return a, len(ks) > 1

    members = lambda s: [v for v in range(1, n + 1) if s >> v & 1]
    stats = [0, 0]
    for key in order:
        outer, d, branches = plans[key]
        data, ps, dead = [], [], []
        for ls, chosen, fr, hs, ks in branches:
            v = mask(abs(l) for l in ls + chosen) | mask(fr)
            for k in ks:
                v |= vars_[k]
            fr = fr + members(vars_[key] & ~v)             # both sides get the same variables
            data.append([ls, chosen + [x for x in fr if x not in small], [x for x in fr if x in small], [place[h] for h in hs]])
            p, own = product(ks)
            ps.append(p)
            if own:
                dead.append(p)
        if d is None:
            x, y = w.put("literal list(int) " + sh(outer)), w.put("literal Branch " + sh(data[0]))
            addr[key] = w.put(f"imply {D} {X} {ps[0]} {x} {y}")
            dead += [x, y]
        else:
            x = w.put("literal Split " + sh([outer, d, *data]))
            addr[key] = w.put(f"split {D} {X} {ps[0]} {ps[1]} {x}")
            dead.append(x)
        stats[d is not None] += 1
        for b in branches:
            for k in b[4]:
                uses[k] -= 1
                if uses[k] == 0:
                    dead.append(addr[k])
        w.delete(*dead)
    top, v = (addr[start], vars_[start]) if root != 1 else (unit, 0)
    rest = members((1 << n + 1) - 2 & ~v)
    if rest:                                               # any value will do for those that are not shown
        x = w.put("literal list(int) []")
        y = w.put("literal Branch " + sh([[], [x for x in rest if x not in small], [x for x in rest if x in small], []]))
        top = w.put(f"imply {D} {X} {top} {x} {y}")
    print(json.dumps(dict(vars=n, clauses=m, nodes=len(nodes), decided=stats[1], implied=stats[0], learnt=len(used))))
    return w.put(f"whole {top} {det} {Q}")


def main(tool, cnf, circuit, proof, out):
    n, cs, show = read_cnf(cnf)
    with open(out + ".input", "w") as f:
        f.write(json.dumps([[n, cs], show]) + "\n")
    circuit, steps = read_circuit(tool, circuit), read_proof(tool, proof, n)
    with open(out + ".cert", "w") as f:
        if os.path.exists(proof + ".arjun"):
            w = Writer(f, "arjun")
            r, Q, gs, show, opt, det = arjun_part(w, n, cs, show, proof + ".arjun")
            c = search_part(w, Q, n, gs, show, opt, det, *circuit, steps)
            w.put(f"back {r} {c}")
        else:
            w = Writer(f, "components")
            search_part(w, w.put("literal Problem " + sh([[n, cs], show])), n, cs, show, show, None, *circuit, steps)


if __name__ == "__main__":
    main(*sys.argv[1:])
