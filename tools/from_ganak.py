#!/usr/bin/env python3
"""Turns what `ganak --arjun 0 --compile C --uncompressed --certify P F.cnf` writes into a certificate for components.lib.

usage: from_ganak.py BDNNF F.cnf C P OUT    (BDNNF: Ganak's tool that prints C and P; writes OUT.cert and OUT.input)
"""
import subprocess, sys, json


def die(m):
    sys.exit("from_ganak: " + m)


def read_cnf(name):
    n, cs, cur = 0, [], []
    for line in open(name):
        t = line.split()
        if not t or t[0] == "c":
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


def read_circuit(tool, name):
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
            nodes[int(t[0])] = ("and", kids, units, free)
        elif t[0].isdigit():
            arcs, lits = [], []
            it = iter(t[2:])
            for x in it:
                if x == "->":
                    arcs.append((lits, ref(next(it))))
                    lits = []
                elif x != ";":
                    lits.append(int(x))
            nodes[int(t[0])] = ("or", arcs)
    return nodes, root


def read_proof(tool, name, n):
    steps, p = {}, subprocess.Popen([tool, "dump-proof", name], stdout=subprocess.PIPE, text=True)
    for line in p.stdout:
        t = line.split()
        if len(t) < 2 or not t[0].isdigit() or t[1] in ("d", "r"):
            continue
        if t[1] == "n":
            steps[int(t[0])] = (None, None, int(t[2]))
            continue
        x = list(map(int, t[1:]))
        z = x.index(0)
        node = [l - n + 1 for l in x[:z] if l > n]
        steps[int(t[0])] = (node[0] if node else 0, [l for l in x[:z] if abs(l) <= n], x[z + 1:-1])
    return steps


def main(tool, cnf, circuit, proof, out):
    n, cs = read_cnf(cnf)
    m = len(cs)
    nodes, root = read_circuit(tool, circuit)
    steps = read_proof(tool, proof, n)
    last = max((i for i, s in steps.items() if s[0] == 0 and not s[1]), default=0)    # the empty clause

    is_clause = lambda i: i <= m or steps[i][0] == 0

    def learnt(hints):
        """The learnt clauses behind these hints, and the place of each clause."""
        used, todo = set(), [h for h in hints if h > m]
        while todo:
            i = todo.pop()
            if i in used:
                continue
            if not is_clause(i):
                die("a clause depends on a node")
            used.add(i)
            todo.extend(h for h in steps[i][2] if h > m)
        index = {i: i - 1 for i in range(1, m + 1)}
        for k, i in enumerate(sorted(used)):
            index[i] = m + k
        return sorted(used), index

    sh = lambda x: json.dumps(x, separators=(",", ":"))

    def learn(used, index, line=1000000):
        """The learnt clauses, as lists of about this many characters."""
        cur, long = [], 0
        for i in used:
            cur.append(sh([steps[i][1], [index[h] for h in steps[i][2]]]))
            long += len(cur[-1]) + 1
            if long > line:
                yield "[" + ",".join(cur) + "]"
                cur, long = [], 0
        if cur:
            yield "[" + ",".join(cur) + "]"

    if root == 0:
        if not last and [] not in cs:
            die("no proof that there is no model")
        used, index = learnt([last] if last else [])
        with open(out + ".input", "w") as f:
            f.write(json.dumps([n, cs]) + "\n")
        with open(out + ".cert", "w") as f:
            f.write(f"library components\n0 := literal Formula {sh([n, cs])}\n1 := start 0\n")
            D = 1
            for l in learn(used, index):
                f.write(f"{D + 1} := literal list(Rup) {l}\n{D + 2} := learn {D} {D + 1}\ndelete {D} {D + 1}\n")
                D += 2
            f.write(f"{D + 1} := literal int {index[last] if last else cs.index([])}\n{D + 2} := unsat {D} {D + 1}\nfinish {D + 2}\n")
        print(json.dumps(dict(vars=n, clauses=m, nodes=len(nodes), components=0, learnt=len(used))))
        return

    if root == 1:                                          # no constraint
        with open(out + ".input", "w") as f:
            f.write(json.dumps([n, cs]) + "\n")
        with open(out + ".cert", "w") as f:
            f.write(f"library components\n0 := literal Formula {sh([n, cs])}\n1 := start 0\n2 := index 1\n3 := empty 1\n4 := literal list(int) []\n"
                    f"5 := literal Branch {sh([[], list(range(1, n + 1)), []])}\n6 := imply 1 2 3 4 5\n7 := whole 6\nfinish 7\n")
        print(json.dumps(dict(vars=n, clauses=m, nodes=0, components=1, learnt=0)))
        return

    # lemmas of nodes, in their order; clause steps
    lemmas = {}   # node -> [step]
    for i, s in steps.items():
        if s[0]:
            lemmas.setdefault(s[0], []).append(i)

    clause = lambda i: cs[i - 1] if i <= m else steps[i][1]

    def sources(i, node):
        """The clauses, and the lemmas of other nodes, behind step i."""
        cl, kid, todo, seen = [], {}, list(steps[i][2]), {i}
        while todo:
            j = todo.pop()
            if j in seen or j > m and j not in steps:      # the step that says that the root is false
                continue
            seen.add(j)
            if is_clause(j):
                cl.append(j)
            elif steps[j][0] == node or steps[j][0] in and_nodes:
                todo.extend(steps[j][2])
            elif steps[j][0] is not None:
                kid.setdefault(steps[j][0], j)
        return cl, kid

    and_nodes = {i for i, x in nodes.items() if x[0] == "and"}

    def flat(c, lits, free, kids):
        todo = [c]
        while todo:
            c = todo.pop()
            if c == 0:
                die("a branch without models")
            if c == 1:
                continue
            x = nodes[c]
            if x[0] == "and":
                todo.extend(x[1])
                lits.extend(x[2])
                free.extend(x[3])
            elif len(x[1]) == 2 and all(k == 1 and len(l) == 1 for l, k in x[1]) and c not in lemmas:
                free.append(abs(x[1][0][0][0]))
            else:
                kids.append(c)

    def propagate(outer, start, cl):
        true, order = {-l for l in outer} | set(start), []
        left, changed = cl, True
        why = {}
        while changed:
            changed, rest = False, []
            for i in left:
                open_ = [l for l in clause(i) if -l not in true]
                if len(open_) == 1:
                    if open_[0] not in true:
                        true.add(open_[0])
                        why[open_[0]] = i
                        order.append((i, open_[0]))
                        changed = True
                elif open_:
                    rest.append(i)
                else:
                    return true, order, why, i
            left = rest
        return true, order, why, None

    # components, keyed by the lemma of the node
    components, order = {}, []
    stats = dict(two=0, one=0)

    def plan(node, step):
        """How to make the component for this lemma: outer, arcs [(lits, free, hints, kids)], decision."""
        if step is None:       # the root is an AND: only clauses of F and components
            arcs, outer = [([], node)], []
            cl, kid = sources(lemmas[root][-1] if root in lemmas else last, root)
        else:
            outer = steps[step][1]
            cl, kid = sources(step, node)
            arcs = nodes[node][1] if nodes[node][0] == "or" else [([], node)]
        arcs = [a for a in arcs if a[1] != 0]
        res = []
        for lits, c in arcs:
            ls, fr, ks = list(lits), [], []
            flat(c, ls, fr, ks)
            ks = [(k, kid.get(k, lemmas[k][-1])) for k in ks]
            res.append((sorted(ls, key=abs), sorted(fr), ks))

        def hints(start, ls, ks):
            true, od, why, bad = propagate(outer, start, cl)
            need = [l for l in ls] + [-l for k, i in ks for l in steps[i][1]]
            if bad is None and not all(l in true for l in need):
                return None
            if bad is not None:
                return None
            used, todo = set(), [l for l in need]
            while todo:
                l = todo.pop()
                if l in why and why[l] not in used:
                    used.add(why[l])
                    todo.extend(-x for x in clause(why[l]) if x != l)
            return [i for i, _ in od if i in used]
        if len(res) == 1:
            ls, fr, ks = res[0]
            h = hints([], ls, ks)
            if h is None:
                die(f"node {node}: its only branch does not follow by unit propagation")
            return outer, None, [(ls, fr, h, ks)]
        if len(res) != 2:
            die(f"node {node} has {len(res)} branches")
        for d in res[0][0]:
            if -d in res[1][0]:
                a = hints([d], res[0][0], res[0][2])
                b = hints([-d], res[1][0], res[1][2]) if a is not None else None
                if b is not None:
                    return outer, d, [(*res[0][:2], a, res[0][2]), (*res[1][:2], b, res[1][2])]
        die(f"node {node}: no decision explains its branches")

    root_key = (root, lemmas[root][-1] if root in lemmas and nodes.get(root, ("and",))[0] == "or" else None)
    stack = [(root_key, False)]
    plans, vars_ = {}, {}
    while stack:
        key, done = stack.pop()
        if done:
            v = set()
            pl = plans[key]
            ls, fr, _, ks = pl[2][0]
            v = {abs(l) for l in ls} | set(fr)
            for k in ks:
                v |= vars_[k]
            vars_[key] = v
            order.append(key)
        elif key not in plans:
            plans[key] = plan(*key)
            stack.append((key, True))
            for a in plans[key][2]:
                for k in a[3]:
                    if k not in plans:
                        stack.append((k, False))

    uses = dict.fromkeys(order, 0)
    for key in order:
        for a in plans[key][2]:
            for k in a[3]:
                uses[k] += 1

    used, index = learnt([h for k in order for a in plans[k][2] for h in a[2]])

    with open(out + ".input", "w") as f:
        f.write(json.dumps([n, cs]) + "\n")
    with open(out + ".cert", "w") as f:
        f.write("library components\n")
        at = 0

        def put(s):
            nonlocal at
            f.write(f"{at} := {s}\n")
            at += 1
            return at - 1
        F = put("literal Formula " + sh([n, cs]))
        D = put(f"start {F}")
        for l in learn(used, index):
            x = put("literal list(Rup) " + l)
            y = put(f"learn {D} {x}")
            f.write(f"delete {D} {x}\n")
            D = y
        X = put(f"index {D}")
        unit = put(f"empty {D}")
        addr = {}

        def product(ks):
            ks = sorted(ks, key=lambda k: len(vars_[k]))
            if not ks:
                return unit, False
            a, own = addr[ks[0]], False
            for k in ks[1:]:
                b = put(f"product {a} {addr[k]}")
                if own:
                    f.write(f"delete {a}\n")
                a, own = b, True
            return a, own
        for key in order:
            outer, d, arcs = plans[key]
            brs = [[ls, fr, [index[h] for h in hs]] for ls, fr, hs, _ in arcs]
            dead = []
            ps = []
            for a in arcs:
                p, own = product(a[3])
                ps.append(p)
                if own:
                    dead.append(p)
            if d is None:
                x, y = put("literal list(int) " + sh(outer)), put("literal Branch " + sh(brs[0]))
                r = put(f"imply {D} {X} {ps[0]} {x} {y}")
                dead += [x, y]
                stats["one"] += 1
            else:
                x = put("literal Split " + sh([outer, d, brs[0], brs[1]]))
                r = put(f"split {D} {X} {ps[0]} {ps[1]} {x}")
                dead.append(x)
                stats["two"] += 1
            addr[key] = r
            for a in arcs:
                for k in a[3]:
                    uses[k] -= 1
                    if uses[k] == 0:
                        dead.append(addr[k])
            f.write("delete " + " ".join(map(str, dead)) + "\n")
        r = put(f"whole {addr[root_key]}")
        f.write(f"finish {r}\n")
    print(json.dumps(dict(vars=n, clauses=m, nodes=len(nodes), components=len(order), **stats, learnt=len(used), learnt_all=sum(1 for i, s in steps.items() if s[0] == 0),
                          sum_vars=sum(len(vars_[k]) for k in order), sum_outer=sum(len(plans[k][0]) for k in order),
                          sum_hints=sum(len(a[2]) for k in order for a in plans[k][2]))))


main(*sys.argv[1:])
