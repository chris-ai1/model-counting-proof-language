#!/usr/bin/env python3
"""Turns the result of a SAT solver into a certificate for sat.lib.

usage: from_sat.py sat F.cnf SOLUTION OUT        SOLUTION has the model in lines 'v 1 -2 .. 0', as solvers print it
       from_sat.py unsat F.cnf PROOF.lrat OUT    a text LRAT proof, for example from `cadical --lrat --no-binary F.cnf PROOF.lrat`
                                                 (a DRAT proof can be turned into one with drat-trim)
Writes OUT.cert and OUT.input.
"""
import json, sys
from collections import defaultdict

LINE = 1000000                                            # about how long a line may get
sh = lambda x: json.dumps(x, separators=(",", ":"))


def die(m):
    sys.exit("from_sat: " + m)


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


def sat(n, cs, name, f):
    model = [int(x) for line in open(name) if line.startswith("v") for x in line.split()[1:]]
    model = [l for l in model if 0 < abs(l) <= n]
    if not model and any(cs) or [] in cs:
        die("no model in " + name)
    f.write(f"1 := literal list(int) {sh(model)}\n2 := sat 0 1\nfinish 2\n")


def unsat(n, cs, name, f):
    size, last = max(n, 1), None
    at, text = {}, {}                                     # number in the proof -> number in the certificate, and the clause
    occ = defaultdict(set)                                # literal -> clauses with it that are there

    def add(i, c):
        at[i], text[i] = len(at), c
        for l in c:
            occ[l].add(i)

    def steps():
        """The lines of the proof, each as [drop, clause, pivot, hints]."""
        nonlocal size, last
        drop = []
        for line in open(name):
            t = line.split()
            if not t or t[0] == "c":
                continue
            if t[1] == "d":
                for i in map(int, t[2:-1]):
                    for l in text.pop(i):
                        occ[l].discard(i)
                    drop.append(at[i])
                continue
            x = list(map(int, t))
            z = x.index(0)
            c, hints = x[1:z], x[z + 1:-1]
            size = max([size] + [abs(l) for l in c])
            k = next((k for k, h in enumerate(hints) if h < 0), len(hints))
            first = [at[h] for h in hints[:k]]
            pivot, goals = 0, [first]
            if k < len(hints) or c and not hints:         # RAT, on the first literal
                own, cur = {}, None
                for h in hints[k:]:
                    if h < 0:
                        cur = own[-h] = []
                    else:
                        cur.append(at[h])
                pivot, goals = c[0], [first + own.get(i, []) for i in sorted(occ[-c[0]], key=at.get) if c[0] not in text[i]]
            c = list(dict.fromkeys(c))
            add(x[0], c)
            yield [drop, c, pivot, goals]
            drop = []
            if not c:
                last = at[x[0]]
                return
    for i, c in enumerate(cs):
        add(i + 1, c)
    f.write("1 := start 0\n")
    s, a = 1, 2

    def put(piece):
        nonlocal s, a
        f.write(f"{a} := literal int {size}\n{a + 1} := literal list(Lemma) [{','.join(piece)}]\n"
                f"{a + 2} := refine {s} {a} {a + 1}\ndelete {s} {a} {a + 1}\n")
        s, a = a + 2, a + 3
    piece, long = [], 0
    if [] in cs:
        last = cs.index([])
    else:
        for step in steps():
            piece.append(sh(step))
            long += len(piece[-1])
            if long > LINE:
                put(piece)
                piece, long = [], 0
        if piece:
            put(piece)
    if last is None:
        die("the proof has no empty clause")
    f.write(f"{a} := literal int {last}\n{a + 1} := unsat {s} {a}\nfinish {a + 1}\n")


if len(sys.argv) != 5 or sys.argv[1] not in ("sat", "unsat"):
    die("usage: from_sat.py sat|unsat F.cnf RESULT OUT")
n, cs = read_cnf(sys.argv[2])
with open(sys.argv[4] + ".input", "w") as f:
    f.write(sh([n, cs]) + "\n")
with open(sys.argv[4] + ".cert", "w") as f:
    f.write(f"library sat\n0 := literal Formula {sh([n, cs])}\n")
    (sat if sys.argv[1] == "sat" else unsat)(n, cs, sys.argv[3], f)
