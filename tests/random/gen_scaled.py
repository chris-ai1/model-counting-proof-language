# Random small weighted formulas as in gen_warjun.py, with weights of hidden variables, which do not count, and lines
# 'c MUST MULTIPLY BY F 0': rational, decimal, 0, negative and complex factors, sometimes two lines (the last one counts), sometimes
# with 'c t mc' and no weights, and then an integer. tools/warjun_cert.py writes the certificate (library scaled if there is a
# factor, warjun if not), and the count must be that of brute force, times the factor.
# python3 tests/random/gen_scaled.py SEED N OUTDIR      from the top of the repository, after tests/run.sh
# For each formula, also:
#   a changed number in the certificate       refused, or the same count
#   a changed weight of a shown variable       refused, or the count of the changed input
#   a changed weight of a hidden variable      the same count: it does not count
#   a changed factor                           refused, or the count of the changed input. The tool writes the input as a literal,
#                                              so it is refused; Ganak's certificates take the factor from address 0 and prove it
import collections, io, os, random, re, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "tools"))
import gen_warjun as G
import warjun_cert as W
from fractions import Fraction
from weighted_cert import mul, read_factor, triple, weight
BIN = ".lake/build/bin/"
def factor(rnd):
    k = rnd.randint(0, 4)
    if k == 0: return "0"
    if k == 1: return f"-{rnd.randint(1, 9)}/{rnd.randint(1, 7)}"
    return G.number(rnd)
def formula(rnd):
    lines = G.formula(rnd).split("\n")
    n = int(lines[0].split()[2])
    show = [int(v) for v in lines[2].split()[3:-1]]
    hidden = [v for v in range(1, n + 1) if v not in show]
    for v in hidden:                                                 # they do not count
        if rnd.random() < 0.5: lines.insert(3, f"c p weight {rnd.choice([v, -v])} {G.number(rnd)} 0")
    if rnd.random() < 0.6:
        if rnd.random() < 0.2: lines.insert(1, f"c MUST MULTIPLY BY {factor(rnd)} 0")   # not the last one
        lines.append(f"c MUST MULTIPLY BY {factor(rnd)} 0")
        if rnd.random() < 0.15:                                      # no weights at all
            task = rnd.choice(["c t mc", "c t pmc", ""])
            lines = [l for l in lines if not l.startswith("c p weight") and not l.startswith("c t")] + [task]
            if task:                                                 # then the factor is an integer
                lines = [f"c MUST MULTIPLY BY {rnd.randint(-9, 9)} 0" if l.startswith("c MUST") else l for l in lines]
    return "\n".join(lines) + "\n"
def count(path):
    n, cls, show, weights = W.read(path)
    f = read_factor(path)
    x = W.brute(n, cls, show, weights)
    return triple(x if f is None else mul(f, x))
def run(cert, cnf):
    lib = open(cert).readline().split()[1]
    p = subprocess.run([BIN + "check-" + lib, cert, cnf], capture_output=True, text=True)
    m = re.fullmatch(r"PROVEN \[(-?\d+), (-?\d+), (-?\d+)\]", p.stdout.strip())
    if m and p.returncode == 0: return [int(m[1]), int(m[2]), int(m[3])]
    if p.returncode == 1 and p.stdout.startswith("REJECTED "): return None
    sys.exit(f"unexpected: {p.stdout}{p.stderr}")
def same(a, b):
    return a is not None and a[2] > 0 and a[0] * b[2] == b[0] * a[2] and a[1] * b[2] == b[1] * a[2]
def changed(text, pick, rnd):
    """The CNF with one weight or factor line changed, or None if it has none of that kind."""
    lines = text.split("\n")
    cand = [i for i, l in enumerate(lines) if pick(l)]
    if not cand: return None
    i = rnd.choice(cand)
    ws = lines[i].split()
    k = 4                                                   # "c p weight L" and "c MUST MULTIPLY BY" are four words
    re_, im = weight("".join(ws[k:-1]))
    re_ += Fraction(rnd.choice([-1, 1]), rnd.randint(2, 5))
    new = f"{re_.numerator}/{re_.denominator}" + ("" if im == 0 else f"{'+' if im >= 0 else '-'}{abs(im.numerator)}/{im.denominator}i")
    return "\n".join(lines[:i] + [" ".join(ws[:k] + [new, "0"])] + lines[i + 1:])
if __name__ == "__main__":
    rnd = random.Random(int(sys.argv[1])); N = int(sys.argv[2]); out = sys.argv[3]
    res = collections.Counter()
    def fail(it, what):
        sys.exit(f"case {it}: {what}. See {out}/s.cnf and {out}/s.cert")
    for it in range(N):
        text = formula(rnd)
        open(f"{out}/s.cnf", "w").write(text)
        n, cls, show, weights = W.read(f"{out}/s.cnf")
        f = read_factor(f"{out}/s.cnf")
        buf = io.StringIO()
        flags = [rnd.random() < 0.5 for _ in range(2)] + [rnd.random() < 0.15]
        x = W.Writer(n, cls, show, weights, buf, *flags, factor=f).run()
        want = count(f"{out}/s.cnf")
        if triple(x) != want: fail(it, "the tool and brute force differ")
        open(f"{out}/s.cert", "w").write(buf.getvalue())
        got = run(f"{out}/s.cert", f"{out}/s.cnf")
        if not same(got, want): fail(it, f"proves {got}, the count is {want}")
        res["ok"] += 1
        res["factor"] += f is not None
        res["factor 0"] += f is not None and f == (0, 0)
        res["negative factor"] += f is not None and f[0] < 0
        res["complex factor"] += f is not None and f[1] != 0
        res["two factors"] += text.count("c MUST") > 1
        res["hidden weights"] += any(l.startswith("c p weight") and abs(int(l.split()[3])) not in show for l in text.split("\n"))
        # a number in the certificate
        lines = buf.getvalue().split("\n")
        cand = [i for i, l in enumerate(lines) if " := literal " in l and re.search(r"\d", l.split(" ", 4)[-1])]
        i = rnd.choice(cand)
        head, val = lines[i].rsplit(" ", 1)
        k = rnd.choice(list(re.finditer(r"-?\d+", val)))
        lines[i] = head + " " + val[:k.start()] + str(int(k.group()) + rnd.choice([-2, -1, 1, 2])) + val[k.end():]
        open(f"{out}/m.cert", "w").write("\n".join(lines))
        got = run(f"{out}/m.cert", f"{out}/s.cnf")
        if got is not None and not same(got, want): fail(it, f"a changed certificate proves {got}, the count is {want}")
        res["certificate changed: refused" if got is None else "certificate changed: same count"] += 1
        # the input
        for kind, pick in (("shown weight", lambda l: l.startswith("c p weight") and abs(int(l.split()[3])) in show),
                           ("hidden weight", lambda l: l.startswith("c p weight") and abs(int(l.split()[3])) not in show),
                           ("factor", lambda l: l.startswith("c MUST"))):
            t = changed(text, pick, rnd)
            if t is None: continue
            open(f"{out}/c.cnf", "w").write(t)
            other = count(f"{out}/c.cnf")
            got = run(f"{out}/s.cert", f"{out}/c.cnf")
            if kind == "hidden weight" and not same(got, other): fail(it, f"with another {kind}, proves {got}, the count is {other}")
            if got is not None and not same(got, other): fail(it, f"with another {kind}, proves {got}, the count is {other}")
            if kind == "hidden weight" and other != want: fail(it, "a hidden weight changes the count")
            res[f"{kind} changed: " + ("refused" if got is None else "its count")] += 1
    print(dict(res))
