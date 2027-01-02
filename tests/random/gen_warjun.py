# Random small weighted formulas, with projection, and a certificate for warjun.lib from tools/warjun_cert.py. The formulas have
# units, equal and opposite variables, variables in no clause and hidden variables, so that all steps are taken. The weights are
# fractions, decimals and complex numbers, and some are 0. The weighted count must be that of brute force.
# python3 tests/random/gen_warjun.py SEED N OUTDIR [ok|bad [BINARY]]     from the top of the repository, after tests/run.sh
# With "bad", one number of each certificate is changed: the checker must refuse it, or still give the right count, which
# may then be written in another way, such as [0, 0, 2] for 0.
# BINARY is ".lake/build/bin/check-warjun" if left out, the checker with the proof.
import collections, io, os, random, re, subprocess, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "tools"))
import warjun_cert as W
def number(rnd):
    k = rnd.randint(0, 5)
    if k == 0: return str(rnd.randint(-3, 4))
    if k == 1: return f"{rnd.randint(-5, 9)}/{rnd.randint(1, 7)}"
    if k == 2: return f"{rnd.randint(0, 3)}.{rnd.randint(0, 99):02d}"
    if k == 3: return f"{rnd.randint(1, 9)}e-{rnd.randint(0, 2)}"
    if k == 4: return f"{rnd.randint(-2, 3)}{rnd.choice('+-')}{rnd.randint(1, 3)}i"
    return f"0.{rnd.randint(0, 9)}{rnd.choice('+-')}{rnd.randint(1, 5)}/{rnd.randint(1, 4)}i"
def formula(rnd):
    n = rnd.randint(1, 7)
    show = sorted(rnd.sample(range(1, n + 1), rnd.randint(0, n)))
    cls = [[rnd.choice([-1, 1]) * v for v in rnd.sample(range(1, n + 1), rnd.randint(1, min(3, n)))] for _ in range(rnd.randint(0, 5))]
    for _ in range(rnd.randint(0, 1)):                       # units
        cls.insert(rnd.randint(0, len(cls)), [rnd.choice([-1, 1]) * rnd.randint(1, n)])
    for _ in range(rnd.randint(0, 2)):                       # equal or opposite
        if n >= 2:
            x, y = rnd.sample(show if len(show) >= 2 and rnd.random() < 0.7 else range(1, n + 1), 2)
            a, b = rnd.choice((([-x, y], [x, -y]), ([-x, -y], [x, y])))
            cls.insert(rnd.randint(0, len(cls)), a); cls.insert(rnd.randint(0, len(cls)), b)
    lines = [f"p cnf {n} {len(cls)}", rnd.choice(["c t pwmc", "c t wmc"]) if rnd.random() < 0.5 else "c t pwmc"]
    lines.append("c p show " + " ".join(map(str, show)) + " 0")
    for v in show:
        k = rnd.randint(0, 3)
        if k in (1, 3): lines.append(f"c p weight {v} {number(rnd)} 0")
        if k in (2, 3): lines.append(f"c p weight {-v} {number(rnd)} 0")
    lines += [" ".join(map(str, c)) + " 0" for c in cls]
    return "\n".join(lines) + "\n"
if __name__ == "__main__":
    rnd = random.Random(int(sys.argv[1])); N = int(sys.argv[2]); out = sys.argv[3]; bad = len(sys.argv) > 4 and sys.argv[4] == "bad"
    binary = sys.argv[5] if len(sys.argv) > 5 else ".lake/build/bin/check-warjun"
    res = collections.Counter(); steps = collections.Counter()
    for it in range(N):
        open(f"{out}/w.cnf", "w").write(formula(rnd))
        n, cls, show, weights = W.read(f"{out}/w.cnf")
        buf = io.StringIO()
        flags = [rnd.random() < 0.5 for _ in range(2)] + [rnd.random() < 0.15]
        x = W.Writer(n, cls, show, weights, buf, *flags).run()
        want = W.triple(W.brute(n, cls, show, weights))
        assert W.triple(x) == want, "the tool and brute force differ"
        lines = buf.getvalue().split("\n")
        for f in ("wany", "wreproject", "wunit", "wequal", "wfree", "wunsat", "wzero", "wunits"):
            steps[f] += any(f" := {f} " in l for l in lines)
        if bad:
            cand = [i for i, l in enumerate(lines) if " := literal " in l and re.search(r"\d", l.split(" ", 4)[-1])]
            i = rnd.choice(cand)
            head, val = lines[i].rsplit(" ", 1)
            k = rnd.choice(list(re.finditer(r"-?\d+", val)))
            lines[i] = head + " " + val[:k.start()] + str(int(k.group()) + rnd.choice([-2, -1, 1, 2])) + val[k.end():]
        open(f"{out}/w.cert", "w").write("\n".join(lines))
        r = subprocess.run([binary, f"{out}/w.cert", f"{out}/w.cnf"], capture_output=True, text=True).stdout.strip()
        m = re.fullmatch(r"(?:PROVEN|ACCEPTED) \[(-?\d+), (-?\d+), (-?\d+)\]", r)
        # a number can be written in many ways: [0, 0, 2] is 0 as well
        same = m and int(m[3]) > 0 and int(m[1]) * want[2] == want[0] * int(m[3]) and int(m[2]) * want[2] == want[1] * int(m[3])
        if same and (bad or r == f"PROVEN {want}" or r == f"ACCEPTED {want}"): res["same count" if bad else "ok"] += 1
        elif bad and r.startswith("REJECTED") and ("is refused" in r or "not an answer for this input" in r or "has not the form" in r or "is no" in r): res["refused"] += 1
        else:
            print("MISMATCH", it, r, want); os.replace(f"{out}/w.cert", f"{out}/bad{it}.cert"); os.replace(f"{out}/w.cnf", f"{out}/bad{it}.cnf"); sys.exit(1)
    print(dict(res), "certificates with each step:", dict(steps))
