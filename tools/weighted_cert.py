#!/usr/bin/env python3
"""Writes a certificate for the library `weights` for a small weighted CNF, and prints the weighted count.

    tools/weighted_cert.py F.cnf F.cert        prints: [re, im, den]

It is a test tool, not a solver: it tries all assignments, so it is for formulas with few variables. It reads the CNF on its
own, by the rules of Ganak and the competition, and counts by brute force, so the checker's answer can be compared with it.
Nothing here is trusted: a wrong certificate is refused.
"""
import sys
from fractions import Fraction
from math import gcd


def rational(s):
    """A rational at the start of s: -3, 0.25, 1/4, 25e-2. Returns it and the rest."""
    i = 0
    sign = 1
    if s[:1] in ('+', '-'):
        sign = -1 if s[0] == '-' else 1
        i = 1
    j = i
    while j < len(s) and s[j].isdigit():
        j += 1
    if j == i:
        raise ValueError(s)
    x = Fraction(int(s[i:j]))
    fraction = False
    if s[j:j + 1] == '.':
        k = j + 1
        while k < len(s) and s[k].isdigit():
            k += 1
        if k == j + 1:
            raise ValueError(s)
        x += Fraction(int(s[j + 1:k]), 10 ** (k - j - 1))
        j = k
    elif s[j:j + 1] == '/':
        k = j + 1
        while k < len(s) and s[k].isdigit():
            k += 1
        if k == j + 1 or int(s[j + 1:k]) == 0:
            raise ValueError(s)
        x /= int(s[j + 1:k])
        j = k
        fraction = True
    if s[j:j + 1] in ('e', 'E'):
        if fraction:
            raise ValueError(s)
        k = j + 1
        esign = 1
        if s[k:k + 1] in ('+', '-'):
            esign = -1 if s[k] == '-' else 1
            k += 1
        m = k
        while m < len(s) and s[m].isdigit():
            m += 1
        if m == k:
            raise ValueError(s)
        x *= Fraction(10) ** (esign * int(s[k:m]))
        j = m
    return sign * x, s[j:]


def weight(s):
    """A weight: a rational, or a+bi. A pair (re, im)."""
    a, rest = rational(s)
    if rest == '':
        return (a, Fraction(0))
    if rest[0] not in '+-':
        raise ValueError(s)
    b, tail = rational(rest[1:])
    if tail != 'i':
        raise ValueError(s)
    return (a, -b if rest[0] == '-' else b)


def mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def add(a, b):
    return (a[0] + b[0], a[1] + b[1])


ONE = (Fraction(1), Fraction(0))
ZERO = (Fraction(0), Fraction(0))


def triple(x):
    """(re + im i) / den, in lowest terms."""
    den = x[0].denominator * x[1].denominator // gcd(x[0].denominator, x[1].denominator)
    return [int(x[0] * den), int(x[1] * den), den]


def read(path):
    n = None
    clauses, clause, shown, given, opt = [], [], None, {}, []
    for line in open(path):
        ws = line.split()
        if not ws:
            continue
        if ws[0] == 'c':
            if ws[1:3] == ['p', 'show']:
                shown = sorted(set(int(v) for v in ws[3:-1]))
            elif ws[1:3] == ['p', 'optshow']:     # with weights, these are shown too
                opt = [int(v) for v in ws[3:-1]]
            elif ws[1:3] == ['p', 'weight']:
                given[int(ws[3])] = weight(''.join(ws[4:-1]))
        elif ws[0] == 'p':
            n = int(ws[2])
        else:
            for w in ws:
                if int(w) == 0:
                    clauses.append(clause)
                    clause = []
                else:
                    clause.append(int(w))
    if shown is None:
        shown = list(range(1, n + 1))
    shown = sorted(set(shown) | set(opt))
    weights = []
    for v in range(1, n + 1):
        p, q = given.get(v), given.get(-v)
        if (p is None and q is None) or v not in shown:     # a weight of a hidden variable does not count
            p, q = ONE, ONE
        elif q is None:
            q = (1 - p[0], -p[1])
        elif p is None:
            p = (1 - q[0], -q[1])
        weights.append((p, q))
    return n, clauses, shown, weights


def read_factor(path):
    """The factor of the lines 'c MUST MULTIPLY BY FACTOR 0': the last one counts. None if there is none."""
    f = None
    for line in open(path):
        ws = line.split()
        if ws[:4] == ['c', 'MUST', 'MULTIPLY', 'BY']:
            if len(ws) < 6 or ws[-1] != '0':
                raise ValueError(line)
            f = weight(''.join(ws[4:-1]))
    return f


def data(x):
    return str(x).replace(' ', '')


class Writer:
    def __init__(self, n, clauses, shown, weights, out):
        self.n, self.clauses, self.shown, self.weights, self.out = n, [list(c) for c in clauses], shown, weights, out
        self.order = shown + [v for v in range(1, n + 1) if v not in shown]
        self.next = 0
        self.out.write('library weights\n')
        problem = [[n, clauses], shown, [[triple(p), triple(q)] for p, q in weights]]
        self.P = self.literal('WProblem', problem)
        self.F = self.call('wformula', self.P)
        self.D = self.call('start', self.F)
        self.X = self.call('index', self.D)
        self.show = self.literal('int', sum(1 << v for v in shown))
        self.W = self.call('weights', self.P)
        self.empty = self.call('wempty', self.D, self.show, self.W)

    def line(self, text):
        self.out.write(f'{self.next} := {text}\n')
        self.next += 1
        return self.next - 1

    def literal(self, kind, value):
        return self.line(f'literal {kind} {data(value)}')

    def call(self, f, *args):
        return self.line(f + ''.join(f' {a}' for a in args))

    def learn(self, clause, hints):
        self.D = self.call('learn', self.D, self.literal('list(Rup)', [[clause, hints]]))
        self.clauses.append(clause)
        return len(self.clauses) - 1

    def lit_weight(self, l):
        return self.weights[abs(l) - 1][0 if l > 0 else 1]

    def reduced(self, comp, x):
        return self.call('wsame', comp, self.literal('Num', triple(x)))

    def solve(self, k, dec):
        """('fail', i): clause i has only negations of the decisions. ('model', literals): a way to set the hidden variables.
        ('comp', entry, x): the component of the variables from place k on, and its weighted count."""
        false = set(-d for d in dec)
        for i, c in enumerate(self.clauses):
            if all(l in false for l in c):
                return ('fail', i)
        if k == self.n:
            return ('model', []) if len(self.shown) < self.n else ('comp', self.empty, ONE)
        v = self.order[k]
        hidden = k >= len(self.shown)
        sides = []
        for l in (v, -v):
            r = self.solve(k + 1, dec + [l])
            if r[0] == 'fail' and -l not in self.clauses[r[1]]:
                return r
            if hidden and r[0] == 'model':
                return ('model', [l] + r[1])
            if not hidden and r[0] == 'model':
                # the first place after the shown variables: one way to set the hidden ones is enough
                away = [-d for d in dec + [l]]
                comp = self.call('wimply', self.D, self.X, self.empty, self.literal('list(int)', away),
                                 self.literal('Branch', [[], r[1], [], []]))
                r = ('comp', comp, ONE)
            sides.append((l, r))
        away = self.literal('list(int)', [-d for d in dec]) if not hidden else None
        (l1, r1), (l0, r0) = sides
        if r1[0] == 'fail' and r0[0] == 'fail':
            return ('fail', self.learn([-d for d in dec], [r1[1], r0[1]]))
        if r1[0] == 'fail' or r0[0] == 'fail':
            (l, good), (_, bad) = (sides[1], sides[0]) if r1[0] == 'fail' else (sides[0], sides[1])
            comp = self.call('wimply', self.D, self.X, good[1], away, self.literal('Branch', [[l], [], [], [bad[1]]]))
            x = mul(good[2], self.lit_weight(l))
            return ('comp', self.reduced(comp, x), x)
        split = self.literal('Split', [[-d for d in dec], v, [[v], [], [], []], [[-v], [], [], []]])
        comp = self.call('wsplit', self.D, self.X, r1[1], r0[1], split)
        x = add(mul(r1[2], self.lit_weight(v)), mul(r0[2], self.lit_weight(-v)))
        return ('comp', self.reduced(comp, x), x)

    def run(self):
        r = self.solve(0, [])
        if r[0] == 'fail':
            self.call('wunsat', self.D, self.literal('int', r[1]), self.P)
            return ZERO
        if r[0] == 'model':     # no shown variable
            comp = self.call('wimply', self.D, self.X, self.empty, self.literal('list(int)', []),
                             self.literal('Branch', [[], r[1], [], []]))
            r = ('comp', comp, ONE)
        self.call('wwhole', r[1], self.P)
        return r[2]


def brute(n, clauses, shown, weights):
    total = ZERO
    seen = set()
    for bits in range(1 << n):
        a = [None] + [bool(bits >> (v - 1) & 1) for v in range(1, n + 1)]
        if all(any(a[abs(l)] == (l > 0) for l in c) for c in clauses):
            key = tuple(a[v] for v in shown)
            if key not in seen:
                seen.add(key)
                x = ONE
                for v in shown:
                    x = mul(x, weights[v - 1][0 if a[v] else 1])
                total = add(total, x)
    return total


def main():
    n, clauses, shown, weights = read(sys.argv[1])
    with open(sys.argv[2], 'w') as out:
        x = Writer(n, clauses, shown, weights, out).run()
    assert x == brute(n, clauses, shown, weights), 'the search and the brute force differ'
    t = triple(x)
    print(f'[{t[0]}, {t[1]}, {t[2]}]')


if __name__ == '__main__':
    main()
