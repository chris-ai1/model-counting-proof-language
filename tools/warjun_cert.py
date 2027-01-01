#!/usr/bin/env python3
"""Writes a certificate for the library `warjun` for a small weighted CNF, with projection, and prints the weighted count.

    tools/warjun_cert.py [--any] [--opt] [--plain] F.cnf F.cert        prints: [re, im, den]

If the CNF has a line 'c MUST MULTIPLY BY FACTOR 0', the certificate is for the library `scaled`, and ends in `scaled`: the count is
the factor times the weighted count.

It does to the problem what Arjun does to a weighted one, then searches, and then takes the steps back, in one certificate:

    a unit clause of a shown variable          its weight is a factor (wunit)
    two shown variables that two clauses of    the weights of one go to the other (wequal)
    the formula make equal or opposite
    such variables need not be shown           (wreproject, with `determined` of arjun.lib)
    a shown variable that is in no clause      the sum of its weights is a factor (wfree)
    a literal with the weight 0                a unit clause against it, before all other steps (wzero). With --plain, the
                                               search is for the problem that wunits makes

    --opt     the search also decides hidden variables that are equal or opposite to a shown one (wreproject, the other way)
    --any     what is left below the shown variables is counted without weights, by a search of components.lib that decides
              hidden variables, and taken over by wany. Without it, one way to set them is given, as in weights.lib
    --plain   none of Arjun's steps: only the search

It is a test tool, not a solver: it tries all assignments, so it is for formulas with few variables. Only steps that can be
read off the clauses are taken. Nothing here is trusted: a wrong certificate is refused.
"""
import os
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from weighted_cert import ONE, ZERO, add, brute, data, mul, read, read_factor, triple  # noqa: E402


def pair(p):
    return [triple(p[0]), triple(p[1])]


class Writer:
    def __init__(self, n, clauses, shown, weights, out, any_=False, opt=False, plain=False, factor=None):
        self.n, self.F0, self.S0, self.w0, self.out = n, [list(c) for c in clauses], list(shown), list(weights), out
        self.any, self.opt, self.plain, self.factor = any_, opt, plain, factor
        self.next = 0
        self.out.write('library scaled\n' if factor is not None else 'library warjun\n')

    # Lines

    def line(self, text):
        self.out.write(f'{self.next} := {text}\n')
        self.next += 1
        return self.next - 1

    def literal(self, kind, value):
        return self.line(f'literal {kind} {data(value)}')

    def call(self, f, *args):
        return self.line(f + ''.join(f' {a}' for a in args))

    def ints(self, xs):
        return self.literal('list(int)', list(xs))

    def int(self, x):
        return self.literal('int', x)

    # What Arjun does. Each step is kept as what has to be written after the search to take it back.

    def simplify(self):
        """Gives the problem for the search: its shown variables and weights. self.back has the steps, first one first."""
        F, n = self.F0, self.n
        w = list(self.w0)
        S = list(self.S0)
        self.back = []
        gone = {}                                   # variable -> why the others determine it
        if self.plain:
            return S, w
        for i, c in enumerate(F):                   # units
            if len(c) == 1 and abs(c[0]) in S and abs(c[0]) not in gone:
                v = abs(c[0])
                self.back.append(('unit', i, v, 0 if c[0] > 0 else 1, w[v - 1]))
                w[v - 1] = (ONE, ONE)
                gone[v] = ('unit', i, c[0])
        for x in S:                                 # equal or opposite
            if x in gone:
                continue
            for y in S:
                if y == x or y in gone or x in gone:
                    continue
                for flip, (a, b) in enumerate((([-x, y], [x, -y]), ([-x, -y], [x, y]))):
                    if a in F and b in F and x not in gone:
                        i, j = F.index(a), F.index(b)
                        self.back.append(('equal', i, j, x, y, flip, w[x - 1], w[y - 1]))
                        px = w[x - 1]
                        w[y - 1] = (mul(w[y - 1][0], px[flip]), mul(w[y - 1][1], px[1 - flip]))
                        w[x - 1] = (ONE, ONE)
                        gone[x] = ('equal', i, j, y, flip)
        if gone:                                    # these need not be shown
            small = [v for v in S if v not in gone]
            self.back.append(('reproject', small, S, dict(gone), S))
            S = small
        used = set(abs(l) for c in F for l in c)
        for v in list(S):                           # in no clause
            if v not in used:
                self.back.append(('free', v, list(S)))
                S = [u for u in S if u != v]
        if self.opt:                                # hidden ones that the search may decide
            more = {}
            for h in range(1, n + 1):
                if h in self.S0 or h in more:
                    continue
                for y in S:
                    for flip, (a, b) in enumerate((([-h, y], [h, -y]), ([-h, -y], [h, y]))):
                        if a in F and b in F and h not in more:
                            more[h] = ('equal', F.index(a), F.index(b), y, flip)
            if more:
                big = sorted(S + list(more))
                self.back.append(('reproject', S, big, more, S))
                S = big
        return S, w

    def determined(self, small, big, why):
        """An entry Determined(F, small, big). why[v] says which clauses make v, which is only in big, the same in two copies of F."""
        n, m = self.n, len(self.F0)
        F2 = self.call('twice', self.Fe, self.int(sum(1 << v for v in small)))
        D2 = self.call('start', F2)
        nxt = 2 * m                                 # the number of the next clause of D2
        steps, ids = [], {}
        copy = lambda v: v if v in small else n + 1 + v

        def same(y):                                # y is true in the copy if it is here, and the other way round: the hints
            return ([], []) if y in small else ([ids[y][0]], [ids[y][1]])

        # a variable can depend on one that went later, so those come first
        for v in reversed(list(why)):
            r = why[v]
            if r[0] == 'unit':
                _, i, l = r
                a, b = ([m + i], [i]) if l > 0 else ([i], [m + i])
            else:
                _, i, j, y, flip = r
                up, down = same(y)
                if flip == 0:
                    a, b = [i] + up + [m + j], [j] + down + [m + i]
                else:
                    a, b = [i] + down + [m + j], [j] + up + [m + i]
            steps.append([[-v, copy(v)], a])
            steps.append([[v, -copy(v)], b])
            ids[v] = (nxt, nxt + 1)
            nxt += 2
        D2 = self.call('learn', D2, self.literal('list(Rup)', steps))
        flat = [i for v in sorted(why) for i in ids[v]]
        return self.call('determined', D2, self.Fe, self.int(sum(1 << v for v in small)), self.int(sum(1 << v for v in big)),
                         self.ints(flat))

    # The search

    def learn(self, clause, hints):
        self.D = self.call('learn', self.D, self.literal('list(Rup)', [[clause, hints]]))
        self.clauses.append(clause)
        return len(self.clauses) - 1

    def lit_weight(self, l):
        return self.weights[abs(l) - 1][0 if l > 0 else 1]

    def failed(self, dec):
        false = set(-d for d in dec)
        for i, c in enumerate(self.clauses):
            if all(l in false for l in c):
                return i
        return None

    def model(self, k, dec):
        """('fail', i), or ('model', literals): a way to set the hidden variables from place k on."""
        i = self.failed(dec)
        if i is not None:
            return ('fail', i)
        if k == self.n:
            return ('model', [])
        v = self.order[k]
        fails = []
        for l in (v, -v):
            r = self.model(k + 1, dec + [l])
            if r[0] == 'model':
                return ('model', [l] + r[1])
            if -l not in self.clauses[r[1]]:
                return r
            fails.append(r[1])
        return ('fail', self.learn([-d for d in dec], fails))

    def count(self, k, dec):
        """('fail', i), or ('comp', entry, number): a Component of components.lib for the hidden variables from place k on,
        where all variables are shown, so the number is that of the models."""
        i = self.failed(dec)
        if i is not None:
            return ('fail', i)
        if k == self.n:
            return ('comp', self.uempty, 1)
        v = self.order[k]
        sides = []
        for l in (v, -v):
            r = self.count(k + 1, dec + [l])
            if r[0] == 'fail' and -l not in self.clauses[r[1]]:
                return r
            sides.append((l, r))
        away = [-d for d in dec]
        (l1, r1), (l0, r0) = sides
        if r1[0] == 'fail' and r0[0] == 'fail':
            return ('fail', self.learn(away, [r1[1], r0[1]]))
        if r1[0] == 'fail' or r0[0] == 'fail':
            (l, good), (_, bad) = (sides[1], sides[0]) if r1[0] == 'fail' else (sides[0], sides[1])
            comp = self.call('imply', self.D, self.X, good[1], self.ints(away), self.literal('Branch', [[l], [], [], [bad[1]]]))
            return ('comp', comp, good[2])
        split = self.literal('Split', [away, v, [[v], [], [], []], [[-v], [], [], []]])
        return ('comp', self.call('split', self.D, self.X, r1[1], r0[1], split), r1[2] + r0[2])

    def tail(self, k, dec):
        """What is left when all shown variables are set: ('fail', i), or ('comp', entry, 1)."""
        if k == self.n:
            return ('comp', self.empty, ONE)
        if self.any:
            r = self.count(k, dec)
            if r[0] == 'fail':
                return r
            return ('comp', self.call('wany', r[1], self.show, self.W), ONE)
        r = self.model(k, dec)
        if r[0] == 'fail':
            return r
        comp = self.call('wimply', self.D, self.X, self.empty, self.ints([-d for d in dec]), self.literal('Branch', [[], r[1], [], []]))
        return ('comp', comp, ONE)

    def solve(self, k, dec):
        """('fail', i): clause i has only negations of the decisions. ('comp', entry, x): the component of the variables from
        place k on, and its weighted count."""
        i = self.failed(dec)
        if i is not None:
            return ('fail', i)
        if k == len(self.shown):
            return self.tail(k, dec)
        v = self.order[k]
        sides = []
        for l in (v, -v):
            r = self.solve(k + 1, dec + [l])
            if r[0] == 'fail' and -l not in self.clauses[r[1]]:
                return r
            sides.append((l, r))
        away = [-d for d in dec]
        (l1, r1), (l0, r0) = sides
        if r1[0] == 'fail' and r0[0] == 'fail':
            return ('fail', self.learn(away, [r1[1], r0[1]]))
        if r1[0] == 'fail' or r0[0] == 'fail':
            (l, good), (_, bad) = (sides[1], sides[0]) if r1[0] == 'fail' else (sides[0], sides[1])
            comp = self.call('wimply', self.D, self.X, good[1], self.ints(away), self.literal('Branch', [[l], [], [], [bad[1]]]))
            x = mul(good[2], self.lit_weight(l))
        else:
            split = self.literal('Split', [away, v, [[v], [], [], []], [[-v], [], [], []]])
            comp = self.call('wsplit', self.D, self.X, r1[1], r0[1], split)
            x = add(mul(r1[2], self.lit_weight(v)), mul(r0[2], self.lit_weight(-v)))
        return ('comp', self.call('wsame', comp, self.literal('Num', triple(x))), x)

    def run(self):
        n = self.n
        # Literals with the weight 0 first: the other steps, and the search, are for the formula with unit clauses against them.
        zero = [l for v in self.S0 for l in (v, -v) if self.w0[v - 1][0 if l > 0 else 1] == ZERO]
        before = self.F0
        if zero:
            self.F0 = before + [[-l] for l in zero]
        S, w = self.simplify()
        self.shown, self.weights = S, w
        self.clauses = [list(c) for c in self.F0]
        self.order = S + [v for v in range(1, n + 1) if v not in S]
        if zero:
            P0 = self.literal('WProblem', [[n, before], self.S0, [pair(p) for p in self.w0]])
        if zero and self.plain:
            self.P = self.call('wunits', P0, self.ints(zero))
        else:
            self.P = self.literal('WProblem', [[n, self.F0], S, [pair(p) for p in w]])
        self.Fe = self.call('wformula', self.P)
        self.D = self.D0 = self.call('start', self.Fe)
        self.X = self.call('index', self.D)
        self.show = self.int(sum(1 << v for v in S))
        self.W = self.call('weights', self.P)
        self.empty = self.call('wempty', self.D, self.show, self.W)
        if self.any:
            every = self.int((1 << (n + 1)) - 2)
            self.uempty = self.call('empty', self.D, every, every)
        r = self.solve(0, [])
        if r[0] == 'fail':
            c, x = self.call('wunsat', self.D, self.int(r[1]), self.P), ZERO
        else:
            c, x = self.call('wwhole', r[1], self.P), r[2]
        for step in reversed(self.back):            # back to the problem of the input
            if step[0] == 'reproject':
                _, small, big, why, show = step
                c = self.call('wreproject', self.determined(small, big, why), c, self.ints(show))
            elif step[0] == 'free':
                _, v, show = step
                c = self.call('wfree', c, self.int(v), self.ints(show))
                x = mul(x, add(*w[v - 1]))
            elif step[0] == 'equal':
                _, i, j, a, b, flip, pa, pb = step
                c = self.call('wequal', self.D0, self.int(i), self.int(j), c, self.int(a), self.int(b), self.int(flip),
                              self.literal('list(Num)', pair(pa)), self.literal('list(Num)', pair(pb)))
            else:
                _, i, v, side, p = step
                c = self.call('wunit', self.D0, self.int(i), c, self.int(v), self.int(side), self.literal('list(Num)', pair(p)))
                x = mul(x, p[side])
            c = self.call('renumber', c, self.literal('Num', triple(x)))
        if zero:
            c = self.call('wzero', c, P0, self.ints(zero))
        if self.factor is not None:
            S = self.literal('SProblem', [[[n, before], self.S0, [pair(p) for p in self.w0]], triple(self.factor)])
            self.call('scaled', c, S)
            x = mul(self.factor, x)
        return x


def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    flags = set(a for a in sys.argv[1:] if a.startswith('--'))
    n, clauses, shown, weights = read(args[0])
    factor = read_factor(args[0])
    with open(args[1], 'w') as out:
        x = Writer(n, clauses, shown, weights, out, '--any' in flags, '--opt' in flags, '--plain' in flags, factor).run()
    want = brute(n, clauses, shown, weights)
    assert x == (want if factor is None else mul(factor, want)), 'the search and the brute force differ'
    t = triple(x)
    print(f'[{t[0]}, {t[1]}, {t[2]}]')


if __name__ == '__main__':
    main()
