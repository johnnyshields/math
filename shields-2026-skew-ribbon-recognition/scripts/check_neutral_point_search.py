r"""EXPLICIT NEUTRAL POINTS with nonvanishing corner determinant and coframe entries.

At a neutral point (no returned shift) of an ordinary finer J, the full Jacobi-Trudi matrix is singular.
For a few uniform choices of the free coordinates (all P_i, G_j equal to 1; to i+1, j+1; G supported on
the normalized column t only; P supported on the lowest rows only) the script counts how many
profiles have a one-dimensional left kernel with cf_N = 1, a nonzero proper corner determinant
det(h_{x-y}), x in X minus N, y in Y minus 0, and nonzero cf_{r+s} and cf^dag_{r+t}.  A candidate that
scores every instance would be a uniform witness; the output reports the counts and asserts that the LETTERS-FIRST point scores every instance: random letters h_1..h_{N-1}, then
G from the coframe equations T g = -b, h_N from the row N (so det M = 0), then P = (H G)_n; with the
argument `mutate` it takes all letters `h_1 = ... = h_{N-1} = 0` (so `det T = 0`) and the assertion
must fail.  The other candidates are
informational.
"""
import random
import sympy as sp
import sympy as sp
import sys
from fractions import Fraction as Fr

import check_first_matrix as cfm
from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 10
MAX_R = int(sys.argv[2]) if len(sys.argv) > 2 else 7
rng = random.Random(17)
RETRIES = 20
MUT = len(sys.argv) > 3 and sys.argv[3] == 'mutate'
ONLYT = len(sys.argv) > 4 and sys.argv[4] == 'tnonzero'


class Mk:
    def __init__(self, r, v, s, t):
        self.period, self.width, self.ph = r, v, (s, t)
        self.lower = True


cfm.betas = lambda J: J
cfm.phases = lambda mk: mk.ph


def dual_flags(X, Y):
    N = X[0]
    Xd = sorted(({k for k in range(1, N) if k not in Y} | {N}), reverse=True)
    Yd = sorted(({k for k in range(1, N) if k not in X} | {0}), reverse=True)
    return Xd, Yd


def transport(X, Y, Xd, Yd, base, r0, s, t, N):
    sg = lambda a: -1 if (a - s) % 2 else 1
    Pfull = {i: base['P', i] for i in range(1, N) if i not in X}
    Pfull[s] = base['R0']
    Pfull[0] = base['G', 0]
    Gfull = {j: base['G', j] for j in Y}
    dual = {}
    for a in range(1, N):
        if a not in Xd:
            dual['P', a] = sg(a) * Gfull.get(a, Fr(0)) / base['R0']
    for a in Yd:
        dual['G', a] = sg(a) * Pfull.get(a, Fr(0)) / base['R0']
    dual['G', s] = Fr(1)
    dual['R0'] = sg(t) * Gfull[t] / base['R0']
    return dual


def transport(X, Y, Xd, Yd, base, r0, s, t, N):
    sg = lambda a: -1 if (a - s) % 2 else 1
    Pfull = {i: base['P', i] for i in range(1, N) if i not in X}
    Pfull[s] = base['R0']
    Pfull[0] = base['G', 0]
    Gfull = {j: base['G', j] for j in Y}
    dual = {}
    for a in range(1, N):
        if a not in Xd:
            dual['P', a] = sg(a) * Gfull.get(a, Fr(0)) / base['R0']
    for a in Yd:
        dual['G', a] = sg(a) * Pfull.get(a, Fr(0)) / base['R0']
    dual['G', s] = Fr(1)
    dual['R0'] = sg(t) * Gfull[t] / base['R0']
    return dual


def cfvec(X, Y, mk, base, count):
    h = cfm._moments((X, Y), mk, base, count)
    M = sp.Matrix(len(X), len(Y), lambda i, j: h[X[i] - Y[j]] if X[i] - Y[j] >= 0 else 0)
    ns = M.T.nullspace()
    if len(ns) != 1 or ns[0][0] == 0:
        return None, h
    v = ns[0] / ns[0][0]
    return {X[i]: v[i] for i in range(len(X))}, h


def corner(X, Y, h):
    if len(X) == 1:
        return Fr(1)
    A = sp.Matrix(len(X) - 1, len(Y) - 1, lambda i, j: h[X[i + 1] - Y[j]] if X[i + 1] - Y[j] >= 0 else 0)
    return A.det()


def letters_first_base(X, Y, t, N):
    """Random letters h_1..h_{N-1}; G from T g = -b; h_N from the row N; P = (H G)_n."""
    h = [Fr(1)] + [Fr(rng.randint(-10**4, 10**4) or 1, rng.randint(1, 10**3)) for _ in range(1, N)]
    if MUT:
        h = [Fr(1)] + [Fr(0)] * (N - 1)
    H = lambda n: h[n] if 0 <= n < N else Fr(0)
    Ycols = [y for y in Y if y != 0]
    rows = [x for x in X if x != N]
    if len(rows) != len(Ycols):
        return None
    if Ycols:
        T = sp.Matrix(len(rows), len(Ycols), lambda i, j: sp.Rational(H(rows[i] - Ycols[j]).numerator, H(rows[i] - Ycols[j]).denominator))
        b = sp.Matrix(len(rows), 1, lambda i, _: sp.Rational(H(rows[i]).numerator, H(rows[i]).denominator))
        if T.det() == 0:
            return None
        g = -(T.inv() * b)
        G = {0: sp.Integer(1)}
        G.update({y: g[j] for j, y in enumerate(Ycols)})
    else:
        G = {0: sp.Integer(1)}
    if G.get(t, 0) == 0:
        return None
    scale = G[t]
    # P_n = sum_y G_y h_{n-y}; scale by 1/G_t
    def toF(q):
        q = sp.Rational(q)
        return Fr(int(q.p), int(q.q))
    base = {}
    for n in range(1, N):
        if n not in X:
            base['P', n] = toF(sum(G[y] * sp.Rational(H(n - y).numerator, H(n - y).denominator) for y in Y) / scale)
    for y in Y:
        base['G', y] = toF(G[y] / scale)
    base['G', t] = Fr(1)
    return base


def candidates():
    yield 'ones', lambda i: Fr(1), lambda j: Fr(1)
    yield 'index', lambda i: Fr(i + 1), lambda j: Fr(j + 1)
    yield 'Gonly_t0', lambda i: Fr(1), lambda j: Fr(0)
    yield 'random', lambda i: Fr(rng.randint(1, 9), rng.randint(1, 5)), lambda j: Fr(rng.randint(1, 9), rng.randint(1, 5))
    yield 'P_on_low', lambda i: Fr(1) if i <= 1 else Fr(0), lambda j: Fr(1)


def main():
    stats = {}
    inst = 0
    for D in diagrams(J_CELLS):
        for cell in D:
            try:
                mk = intersection_mark(D, cell)
            except AssertionError:
                continue
            if mk.case != 'a' or not legal(mk) or mk.width == 0 or mk.period > MAX_R:
                continue
            r, v = mk.period, mk.width
            s, t = phases(mk)
            X, Y = betas(D)
            N = X[0]
            Xd, Yd = dual_flags(X, Y)
            if len(Xd) != len(Yd):
                continue
            inst += 1
            lf = None
            for _try in range(RETRIES):
                lf = letters_first_base(X, Y, t, N)
                if lf is None:
                    continue
                base = dict(lf); base['R0'] = base.get(('P', s), Fr(1))
                try:
                    c1, h = cfvec(X, Y, Mk(r, v, s, t), base, N + 1)
                    dual = transport(X, Y, Xd, Yd, base, base['R0'], s, t, N)
                    c2, hd = cfvec(Xd, Yd, Mk(r, v, t, s), dual, N + 1)
                    good = (c1 is not None and c2 is not None and corner(X, Y, h) != 0
                            and c1.get(r + s, 0) != 0 and c2.get(r + t, 0) != 0)
                except ZeroDivisionError:
                    good = False
                if good:
                    break
                lf = None
            if lf is None:
                print('LF-EVERY-DRAW-FAILED', X, Y, s, t, r, v)
            for name, pf, gf in [('letters-first', None, None)] + list(candidates()):
                if name == 'letters-first':
                    if lf is None:
                        st = stats.setdefault(name, [0, 0])
                        st[1] += 1
                        continue
                    base = dict(lf)
                else:
                    base = {('P', i): pf(i) for i in range(1, N) if i not in X}
                    base.update({('G', j): gf(j) for j in Y})
                    base['G', t] = Fr(1)
                base['R0'] = base.get(('P', s), Fr(1)) if name == 'letters-first' else ((Fr(1) if MUT else Fr(rng.randint(2, 9), rng.randint(1, 5))) if name == 'random' else Fr(1))
                try:
                    c1, h = cfvec(X, Y, Mk(r, v, s, t), base, N + 1)
                    dual = transport(X, Y, Xd, Yd, base, base['R0'], s, t, N)
                    c2, hd = cfvec(Xd, Yd, Mk(r, v, t, s), dual, N + 1)
                    ok = (c1 is not None and c2 is not None and corner(X, Y, h) != 0
                          and c1.get(r + s, 0) != 0 and c2.get(r + t, 0) != 0)
                except ZeroDivisionError:
                    ok = False
                st = stats.setdefault(name, [0, 0])
                st[0] += ok
                st[1] += 1
    print(f'instances {inst}')
    for k, (a, b) in stats.items():
        print(f'  point {k}: all four nonzero in {a} of {b}')
    a, b = stats['letters-first']
    assert inst > 0 and a == b, (a, b)
    print('PASS')


if __name__ == '__main__':
    main()
