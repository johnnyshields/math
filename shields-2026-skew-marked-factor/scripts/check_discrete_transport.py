r"""Section `sec:discrete` (Discrete outers at a common period).

Checks, by exact multivariate polynomials (python-flint), on a stated box:
  lem:discrete-profile   literal interior discreteness == the profile criterion; Hessenberg JT;
                         the interval expansion eq:interval-expansion; |G| = N_G + |G^-|
  lem:hall-activity      delta_2 s_D != 0 or delta_3 s_D != 0
  lem:negative-specialization, prop:weighted-activity
                         (-1)^{n+t} s_D(1^{-x}) > 0, (-1)^{n+t} (E s_D)(1^{-x}) > 0, B_1^a s_D != 0,
                         alpha_D != 0, by direct operator application at several (p, rho)
  lem:area-law           eq:area-law on every chart of the box
  prop:ordinary-probe    the decoder from (P, p) alone returns J = A s_{Row2 o E} (case a),
                         B s_{Col2 o E} (case b), or AB s_{K o E} (mode two inactive)
  prop:mixed-discrete    Y = A s_{Row2 o E} from (P, p) with the recovered tau, alpha, beta
  thm:discrete-transport probes connected skew, proper, of area <= |F| - p
Firing controls: the decoder at p + 1 fails; the row probe does not divide J in case (b) when
s_{Row2 o E} != s_{Col2 o E}; dropping the beta term breaks the mixed identity.
"""
import itertools
import sys
from math import gcd
from fractions import Fraction

import flint

from schur_tools import (compose, connected, dimensions, from_profile, hats, is_skew,
                         lambda_mu, legal_marks, normalize, partitions, shapes)

NV = 80
CTX = flint.fmpq_mpoly_ctx.get(('h', NV), 'deglex')
GEN = CTX.gens()
ONE = CTX.from_dict({(0,) * NV: 1})
ZERO = CTX.from_dict({})


def H(k):
    if k == 0:
        return ONE
    if k < 0:
        return ZERO
    return GEN[k - 1]


def jt(cells):
    lam, mu = lambda_mu(cells)
    n = len(lam)
    return [[lam[i] - mu[j] - i + j for j in range(n)] for i in range(n)]


def det(M):
    n = len(M)
    memo = {}

    def rec(i, cols):
        if i == n:
            return ONE
        key = (i, cols)
        if key not in memo:
            acc = ZERO
            for pos, j in enumerate(cols):
                if M[i][j] < 0:
                    continue
                term = H(M[i][j]) * rec(i + 1, cols[:pos] + cols[pos + 1:])
                acc = acc - term if pos & 1 else acc + term
            memo[key] = acc
        return memo[key]

    return rec(0, tuple(range(n)))


def components(S):
    S = set(S)
    out = []
    while S:
        st = [S.pop()]
        comp = set(st)
        while st:
            i, j = st.pop()
            for nb in ((i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1)):
                if nb in S:
                    S.discard(nb)
                    comp.add(nb)
                    st.append(nb)
        out.append(frozenset(comp))
    return out


def schur(cells):
    f = ONE
    for c in components(cells):
        f = f * det(jt(normalize(c)))
    return f


def max_index(f):
    best = 0
    for m in f.monoms():
        for t, e in enumerate(m):
            if e:
                best = max(best, t + 1)
    return best


def delta(f, k):
    acc = ZERO
    for j in range(k, max_index(f) + 1):
        d = f.derivative(j - 1)
        if not d.is_zero():
            acc = acc + H(j - k) * d
    return acc


def weighted(f, k):
    acc = ZERO
    for j in range(k + 1, max_index(f) + 1):
        d = f.derivative(j - 1)
        if not d.is_zero():
            acc = acc + (j - k) * H(j - k) * d
    return acc


def interior(D):
    return frozenset(x for x in D if (x[0] + 1, x[1] + 1) in D)


def discrete(S):
    return all((i + 1, j) not in S and (i, j + 1) not in S for i, j in S)


def profile(D):
    rows = sorted({i for i, j in D})
    iv = [(min(j for a, j in D if a == i), max(j for a, j in D if a == i)) for i in rows]
    r = [b - a + 1 for a, b in iv]
    g = [iv[k + 1][1] - iv[k][0] for k in range(len(iv) - 1)]
    return r, g


def quotient_scalar(f, g):
    q = f / g  # exact division or DomainError
    assert q.is_constant()
    return q


def primitive_sign(f):
    """Scale to integer coefficients with positive coefficient on the row-length monomial."""
    terms = list(zip(f.monoms(), f.coeffs()))
    best = min(terms, key=lambda t: sum(e * (k + 1) ** 2 for k, e in enumerate(t[0])))
    return f / best[1]


def specialize(f, y):
    vals = [Fraction(1)]
    for j in range(1, NV + 1):
        vals.append(vals[-1] * (y + j - 1) / j)
    tot = Fraction(0)
    for m, c in zip(f.monoms(), f.coeffs()):
        t = Fraction(int(c.p), int(c.q))
        for k, e in enumerate(m):
            if e:
                t *= vals[k + 1] ** int(e)
        tot += t
    return tot


def euler2(f):
    acc = ZERO
    for j in range(2, max_index(f) + 1):
        d = f.derivative(j - 1)
        if not d.is_zero():
            acc = acc + j * (j - 1) * H(j) * d
    return acc


def discrete_profiles(area):
    for D in shapes(area):
        I = interior(D)
        if I and discrete(I):
            yield D


def check_outers(amax):
    count = 0
    for area in range(2, amax + 1):
        for D in shapes(area):
            r, g = profile(D)
            I = interior(D)
            assert len(D) == dimensions(D)[2] + len(I)
            crit = all(x <= 1 for x in g) and all(
                r[k + 1] >= 3 for k in range(len(g) - 1) if g[k] == g[k + 1] == 1)
            assert crit == discrete(I), D
            if not (I and discrete(I)):
                continue
            count += 1
            M = jt(D)
            n = len(M)
            assert all(M[i][j] < 0 for i in range(n) for j in range(n) if i >= j + 2)
            s = det(M)
            expansion = ZERO
            for S in itertools.product((0, 1), repeat=n - 1):
                term = ONE
                start = 0
                for k in range(n):
                    if k == n - 1 or not S[k]:
                        block = range(start, k + 1)
                        idx = sum(r[i] for i in block) - sum(g[i] for i in range(start, k))
                        assert idx >= 1
                        term = term * H(idx)
                        start = k + 1
                for k in range(n - 1):
                    if S[k]:
                        term = term * H(g[k])
                expansion = expansion + (-1) ** sum(S) * term
            assert expansion == s
            assert not (delta(s, 2).is_zero() and delta(s, 3).is_zero()), D
            t = len(I)
            sign = (-1) ** (n + t)
            for x in (Fraction(1, 3), Fraction(1, 2), Fraction(5, 7)):
                assert sign * specialize(s, -x) > 0
                assert sign * specialize(euler2(s), -x) > 0
            if area <= 8:
                for p, rho in ((2, 1), (5, 2), (7, 6)):
                    f = s
                    for _ in range(area - 2):
                        f = p * weighted(f, 1) + rho * delta(f, 1)
                    key = (0, 1) + (0,) * (NV - 2)
                    alpha = f.coeffs()[f.monoms().index(key)] if key in f.monoms() else 0
                    assert alpha != 0
                    for _ in range(2):
                        f = p * weighted(f, 1) + rho * delta(f, 1)
                    assert f.is_constant() and not f.is_zero()
    print(f'PASS: discrete outers of area 2..{amax}: {count} with nonempty discrete interior')
    return count


def ordinary_decoder(P, p):
    tail = [P]
    while True:
        nxt = delta(tail[-1], p)
        if nxt.is_zero():
            break
        tail.append(nxt)
    a = len(tail) - 1
    if a < 2:
        raise ValueError('no proper ordinary chart')
    T, U = tail[-1], tail[-2]
    g = U.gcd(T)
    e = primitive_sign(U / g)
    xi = T * e / U

    def dword(nu):
        f = P
        for k in nu:
            f = delta(f, p * k)
        return f

    q = {}
    for nu in partitions(a):
        q[tuple(sorted(nu, reverse=True))] = quotient_scalar(dword(nu), T)

    def qq(lam, extra):
        return q[tuple(sorted(lam + extra, reverse=True))]

    for lam in partitions(a - 2):
        lam = tuple(lam)
        c2 = qq(lam, (2,))
        if not c2.is_zero():
            Z2 = (xi ** 2 * dword(lam) / T - qq(lam, (1, 1)) * e ** 2 / 2) * 2 / c2
            return 2, (e ** 2 + Z2) / 2, e, a
    for lam in partitions(a - 3):
        lam = tuple(lam)
        c3 = qq(lam, (3,))
        if not c3.is_zero():
            Z3 = (xi ** 3 * dword(lam) / T - qq(lam, (1, 1, 1)) * e ** 3 / 6) * 3 / c3
            return 3, (e ** 3 - Z3) / 3, e, a
    raise AssertionError('no active mode two or three')


ROW2 = frozenset({(0, 0), (0, 1)})
COL2 = frozenset({(0, 0), (1, 0)})
HOOK = frozenset({(0, 0), (0, 1), (1, 0)})


def main(emax, dmax, maxrows):
    check_outers(10)
    outers = [D for a in range(4, dmax + 1) for D in discrete_profiles(a)]
    stats = dict(ordinary=0, mixed=0, mode3=0, ctrl_p1=0, ctrl_rowb=0, ctrl_beta=0, skipped=0)
    for a in range(2, emax + 1):
        for E in shapes(a):
            for W, v, case in legal_marks(E):
                p = v[1] - v[0]
                O, What, Ohat = hats(E, W, v)
                A, B = schur(W) if W else ONE, schur(What) if What else ONE
                for D in outers:
                    F = compose(D, E, W, v, case)
                    if len({i for i, j in F}) > maxrows:
                        stats['skipped'] += 1
                        continue
                    r, c, N = dimensions(D)
                    assert len(F) == p * len(D) + len(W) * r + len(What) * c + len(Ohat) * N
                    assert len(E) == p + len(W) + len(What) + len(Ohat)
                    P = schur(F)
                    probes = {X: compose(X, E, W, v, case) for X in (ROW2, COL2, HOOK)}
                    for X, Y in probes.items():
                        assert connected(Y) and is_skew(Y)
                        assert len(Y) <= len(F) - p
                    if case in ('a', 'b'):
                        mode, J, e, aa = ordinary_decoder(P, p)
                        assert aa == len(D) and e == schur(E)
                        if mode == 2:
                            target = A * schur(probes[ROW2]) if case == 'a' else B * schur(probes[COL2])
                            if case == 'b' and schur(probes[ROW2]) != schur(probes[COL2]):
                                try:
                                    J / schur(probes[ROW2])
                                except Exception:
                                    stats['ctrl_rowb'] += 1
                        else:
                            stats['mode3'] += 1
                            target = A * B * schur(probes[HOOK])
                        assert J == target, (sorted(E), case, sorted(D))
                        stats['ordinary'] += 1
                        try:
                            wrong = ordinary_decoder(P, p + 1)[1]
                        except Exception:
                            stats['ctrl_p1'] += 1
                        else:
                            if wrong != J:
                                stats['ctrl_p1'] += 1
                    else:
                        tail = [P]
                        while not tail[-1].is_zero():
                            tail.append(weighted(tail[-1], p))
                        aa = len(tail) - 2
                        assert aa == len(D)
                        T = tail[aa]
                        assert delta(P, p).is_zero()
                        e = schur(E)
                        Vpe = weighted(e, p)
                        cont = 0
                        for co in Vpe.coeffs():
                            cont = gcd(cont, int(co.p))
                        rho = cont
                        assert 0 < rho < p
                        chi = Vpe / rho
                        sD = schur(D)
                        f = sD
                        for _ in range(aa - 2):
                            f = p * weighted(f, 1) + rho * delta(f, 1)
                        h2key = (0, 1) + (0,) * (NV - 2)
                        h11key = (2,) + (0,) * (NV - 1)
                        mons = f.monoms()
                        alpha = f.coeffs()[mons.index(h2key)] if h2key in mons else 0
                        beta = f.coeffs()[mons.index(h11key)] if h11key in mons else 0
                        assert alpha != 0
                        tau = f
                        for _ in range(2):
                            tau = p * weighted(tau, 1) + rho * delta(tau, 1)
                        assert tau.is_constant() and not tau.is_zero()
                        Y = (chi ** 2 * tau * tail[aa - 2] / T - beta * e ** 2) / alpha
                        assert Y == A * schur(probes[ROW2]), (sorted(E), case, sorted(D))
                        Ybad = chi ** 2 * tau * tail[aa - 2] / T / alpha
                        if Ybad != A * schur(probes[ROW2]):
                            stats['ctrl_beta'] += 1
                        stats['mixed'] += 1
    print('PASS: ordinary probe decoder, mixed probe identity, area law, probe properness:', stats)
    assert stats['ordinary'] > 0 and stats['mixed'] > 0 and stats['mode3'] > 0
    assert stats['ctrl_p1'] == stats['ordinary'] and stats['ctrl_beta'] == stats['mixed']
    assert stats['ctrl_rowb'] > 0
    print('ALL PASS')


if __name__ == '__main__':
    args = [int(x) for x in sys.argv[1:]] or [4, 6, 14]
    main(*args)
