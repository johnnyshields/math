"""For coequal pairs (same function, same span) of small connected profiles that are neither
translates nor half-turns of one another, compute the first grade mu of the adjugate difference
and test that the degree mu+1 component (in the positive letters h_1, h_2, ...) of the pair
cell-splice difference J_2 = PSD(P) - PSD(P') is nonzero.  Exact sympy arithmetic.
"""
import itertools
import sys

import sympy as sp

from check_pair_splice_nonzero import profiles, rotate, schur_val, NPTS  # noqa: F401  (random-point hash)

hs = sp.symbols("h0:20")
EPS_ONE = {hs[0]: 1}


def hh(l):
    if l < 0:
        return sp.Integer(0)
    if l == 0:
        return sp.Integer(1)
    return hs[l]


def jt(xi, ze):
    n = len(xi)
    return sp.Matrix(n, n, lambda i, j: hh(xi[i] - ze[j]))


def low_degree(poly):
    p = sp.Poly(sp.expand(poly), *hs[1:])
    if p.is_zero:
        return None
    return min(sum(m) for m in p.monoms())


def component(poly, d):
    p = sp.Poly(sp.expand(poly), *hs[1:])
    return sum((c * sp.prod([v ** e for v, e in zip(hs[1:], m)])
                for m, c in p.terms() if sum(m) == d), sp.Integer(0))


def adj_entries(xi, ze):
    A = jt(xi, ze).adjugate()
    out = {}
    n = len(xi)
    for i in range(n):
        for l in range(n):
            out[(xi[i], ze[l])] = sp.expand(A[l, i])
    return out


def psd(xi, ze, M):
    n = len(xi)
    base = jt(xi, ze)
    a = base.copy()
    for i in range(n):
        a[i, n - 1] = hh(xi[i] + 1)
    b = base.copy()
    for j in range(n):
        b[0, j] = hh(M + 1 - ze[j])
    return sp.expand(a.det() - b.det())


def main():
    maxM = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    total = bad = 0
    for n in (3, 4):
        for M in range(3, maxM + 1):
            groups = {}
            for xi, ze in profiles(n, M):
                key = tuple(schur_val(p, xi, ze) for p in range(NPTS))
                groups.setdefault(key, []).append((xi, ze))
            for lst in groups.values():
                for a, b in itertools.combinations(lst, 2):
                    if b == rotate(*a):
                        continue
                    total += 1
                    Aa, Ab = adj_entries(*a), adj_entries(*b)
                    mus = []
                    for key in set(Aa) | set(Ab):
                        d = sp.expand(Aa.get(key, 0) - Ab.get(key, 0))
                        ld = low_degree(d)
                        if ld is not None:
                            mus.append(ld)
                    j2 = psd(*a, M) - psd(*b, M)
                    if not mus:
                        print("arrays equal:", a, b)
                        bad += 1
                        continue
                    mu = min(mus)
                    comp = component(j2, mu + 1)
                    status = "ok" if comp != 0 else "ZERO"
                    if comp == 0:
                        bad += 1
                    print(n, M, a, b, "mu =", mu, "J2 component", status)
    print("pairs:", total, "failures:", bad)
    assert bad == 0


main()
