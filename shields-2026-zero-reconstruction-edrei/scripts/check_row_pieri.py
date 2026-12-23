#!/usr/bin/env python3
"""Pieri at a single row: the geometric deformation and its two readings.

Checks the identities behind `EdreiRecon.RowPieri`, all exactly, over a generic
coefficient sequence with a symbolic deformation parameter.

Sections
  (i)   the deformed sequence is the coefficient sequence of f(t)/(1-wt), and
        satisfies D_n = d_n + w*D_{n-1} at every integer index
  (ii)  the column reading: det[D_{lam_i-i+j}] = sum_c w^c * S_{lam/(c)}(d)
  (iii) the row reading: det[D_{lam_i-i+j}] = sum_mu w^{|lam|-|mu|} * S_mu(d),
        the sum over horizontal strips mu contained in lam
  (iv)  the staircase minor of the geometric symbol: a single power of w exactly
        when the two index families interlace, zero otherwise, and interlacing is
        the horizontal-strip condition
  (v)   the consequence: a single-row skew test is a 0/1 combination of straight
        tests, so straight nonnegativity carries it -- and the boundary is real,
        a two-row inner shape carrying a coefficient 2
  (vi)  the hypothesis is load-bearing: dropping straight nonnegativity gives a
        negative single-row skew test
  (vii) the boundary is exactly the two Pieri shapes: a direct Littlewood--Richardson
        count agrees with the determinant expansion, is 0/1 at a single row and at a
        single column, and exceeds 1 at every other inner shape tested

Every assertion is exact (sympy Rational / free symbols).  No floating point.
"""

import itertools
import sys

import sympy as sp

NMAX = 16
w = sp.Symbol("w")
dsym = sp.symbols(f"d0:{NMAX + 1}")


def dhat(m, d=dsym):
    """The sequence extended by zero to the negative integers."""
    if m < 0:
        return sp.Integer(0)
    if m > NMAX:
        raise IndexError(f"index {m} beyond the tabulated range")
    return d[m]


def geom_conv(n, d=dsym):
    """The n-th coefficient of f(t)/(1-wt)."""
    return sp.expand(sum(w ** (n - m) * dhat(m, d) for m in range(n + 1)))


def dhat_def(m, d=dsym):
    return sp.Integer(0) if m < 0 else geom_conv(m, d)


def det_jt(shape, coeff):
    """det[coeff(shape_i - i + j)], rows and columns indexed from 0."""
    p = len(shape)
    M = sp.Matrix(p, p, lambda i, j: coeff(shape[i] - i + j))
    return sp.expand(M.det())


def det_skew(shape, inner, coeff):
    """det[coeff(shape_i - inner_j - i + j)]."""
    p = len(shape)
    M = sp.Matrix(p, p, lambda i, j: coeff(shape[i] - inner[j] - i + j))
    return sp.expand(M.det())


def partitions_le(p, top):
    """Weakly decreasing p-tuples of nonnegative integers bounded by top."""
    out = []
    for t in itertools.product(range(top + 1), repeat=p):
        if all(t[i] >= t[i + 1] for i in range(p - 1)):
            out.append(t)
    return out


def horiz_strips(lam):
    """mu with lam/mu a horizontal strip: lam_0 >= mu_0 >= lam_1 >= mu_1 >= ..."""
    p = len(lam)
    out = []
    for mu in partitions_le(p, lam[0] if p else 0):
        ok = all(lam[i] >= mu[i] for i in range(p))
        ok = ok and all(mu[i] >= lam[i + 1] for i in range(p - 1))
        if ok:
            out.append(mu)
    return out


# ---------------------------------------------------------------- (i)
def section_i():
    print("(i) the deformed sequence")
    t = sp.Symbol("t")
    N = 8
    lhs = sum(geom_conv(n) * t ** n for n in range(N + 1))
    prod = sp.expand((1 - w * t) * lhs)
    for n in range(N + 1):
        assert sp.simplify(prod.coeff(t, n) - dsym[n]) == 0, n
    print(f"    (1-wt)*sum_n D_n t^n == sum_n d_n t^n through degree {N}")

    for m in range(-3, N + 1):
        lhs = dhat_def(m)
        rhs = dhat(m) if m >= 0 else sp.Integer(0)
        rhs = sp.expand(rhs + w * dhat_def(m - 1))
        assert sp.simplify(lhs - rhs) == 0, m
    print(f"    D_m = d_m + w*D_(m-1) at every m in [-3, {N}], negatives included")


# ---------------------------------------------------------------- (ii)
def section_ii():
    print("(ii) the column reading")
    tested = 0
    for p in (1, 2, 3):
        for lam in partitions_le(p, 3):
            lhs = det_jt(lam, dhat_def)
            C = lam[0]
            rhs = sp.Integer(0)
            for c in range(C + 1):
                inner = tuple([c] + [0] * (p - 1))
                rhs += w ** c * det_skew(lam, inner, dhat)
            assert sp.simplify(sp.expand(lhs - rhs)) == 0, (p, lam)
            tested += 1
    print(f"    det[D] == sum_c w^c * S_(lam/(c)) on {tested} shapes, exactly")

    # the range c <= lam_0 is enough: past it the skew test vanishes outright
    vanished = 0
    for p in (1, 2, 3):
        for lam in partitions_le(p, 3):
            for c in range(lam[0] + 1, lam[0] + 4):
                inner = tuple([c] + [0] * (p - 1))
                assert det_skew(lam, inner, dhat) == 0, (lam, c)
                vanished += 1
    print(f"    and S_(lam/(c)) == 0 for every c > lam_0 ({vanished} cases)")


# ---------------------------------------------------------------- (iii)
def section_iii():
    print("(iii) the row reading")
    tested = 0
    for p in (1, 2, 3):
        for lam in partitions_le(p, 3):
            lhs = det_jt(lam, dhat_def)
            rhs = sp.Integer(0)
            for mu in horiz_strips(lam):
                rhs += w ** (sum(lam) - sum(mu)) * det_jt(mu, dhat)
            assert sp.simplify(sp.expand(lhs - rhs)) == 0, (p, lam)
            tested += 1
    print(f"    det[D] == sum over horizontal strips of w^|lam/mu| * S_mu"
          f" on {tested} shapes, exactly")


# ---------------------------------------------------------------- (iv)
def geom_minor(r, sig):
    q = len(r)
    return sp.Matrix(q, q, lambda i, k:
                     w ** (r[i] - sig[k]) if sig[k] <= r[i] else sp.Integer(0))


def interlaces(r, sig):
    q = len(r)
    if any(sig[i] > r[i] for i in range(q)):
        return False
    return all(r[i] < sig[i - 1] for i in range(1, q))


def section_iv():
    print("(iv) the staircase minor")
    strict = 0
    powers = 0
    zeros = 0
    for q in (1, 2, 3):
        rng = range(-2, 5)
        for r in itertools.combinations(sorted(rng, reverse=True), q):
            for sig in itertools.combinations(sorted(rng, reverse=True), q):
                det = sp.expand(geom_minor(list(r), list(sig)).det())
                if interlaces(r, sig):
                    want = w ** sum(r[i] - sig[i] for i in range(q))
                    assert sp.simplify(det - want) == 0, (r, sig, det)
                    powers += 1
                else:
                    assert det == 0, (r, sig, det)
                    zeros += 1
                strict += 1
    print(f"    {powers} interlacing families give a single power of w,"
          f" {zeros} others vanish ({strict} tested)")

    # interlacing of (lam_i - i) against (mu_i - i) IS the horizontal-strip condition
    pairs = 0
    for p in (1, 2, 3):
        for lam in partitions_le(p, 4):
            strips = set(horiz_strips(lam))
            for mu in partitions_le(p, 6):
                r = [lam[i] - i for i in range(p)]
                sig = [mu[i] - i for i in range(p)]
                assert interlaces(r, sig) == (mu in strips), (lam, mu)
                pairs += 1
    print(f"    interlacing == horizontal strip on {pairs} shape pairs")


# ---------------------------------------------------------------- (v)
def straight_basis(p, top):
    return partitions_le(p, top)


def expand_in_straight(expr, p, top):
    """Write expr as a combination of the straight tests S_kappa, p rows."""
    basis = straight_basis(p, top)
    vals = {kappa: det_jt(kappa, dhat) for kappa in basis}
    coeffs = sp.symbols(f"a0:{len(basis)}")
    target = sp.expand(expr - sum(c * vals[k] for c, k in zip(coeffs, basis)))
    monoms = sp.Poly(target, *dsym[: top + p + 2]).monoms()
    eqs = [sp.Poly(target, *dsym[: top + p + 2]).coeff_monomial(m) for m in monoms]
    sol = sp.solve(eqs, coeffs, dict=True)
    assert sol, "no expansion in the straight-test basis"
    sol = sol[0]
    return {k: sp.simplify(sol.get(c, c)) for c, k in zip(coeffs, basis)}


def section_v():
    print("(v) the consequence, and the boundary")
    checked = 0
    for p in (2, 3):
        for lam in partitions_le(p, 3):
            for c in range(0, lam[0] + 1):
                inner = tuple([c] + [0] * (p - 1))
                expr = det_skew(lam, inner, dhat)
                exp = expand_in_straight(expr, p, lam[0])
                strips = {mu for mu in horiz_strips(lam) if sum(lam) - sum(mu) == c}
                for kappa, coef in exp.items():
                    want = 1 if kappa in strips else 0
                    assert coef == want, (lam, c, kappa, coef, want)
                checked += 1
    print(f"    every single-row skew test expands with 0/1 coefficients"
          f" ({checked} tests), so straight nonnegativity carries it")

    # the boundary: a two-row inner shape carries a coefficient 2
    lam = (3, 2, 1)
    inner = (2, 1, 0)
    exp = expand_in_straight(det_skew(lam, inner, dhat), 3, 3)
    assert exp[(2, 1, 0)] == 2, exp[(2, 1, 0)]
    print(f"    but S_((3,2,1)/(2,1)) carries coefficient 2 at kappa = (2,1),"
          f" so no Pieri rule reaches it")


# ---------------------------------------------------------------- (vi)
def section_vi():
    print("(vi) the hypothesis is load-bearing")
    dnum = [sp.Integer(1), sp.Integer(0), sp.Integer(0), sp.Integer(1)]
    dnum += [sp.Integer(0)] * (NMAX + 1 - len(dnum))

    def num(m):
        return sp.Integer(0) if m < 0 or m > NMAX else dnum[m]

    lam, c = (2, 2), 1
    inner = (c, 0)
    skew = det_skew(lam, inner, num)
    assert skew == -1, skew
    strips = {mu for mu in horiz_strips(lam) if sum(lam) - sum(mu) == c}
    assert strips == {(2, 1)}, strips
    assert det_jt((2, 1), num) == -1
    print(f"    at d = (1,0,0,1,0,...) the single-row skew test S_((2,2)/(1))"
          f" is {skew} < 0")
    print(f"    its one horizontal strip is mu = (2,1), whose straight test is"
          f" {det_jt((2, 1), num)}, so the hypothesis fails on both sides at once")

    # and the deformed sequence inherits the failure at every positive w
    for wv in (sp.Rational(1, 3), sp.Integer(1), sp.Integer(5)):
        dd = [geom_conv(n, dnum).subs(w, wv) for n in range(NMAX + 1)]

        def defn(m, dd=dd):
            return sp.Integer(0) if m < 0 or m > NMAX else dd[m]

        val = det_jt(lam, defn)
        assert val == wv * skew, (wv, val)
    print("    and det[D] at lam = (2,2) equals w * (-1) at w = 1/3, 1, 5,"
          " exactly as the column reading predicts")


# ---------------------------------------------------------------- (vii)
def lr_cells(lam, nu):
    """Cells of lam/nu in reverse reading order: rows top to bottom, right to left."""
    out = []
    for i in range(len(lam)):
        lo = nu[i] if i < len(nu) else 0
        for j in range(lam[i] - 1, lo - 1, -1):
            out.append((i, j))
    return out


def lr_count(lam, nu, mu):
    """The Littlewood--Richardson coefficient, counted directly from the rule.

    An independent route to the numbers section (v) reads off a determinant, so the two
    implementations check each other.
    """
    lam = list(lam)
    nu = list(nu) + [0] * (len(lam) - len(nu))
    mu = list(mu)
    n = len(mu)
    cs = lr_cells(lam, nu)
    if sum(lam) - sum(nu) != sum(mu):
        return 0
    val = {}
    cnt = [0] * (n + 2)

    def rec(k):
        if k == len(cs):
            return 1 if all(cnt[v + 1] == mu[v] for v in range(n)) else 0
        i, j = cs[k]
        acc = 0
        for v in range(1, n + 1):
            if cnt[v] >= mu[v - 1]:
                continue
            if v >= 2 and cnt[v] + 1 > cnt[v - 1]:
                continue
            if j + 1 < lam[i] and (i, j + 1) in val and val[(i, j + 1)] < v:
                continue
            if i > 0 and (i - 1, j) in val and val[(i - 1, j)] >= v:
                continue
            val[(i, j)] = v
            cnt[v] += 1
            acc += rec(k + 1)
            del val[(i, j)]
            cnt[v] -= 1
        return acc

    return rec(0)


def partitions_of(n, maxrows):
    def go(n, mx, rows):
        if n == 0:
            yield ()
        if rows == 0:
            return
        for a in range(min(n, mx), 0, -1):
            for rest in go(n - a, a, rows - 1):
                yield (a,) + rest

    return list(go(n, n, maxrows))


def section_vii():
    print("(vii) the two Pieri shapes are the only multiplicity-free inner shapes")
    # the direct count agrees with the determinant expansion of section (v)
    agreed = 0
    for p in (2, 3):
        for lam in partitions_le(p, 3):
            for c in range(0, lam[0] + 1):
                inner = tuple([c] + [0] * (p - 1))
                exp = expand_in_straight(det_skew(lam, inner, dhat), p, lam[0])
                for kappa, coef in exp.items():
                    mu = tuple(x for x in kappa if x > 0)
                    assert coef == lr_count(lam, (c,), mu), (lam, c, kappa, coef)
                    agreed += 1
    assert lr_count((3, 2, 1), (2, 1), (2, 1)) == 2
    print(f"    the direct Littlewood--Richardson count matches the determinant expansion"
          f" on {agreed} coefficients")

    # the Pieri shapes are multiplicity free
    mx = 0
    for size in range(1, 6):
        for nu in [(size,), tuple([1] * size)]:
            for lsize in range(size, size + 6):
                for lam in partitions_of(lsize, 5):
                    nup = list(nu) + [0] * max(0, len(lam) - len(nu))
                    if len(lam) < len(nu):
                        continue
                    if any(lam[i] < nup[i] for i in range(len(lam))):
                        continue
                    for mu in partitions_of(lsize - size, len(lam)):
                        mx = max(mx, lr_count(lam, nu, mu))
    assert mx == 1, mx
    print(f"    every coefficient at a single-row or single-column inner shape is 0 or 1"
          f" (max {mx}, inner shapes to size 5, outer to size 10)")

    # and no other inner shape is
    without = []
    for size in range(2, 7):
        for nu in partitions_of(size, 5):
            if len(nu) < 2 or nu[0] < 2:
                continue
            best = 0
            for extra in range(0, 7):
                for lam in partitions_of(size + extra, len(nu) + 3):
                    nup = list(nu) + [0] * max(0, len(lam) - len(nu))
                    if len(lam) < len(nu):
                        continue
                    if any(lam[i] < nup[i] for i in range(len(lam))):
                        continue
                    for mu in partitions_of(extra, len(lam)):
                        best = max(best, lr_count(lam, nu, mu))
                if best >= 2:
                    break
            if best < 2:
                without.append(nu)
    assert without == [], without
    print(f"    and every inner shape to size 6 with at least two rows and at least two"
          f" columns carries some coefficient >= 2, so the boundary is exactly the two"
          f" Pieri shapes")


def main():
    section_i()
    section_ii()
    section_iii()
    section_iv()
    section_v()
    section_vi()
    section_vii()
    print()
    print("All assertions passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
