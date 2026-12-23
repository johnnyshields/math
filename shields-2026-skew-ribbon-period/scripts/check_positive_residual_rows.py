r"""Paper section `app:aligned` (Aligned reconstruction before minimality).

Row residuals of the positive section (prop:noncell-realization, eq:positive-section): at a legal
ordinary-(a) coincident mark of period q, width w and phase tau (0 < tau < w < q), the vector
G^dagger / S(z^q) solves every row of the row probe Row_j o E except the contact row j q + tau,
where the residual is l_tau Y_j.

For a lower coframe g with constant term one, degree < q, support on the lower list YE of E, and
l = [H_0 g]_{< q}, the asserted facts are:

  (L1) q is not in XE; y in XE, y > q, y mod q != tau  implies  y - q in XE;  q, 0 in YE.
  (L1') XE <= q + w; w is not in YE; r in YE, 0 < r <= w, r != tau implies r < w and r + q in YE.
  (L2) every row x of the probe has x mod q = tau only at x = j q + tau, and otherwise x mod q is
       in XE and below q (so the native rows of E kill the residual), after the reduction of (L1).
       The top row of the probe is j q + w, not the contact row j q + tau.
  (L3) every column y <= x (x a row) at which G^dagger / S(z^q) is not forced to vanish is a
       column of the probe, so the matrix sum over the probe columns is the full coefficient.
  (L4) with exact rational labels H^dagger = L^dagger / G^dagger and arbitrary Y, S, the row sum of
       the probe matrix against the vector G^dagger / S(z^q) equals
           l_{x mod q} [z^{x div q}] S^{-1}            (x not = tau mod q),
           l_tau Y_j                                    (x = j q + tau),
       at every row x, with no constraint on g.

Checked on the 10-cell mark E = {(0,1),(0,2),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1),(4,0)},
w = 3, v = (-2, 2), phases (2, 2), and on a census of legal ordinary-(a) coincident marks,
j = 1..3.
"""
import random
from fractions import Fraction

from check_positive_lists_exact import case_of
from check_row_probe_caps import (legal_marks, probe, is_skew, connected, random_skew, content,
                                  betas)

E10 = frozenset([(0, 1), (0, 2), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (4, 0)])


def series_inv(a, n):
    b = [Fraction(0)] * n
    b[0] = 1 / a[0]
    for k in range(1, n):
        b[k] = -sum(a[i] * b[k - i] for i in range(1, k + 1) if i < len(a)) / a[0]
    return b


def mul(a, b, n):
    out = [Fraction(0)] * n
    for i, x in enumerate(a[:n]):
        if x:
            for k, y in enumerate(b[: n - i]):
                out[i + k] += x * y
    return out


def check_mark(E, w, v, tau, rng, stats):
    XE, YE = (set(s) for s in betas(E))
    q = max(map(content, E)) - min(map(content, E)) + 1 - w
    # (L1)
    assert q not in XE, ('q in XE', sorted(E), v)
    assert q in YE and 0 in YE, ('q or 0 not in YE', sorted(E), v)
    for y in XE:
        assert y <= q + w, ('XE bound', sorted(E), v, y)
        if y > q and y % q != tau:
            assert y - q in XE, ('closure', sorted(E), v, y)
    assert w not in YE, ('w in YE', sorted(E), v)
    for r in YE:
        if 0 < r <= w and r != tau:
            assert r < w and r + q in YE, ('column closure', sorted(E), v, r)
    for j in (1, 2, 3):
        F = probe(E, v, j)
        XF, YF = (set(s) for s in betas(F))
        # (L2)
        for x in XF:
            if x % q == tau:
                assert x == j * q + tau, ('contact', sorted(E), v, j, x)
            else:
                assert 0 < x % q < q and x % q in XE, ('native row', sorted(E), v, j, x)
        # (L3), g supported on YE below q
        low = {r for r in YE if 0 <= r < q}
        for x in XF:
            for y in range(0, x + 1):
                r = y % q
                if y == tau or (r != tau and r in low):
                    assert y in YF, ('column not in probe', sorted(E), v, j, x, y)
        # (L4), exact
        n = (j + 3) * q + 3
        g = [Fraction(0)] * n
        g[0] = Fraction(1)
        for r in low:
            if r:
                g[r] = Fraction(rng.randint(1, 9), rng.randint(1, 9))
        g[tau] = g[tau] or Fraction(1)
        H0 = [Fraction(1)] + [Fraction(rng.randint(-5, 5), rng.randint(1, 5)) for _ in range(n - 1)]
        l = mul(H0, g, q) + [Fraction(0)] * (n - q)
        l[0] = Fraction(1)
        lt = l[tau]
        Y = [Fraction(1)] + [Fraction(rng.randint(-5, 5), rng.randint(1, 5)) for _ in range(n)]
        S = [Fraction(1)] + [Fraction(rng.randint(-5, 5), rng.randint(1, 5)) for _ in range(n)]
        Sq = [Fraction(0)] * n
        Yq = [Fraction(0)] * n
        YSq = [Fraction(0)] * n
        YS = mul(Y, S, n)
        for m in range(0, n // q + 1):
            if m * q < n:
                Sq[m * q] = S[m]
                Yq[m * q] = Y[m]
                YSq[m * q] = YS[m]
        ztau_l = lambda arr: [Fraction(0)] * tau + [a * lt for a in arr[: n - tau]]
        Gd = [g[k] + (g[tau] * (Sq[k - tau] - (1 if k == tau else 0)) if k >= tau else 0) for k in range(n)]
        Ld = [l[k] + (lt * (YSq[k - tau] - (1 if k == tau else 0)) if k >= tau else 0) for k in range(n)]
        Hd = mul(Ld, series_inv(Gd, n), n)
        C = mul(Gd, series_inv(Sq, n), n)
        Sinv = series_inv(S, n)
        for x in XF:
            row = sum(C[y] * (Hd[x - y] if x - y >= 0 else 0) for y in YF if y <= x)
            if x == j * q + tau:
                want = lt * Y[j]
            else:
                want = l[x % q] * Sinv[x // q]
            assert row == want, ('row residual', sorted(E), v, j, x, row, want)
        stats['rows'] += len(XF)
    stats['marks'] += 1


def main(census=40):
    rng = random.Random(5)
    stats = {'marks': 0, 'rows': 0}
    marks = [m for m in legal_marks(E10) if m[0] == 3 and tuple(m[1]) == (-2, 2)]
    assert marks and marks[0][2] == (2, 2), marks
    w, v, ph = marks[0]
    check_mark(E10, w, v, ph[0], rng, stats)
    seen = set()
    tries = 0
    while stats['marks'] < census and tries < 400000:
        tries += 1
        E = random_skew(rng, rng.randint(2, 4))
        if E in seen or not is_skew(E) or not connected(E) or not 2 <= len(E) <= 10:
            continue
        seen.add(E)
        for w, v, ph in legal_marks(E):
            if ph is None or ph[0] != ph[1] or not 0 < ph[0] < w:
                continue
            q = max(map(content, E)) - min(map(content, E)) + 1 - w
            if q <= w:
                continue
            if not all(is_skew(probe(E, v, j)) and connected(probe(E, v, j)) for j in (1, 2, 3)):
                continue
            lo = min(map(content, E))
            sw = min(x for x in E if content(x) == lo)
            band = sorted(x for x in E if content(x) <= lo + w - 1)
            cs = set()
            for mask in range(1, 1 << len(band)):
                Wc = {band[k] for k in range(len(band)) if mask >> k & 1}
                if sw not in Wc or len({content(x) for x in Wc}) != w:
                    continue
                if {(x[0] + v[0], x[1] + v[1]) for x in Wc} <= set(E) and connected(Wc):
                    cs.add(case_of(E, Wc, v))
            cs.discard(None)
            if cs != {'a'}:
                continue
            check_mark(E, w, v, ph[0], rng, stats)
    print('marks', stats['marks'], 'rows checked', stats['rows'])
    assert stats['marks'] >= 10
    print('PASS: residuals of G^dagger/S(z^q) vanish except at the contact row, where they are l_tau Y_j')


if __name__ == '__main__':
    main()
