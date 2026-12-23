r"""Paper section `app:aligned` (Aligned reconstruction before minimality).

Positive coincident section of prop:noncell-realization (eq:positive-section, eq:phi,
eq:exact-corner-transport), ordinary case (a) with equal phases tau = s = t.

For a legal nonempty case-(a) mark with phases (tau, tau) and a specialization of the low labels,
build the section H = L/G of eq:positive-section for free series Y, S and, for the row probe
P_j = Row_j o E, j = 1, 2, 3, with beta lists xi (rows) and zeta (columns, zeta_last = 0), assert:

  (S1) the native vector c = coefficients of G/S(z^q) on the columns of P_j solves every row of
       the jt-matrix except the row x = jq + tau, whose residual is l_tau Y_j;
  (S2) hence det M_j = (-1)^(i0 + n) l_tau Y_j cof_j, with cof_j the minor deleting that row and
       the last column, and cof_j does not depend on (Y, S);
  (S3) Phi(h_j) = A^(j-1) det M_j equals xi^j Y_j with xi = (-1)^(r_2 - r_1) A B C
       (check_positive_mu.xi_formula) exactly when the mark calibrates in h-coordinates;
  (S4) the ratio rho_j = cof_j / (top minor of P_j) is independent of j.

The 10-cell mark E = {(0,1),(0,2),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1),(4,0)}, w = 3,
v = (-2, 2), phases (2, 2), whose v_0 = -2 is neither 1 - r(E) nor 2 - r(E), calibrates in
h-coordinates, so the displacement test of check_positive_calibration_types does not decide the
coordinate type.  The census reports which marks calibrate in h and which in e.
"""
import random
from fractions import Fraction as Fr
from check_positive_section import schur, lower_coframe, window, smul, sinv, classify, run, det
from check_positive_mu import xi_formula
from check_row_probe_caps import (legal_marks, probe, is_skew, connected, random_skew, content,
                                  betas)

E10 = frozenset([(0, 1), (0, 2), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (4, 0)])


def build(E, w, v, tau, seed, J=3, Yfix=None, Sfix=None):
    """Section data: returns None if degenerate, else a dict."""
    q = max(map(content, E)) - min(map(content, E)) + 1 - w
    P = {j: probe(E, v, j) for j in range(1, J + 1)}
    rng = random.Random(seed)
    nc = J * q + w + 6
    lo = {m: Fr(rng.randint(-5, 5), rng.randint(1, 4)) for m in range(1, q)}
    h = dict(lo)
    for m in range(q, 4 * q + w + 12):
        h[m] = Fr(rng.randint(-9, 9), rng.randint(1, 5))
    try:
        g = lower_coframe(P[2], h, q)
    except StopIteration:
        return None
    if g[tau] == 0:
        return None
    l = smul([Fr(1)] + [lo[m] for m in range(1, q)], g, q)
    if l[tau] == 0:
        return None
    return dict(E=E, w=w, v=v, tau=tau, q=q, P=P, lo=lo, g=g, l=l, nc=nc, J=J)


def labels(d, Y, S):
    q, tau, nc, g, l = d['q'], d['tau'], d['nc'], d['g'], d['l']
    Sq = [Fr(0)] * nc; Yq = [Fr(0)] * nc
    for j, s in enumerate(S):
        if j * q < nc: Sq[j * q] = s
    for j, y in enumerate(Y):
        if j * q < nc: Yq[j * q] = y
    YS = smul(Yq, Sq, nc)
    G = [Fr(0)] * nc; L = [Fr(0)] * nc
    for k in range(q): G[k] = g[k]; L[k] = l[k]
    for k in range(nc - tau):
        G[k + tau] += g[tau] * (Sq[k] - (k == 0))
        L[k + tau] += l[tau] * (YS[k] - (k == 0))
    H = smul(L, sinv(G, nc), nc)
    return H, G, Sq


def fm(H):
    return lambda m: Fr(0) if m < 0 else (Fr(1) if m == 0 else H[m])


def minor(M, i0, jc):
    return det([[M[a][b] for b in range(len(M)) if b != jc] for a in range(len(M)) if a != i0])


def structure(d, Y, S):
    """Return per-j records (D_j, rho_j, cof_j) after asserting S1, S2."""
    q, tau = d['q'], d['tau']
    H, G, Sq = labels(d, Y, S)
    f = fm(H); Si = sinv(Sq, d['nc']); NC = smul(G, Si, d['nc'])
    A = schur(window(d['E'], d['w'], d['v'])[0], {m: H[m] for m in range(1, d['nc'])})
    out = []
    for j in range(1, d['J'] + 1):
        xi, ze = betas(d['P'][j]); n = len(xi) - 1
        c = [NC[z] for z in ze]
        assert c[-1] == 1 and all(NC[k] == 0 for k in range(max(ze) + 1) if k not in ze)
        res = [sum(f(x - z) * cz for z, cz in zip(ze, c)) for x in xi]
        nz = [(x, r) for x, r in zip(xi, res) if r != 0]
        assert nz == [(j * q + tau, d['l'][tau] * Y[j])], (nz, xi, ze)                   # S1
        M = [[f(x - z) for z in ze] for x in xi]
        i0 = xi.index(j * q + tau)
        cof = minor(M, i0, n)
        dm = det(M)
        assert dm == (-1) ** (i0 + n) * d['l'][tau] * Y[j] * cof                          # S2
        top = minor(M, 0, n)
        out.append((A ** (j - 1) * dm / Y[j], cof / top, cof, top))
    return out


def analyze(E, w, v, tau, seeds=range(1, 40)):
    got = 0; xis = []
    for seed in seeds:
        d = build(E, w, v, tau, seed)
        if d is None:
            continue
        rng = random.Random(900 + seed)
        draw = lambda: ([Fr(1)] + [Fr(rng.randint(1, 7), rng.randint(1, 3)) for _ in range(d['J'])],
                        [Fr(1)] + [Fr(rng.randint(-6, 6), rng.randint(1, 3)) for _ in range(d['J'])])
        try:
            r1 = structure(d, *draw()); r2 = structure(d, *draw())
        except ZeroDivisionError:
            continue
        # S2: cofactor independent of (Y, S)
        assert [x[2] for x in r1] == [x[2] for x in r2], ('cof depends on (Y,S)', sorted(E), w, v)
        # D_j and rho_j independent of (Y, S)
        assert [x[0] for x in r1] == [x[0] for x in r2]
        # S4: rho_j independent of j
        assert len({x[1] for x in r1}) == 1, ('rho depends on j', sorted(E), w, v)
        D = [x[0] for x in r1]
        # S3: geometric with ratio D_1, and D_1 = xi formula iff h-calibrated
        geo = D[1] == D[0] ** 2 and D[2] == D[0] ** 3
        H, _, _ = labels(d, *draw())
        xi = xi_formula(E, w, v, window(E, w, v)[0], {m: H[m] for m in range(1, d['nc'])})
        got += 1
        xis.append((geo, D[0] == xi))
        if got >= 3:
            break
    return got, xis


def main(census_marks=25):
    # the 10-cell mark
    marks = [m for m in legal_marks(E10) if m[0] == 3 and tuple(m[1]) == (-2, 2)]
    assert marks and marks[0][2] == (2, 2), marks
    w, v, ph = marks[0]
    got, xis = analyze(E10, w, v, ph[0])
    print('10-cell mark: samples', got, '(geometric, D_1 = xi formula):', xis)
    assert got > 0 and all(g and x for g, x in xis), 'the 10-cell mark must calibrate in h'
    rng = random.Random(31); seen = set(); tries = 0; stat = {'h': 0, 'e': 0, 'other': 0}; bad = []
    while sum(stat.values()) < census_marks and tries < 100000:
        tries += 1
        E = random_skew(rng, rng.randint(2, 4))
        if E in seen or not is_skew(E) or not connected(E) or not 2 <= len(E) <= 10:
            continue
        seen.add(E)
        for w, v, ph in legal_marks(E):
            if ph is None or ph[0] != ph[1] or not 0 < ph[0] < w:
                continue
            if not all(is_skew(probe(E, v, j)) and connected(probe(E, v, j)) for j in (1, 2, 3)):
                continue
            got, xis = analyze(E, w, v, ph[0])
            if not got:
                continue
            rows = len({x[0] for x in E})
            if all(g and x for g, x in xis):
                stat['h'] += 1
            elif not any(g for g, _ in xis):
                stat['e'] += 1
            else:
                stat['other'] += 1; bad.append((sorted(E), w, v, xis))
    print('census (h-calibrated, not h, mixed):', stat)
    assert not bad, bad[:2]
    assert stat['h'] > 0
    print('PASS: S1, S2, S4 hold; Phi(h_j) = xi^j Y_j on every h-calibrated mark')


if __name__ == '__main__':
    main()
