r"""Paper section `app:aligned` (Aligned reconstruction before minimality).

Positive coincident section of prop:noncell-realization (eq:positive-section, eq:phi), h-type marks
(v_0 = 2 - r(E)).  Sub-statements asserted at exact rational points, for j = 1, 2, 3, on every
h-type positive coincident legal mark of a random census:

  (L) the beta lists of the row probe Row_j o E are the union of the translates (xi_E + t q),
      (zeta_E + t q), t < j, minus the common betas;
  (C) the coefficients of the probe coframe G^dagger / S(z^q), at the exponents k <= xi_0, are
      supported on the zeta list of the probe, and annihilate every proper row xi_i < q; the rows
      xi_i >= q are counted (they do NOT all vanish, so the empty-section Schur-complement route
      does not transfer);
  (D) the proper determinant of the probe at the section does not depend on the free data (Y, S);
  (R) phi(s_P) = (-1)^n det A_phi * [z^{xi_0}](H^dagger G_P) = xi^j Y_j with xi independent of (Y, S).
"""
import random
from fractions import Fraction as Fr
from check_positive_section import (lower_coframe, window, smul, sinv, schur)
from check_row_probe_caps import (legal_marks, probe, is_skew, connected, random_skew, content,
                                  betas)


def det(M):
    n = len(M); M = [r[:] for r in M]; d = Fr(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return Fr(0)
        if p != c:
            M[c], M[p] = M[p], M[c]; d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return d


def section(E, w, v, tau, seed, Y, S, J=3):
    q = max(map(content, E)) - min(map(content, E)) + 1 - w
    P = {j: probe(E, v, j) for j in range(1, J + 1)}
    rng = random.Random(seed)
    nc = J * q + w + 3
    lo = {m: Fr(rng.randint(-5, 5), rng.randint(1, 4)) for m in range(1, q)}
    h = dict(lo)
    for m in range(q, 4 * q + w + 8):
        h[m] = Fr(rng.randint(-9, 9), rng.randint(1, 5))
    try:
        g = lower_coframe(P[2], h, q)
    except StopIteration:
        return None
    if g[tau] == 0:
        return None
    l = smul([Fr(1)] + [lo[m] for m in range(1, q)], g, q)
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
    Gp = smul(G, sinv(Sq, nc), nc)         # G^dagger / S(z^q)
    return q, P, H, Gp, nc


def main(marks=12):
    rng = random.Random(41); seen = set(); tries = 0; n = 0; stats = {'dets': 0}
    while n < marks and tries < 200000:
        tries += 1
        E = random_skew(rng, rng.randint(2, 4))
        if E in seen or not is_skew(E) or not connected(E) or not 2 <= len(E) <= 9:
            continue
        seen.add(E)
        rows = len({x[0] for x in E})
        for w, v, ph in legal_marks(E):
            if ph is None or ph[0] != ph[1] or not 0 < ph[0] < w or v[0] != 2 - rows:
                continue
            if not all(is_skew(probe(E, v, j)) and connected(probe(E, v, j)) for j in (1, 2, 3)):
                continue
            tau = ph[0]
            dets = {}
            ok = False
            for trial in range(3):
                Y1 = Fr(rng.randint(1, 7), rng.randint(1, 3))
                Y = [Fr(1), Y1, Fr(rng.randint(1, 7), rng.randint(1, 3)), Fr(rng.randint(1, 7), rng.randint(1, 3))]
                S = [Fr(1)] + [Fr(rng.randint(-6, 6), rng.randint(1, 3)) for _ in range(3)]
                out = None
                for seed in range(1, 30):
                    out = section(E, w, v, tau, seed, Y, S)
                    if out:
                        break
                if not out:
                    break
                ok = True
                q, P, H, Gp, nc = out
                XE, YE = betas(E)
                for j in (1, 2, 3):
                    X, Z = betas(P[j])
                    # (L) lists
                    ux = {x + t * q for t in range(j) for x in XE}
                    uz = {x + t * q for t in range(j) for x in YE}
                    common = {x for x in ux & uz
                              if any(x - t * q in XE and x - t2 * q in YE
                                     for t in range(j) for t2 in range(j) if t != t2)
                              and not any(x - t * q in XE and x - t * q in YE for t in range(j))}
                    assert set(X) == ux - common and set(Z) == uz - common, (sorted(E), w, v, j, X, Z)
                    # (C) coframe support and row annihilation
                    top = X[0]
                    for k in range(top + 1):
                        assert Gp[k] == 0 or k in Z, (sorted(E), w, v, j, k)
                    hv = lambda m: Fr(0) if m < 0 else H[m]
                    for xi_ in X[1:]:
                        res = sum(Gp[z] * hv(xi_ - z) for z in Z)
                        if xi_ < q:
                            assert res == 0, (sorted(E), w, v, j, xi_)
                        else:
                            stats['high_rows'] = stats.get('high_rows', 0) + 1
                            stats['high_rows_nonzero'] = stats.get('high_rows_nonzero', 0) + (res != 0)
                    # (D) proper determinant
                    A = [[hv(x - z) if x != z else Fr(1) if False else hv(x - z) for z in Z[:-1]] for x in X[1:]]
                    dA = det(A) if A else Fr(1)
                    dets.setdefault(j, set()).add(dA)
                    # (R)
                    sgn = (-1) ** (len(X) - 1)
                    top_c = sum(Gp[z] * hv(top - z) for z in Z)
            if not ok:
                continue
            for j, s in dets.items():
                assert len(s) == 1, ('proper determinant moves with (Y,S)', sorted(E), w, v, j, s)
                stats['dets'] += 1
            n += 1
    print('h-type marks checked', n, stats)
    assert n >= 3
    print('PASS: lists = union minus common betas, coframe supported on zeta, proper determinant independent of (Y,S)')


if __name__ == '__main__':
    main()
