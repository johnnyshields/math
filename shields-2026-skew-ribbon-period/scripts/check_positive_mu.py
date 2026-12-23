r"""Paper section `app:aligned` (Aligned reconstruction before minimality).

Positive coincident section of prop:noncell-realization (eq:positive-section,
eq:exact-corner-transport, eq:phi).  For h-type marks (v_0 = 2 - r(E)) asserts, at exact rational
points, that Phi(h_j) = mu xi^j Y_j with mu = 1, and that xi = (-1)^{r_2 - r_1} A B C with
A = s_W, B = s_{hat W}, C = s_{hat O}, where E^- = {x in E : x + (1,1) in E},
K_- = E^- on contents [0,w), K_+ = E^- on contents [p,p+w), hat W = K_- u (K_+ - v),
hat O = E^- minus (K_- u K_+), r_j = number of rows of Row_j o E.  The probe free data are
S = 1 - Y_1 z^q style: Y_2 = Y_1^2 is imposed by the Y list below.
"""
import random
from fractions import Fraction as Fr
from check_positive_section import (run, schur, lower_coframe, window, smul, sinv, classify)
from check_row_probe_caps import (legal_marks, probe, is_skew, connected, random_skew, content,
                                  normalize)


def components(cells):
    cells = set(cells); out = []
    while cells:
        st = [next(iter(cells))]; seen = {st[0]}
        while st:
            i, j = st.pop()
            for d in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                x = (i + d[0], j + d[1])
                if x in cells and x not in seen:
                    seen.add(x); st.append(x)
        out.append(frozenset(seen)); cells -= seen
    return out


def schur_any(cells, h):
    r = Fr(1)
    for comp in components(cells):
        assert is_skew(comp), sorted(comp)
        r *= schur(normalize(comp), h)
    return r


def run2(E, w, v, tau, seed, Y, S, J=3):
    """Same construction as check_positive_section.run, returning (Phi(h_j), final labels)."""
    q = max(map(content, E)) - min(map(content, E)) + 1 - w
    P = {j: probe(E, v, j) for j in range(1, J + 1)}
    W = window(E, w, v)[0]
    rng = random.Random(seed)
    nc = J * q + w + 2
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
    hv = {m: H[m] for m in range(1, nc)}
    A = schur(W, hv)
    return [A ** (j - 1) * schur(P[j], hv) for j in range(1, J + 1)], hv, W, q


def xi_formula(E, w, v, W, hv):
    cs = [content(x) for x in E]; lo = min(cs); p = max(cs) - lo + 1 - w
    Em = {x for x in E if (x[0] + 1, x[1] + 1) in E}
    Kminus = {x for x in Em if lo <= content(x) < lo + w}
    Kplus = {x for x in Em if lo + p <= content(x) < lo + p + w}
    What = Kminus | {(i - v[0], j - v[1]) for i, j in Kplus}
    Ohat = Em - Kminus - Kplus
    r = lambda D: len({x[0] for x in D})
    sign = (-1) ** (r(probe(E, v, 2)) - r(probe(E, v, 1)))
    return sign * schur(W, hv) * schur_any(What, hv) * schur_any(Ohat, hv)


def main(marks=40):
    rng = random.Random(23); seen = set(); tries = 0; n = 0; bad = []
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
            for seed in range(1, 30):
                Y1 = Fr(rng.randint(1, 7), rng.randint(1, 3))
                Y = [Fr(1), Y1, Y1 ** 2, Fr(rng.randint(1, 7), rng.randint(1, 3))]
                S = [Fr(1), Fr(1) * -Y1, Fr(0), Fr(0)]   # S = 1 - Y_1 z^q
                out = run2(E, w, v, ph[0], seed, Y, S)
                if out:
                    break
            if not out:
                continue
            p, hv, W, q = out
            xi = xi_formula(E, w, v, W, hv)
            mu = p[0] / Y[1] / xi
            rat = [p[j] / (mu * xi ** (j + 1) * Y[j + 1]) for j in range(3)]
            n += 1
            if mu != 1 or rat != [1, 1, 1]:
                bad.append((sorted(E), w, v, mu, rat))
    print('h-type marks checked', n)
    if bad:
        print('mu != 1 or xi formula fails:', bad[:3])
    assert n > 5 and not bad
    print('PASS: Phi(h_j) = xi^j Y_j, xi = (-1)^(r2-r1) A B C, mu = 1')


if __name__ == '__main__':
    main()
