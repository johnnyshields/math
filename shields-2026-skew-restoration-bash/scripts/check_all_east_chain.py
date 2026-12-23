"""The all-east interior chain on literal sources.

For a legal mark `(E, W, v, a)` of period `p` and width `w >= 2` whose middle phases are `(s, 0)` with
`s < w`, and the horizontal row `D` of `M >= 3` cells (the all-east outer: every interior proper flag of `D` is
absent), the composite `F = D o E` has span `N + 1 = M p + w`.  With random rational raw letters the script builds
the own normalized whole `Q = G^{-1} W G` of `F` and of its half-turn (`W` the embedded negative inverse of the
proper board, `G` the lower Toeplitz gauge of the creation column `e_0 + W H e_0`), the windows
`Z_sigma` (site 1), `Z'_sigma` (site 2) and `I_sigma` (site 0) of width `w + 1`, and tests, for the source read as
its own mate:

 (hZ)   the interior boards of each reading agree at sites 1 and 2;
 (D)    with `D = Z_f - Z_t`: row 0 of `D` has highest nonzero input `d` and its last column has earliest
        nonzero output `c`, with `c + d = w` (the two e30 values are independent observations, so this is a
        real test of the relation between the two pivots), `0 < c`, and `D_{c,w} != 0`;
 (ETO)  `((Z_f - Z_t) T_q - (W_f - W_t)) E_f = 0` for every `q <= w`, `E_f` the matrix `Z_f - I_f` without its
        first row, where `W_sigma` is the Toeplitz matrix of the stride-`p` connection column of `Q_sigma`;
 (E)    `E_f = 0` (and `E_t = 0`).

Paper section: `subsec:private-suffix-e30`, `rs:interior-cap-separation`.  The mate is the source itself, so this
is a non-vacuity check of the hypotheses of the commutant pipeline (`hZ`, the two pivots, `D_{0,b} = 0` for
`b > d`), not a test of a changing mate.  No Lean data is read.
"""
import random
import sys
from fractions import Fraction
from check_slot_residual_cut import shapes, marks, compose, norm, shift, span, words, row, endpoints, diag, skew


def rotate(S):
    return norm(frozenset((-i, -j) for i, j in S))


def content(x):
    return x[1] - x[0]


def phase_bound(m):
    if not m.W:
        return 0, 0
    c0 = min(content(x) for x in m.E)

    def lo(a):
        return min(x[0] for x in m.E if content(x) == c0 + a)

    def hi(a):
        return max(x[0] for x in m.E if content(x) == c0 + a)
    lower = [a for a in range(m.w) if (lo(a + m.p) - m.v[0] - lo(a) > 0) or (hi(a + m.p) - m.v[0] - hi(a) < 0)]
    upper = [a for a in range(m.w) if (lo(a + m.p) - m.v[0] - lo(a) < 0) or (hi(a + m.p) - m.v[0] - hi(a) > 0)]
    sph = min(lower) if lower else m.w
    tph = len(upper)
    return sph, tph


def mat_inv(A):
    n = len(A)
    M = [[Fraction(x) for x in r] + [Fraction(int(i == j)) for j in range(n)] for i, r in enumerate(A)]
    for i in range(n):
        piv = next(r for r in range(i, n) if M[r][i] != 0)
        M[i], M[piv] = M[piv], M[i]
        inv = 1 / M[i][i]
        M[i] = [x * inv for x in M[i]]
        for r in range(n):
            if r != i and M[r][i] != 0:
                f = M[r][i]
                M[r] = [x - f * y for x, y in zip(M[r], M[i])]
    return [r[n:] for r in M]


def mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def sub(A, B):
    return [[a - b for a, b in zip(r, s)] for r, s in zip(A, B)]


def normalized_whole(F, rawv):
    n, X, Y = words(F)
    raw = lambda k: Fraction(1) if k == 0 else (rawv[k] if 0 < k <= n else Fraction(0))
    R = [k for k in range(1, n) if X[k] == 1]
    C = [k for k in range(1, n) if Y[k] == 1]
    assert len(R) == len(C)
    W = [[Fraction(0)] * n for _ in range(n)]
    if R:
        Bm = [[raw(r - c) for c in C] for r in R]
        Bi = mat_inv(Bm)
        for j, c in enumerate(C):
            for i, r in enumerate(R):
                W[c][r] = -Bi[j][i]
    H = [[raw(i - j) if i >= j else Fraction(0) for j in range(n)] for i in range(n)]
    # creation column  e_0 + W H e_0
    He0 = [H[i][0] for i in range(n)]
    g = [Fraction(int(i == 0)) + sum(W[i][k] * He0[k] for k in range(n)) for i in range(n)]
    assert g[0] == 1
    G = [[g[i - j] if i >= j else Fraction(0) for j in range(n)] for i in range(n)]
    Q = mul(mul(mat_inv(G), W), G)
    return n, Q


def win(Q, a, w):
    return [r[a:a + w + 1] for r in Q[a:a + w + 1]]


def conn_toeplitz(Q, p, w, q):
    """Lower Toeplitz matrix of the column `Q[p + r, p + q]`, `r = 0..w`."""
    col = [Q[p + r][p + q] for r in range(w + 1)]
    return [[col[i - j] if i >= j else Fraction(0) for j in range(w + 1)] for i in range(w + 1)]


def shift_mat(w, q):
    return [[Fraction(int(i == j + q)) for j in range(w + 1)] for i in range(w + 1)]


def main(max_cells=8, Ms=(2, 3, 4), seed=3, limit=None):
    random.seed(seed)
    seen = set()
    stats = {}
    count = 0
    for n_cells in range(5, max_cells + 1):
        for E in shapes(n_cells):
            E = norm(E)
            if E in seen or not skew(E):
                continue
            seen.add(E)
            try:
                ms = marks(E)
            except AssertionError:
                continue
            for mk in ms:
                if mk.case != 'a' or mk.w < 2 or not mk.W:
                    continue
                sph, tph = phase_bound(mk)
                if tph != 0 or not (1 <= sph < mk.w):
                    continue
                p, w = mk.p, mk.w
                for M in Ms:
                    F = compose(row(M), mk)
                    n = span(F)
                    if n != M * p + w:
                        continue
                    rawv = {k: Fraction(random.randint(1, 9), random.randint(1, 5)) for k in range(1, n + 2)}
                    try:
                        _, Qf = normalized_whole(F, rawv)
                        _, Qt = normalized_whole(rotate(F), rawv)
                    except StopIteration:
                        stats[('singular',)] = stats.get(('singular',), 0) + 1
                        continue
                    I_f, Z_f = win(Qf, 0, w), win(Qf, p, w)
                    I_t, Z_t = win(Qt, 0, w), win(Qt, p, w)
                    res = {}
                    res['M'] = M
                    if M >= 3:
                        res['hZ'] = (win(Qf, 2 * p, w) == Z_f) and (win(Qt, 2 * p, w) == Z_t)
                    else:
                        res['hZ'] = True
                    Dm = sub(Z_f, Z_t)
                    nz = [b for b in range(w + 1) if Dm[0][b] != 0]
                    d = max(nz) if nz else None
                    res['rowD'] = d is not None and d >= 1
                    lastcol = [r for r in range(w + 1) if Dm[r][w] != 0]
                    c_obs = min(lastcol) if lastcol else None
                    res['c+d=w'] = (d is not None and c_obs is not None and c_obs + d == w)
                    if res['rowD'] and res['c+d=w']:
                        c = w - d
                        res['pivot'] = (c <= d) and (c >= 1) and Dm[c][w] != 0
                        res['c<=d'] = c <= d
                    else:
                        res['pivot'] = False
                    A_f = sub(Z_f, I_f)
                    E_f = [r[:] if i else [Fraction(0)] * (w + 1) for i, r in enumerate(A_f)]
                    A_t = sub(Z_t, I_t)
                    E_t = [r[:] if i else [Fraction(0)] * (w + 1) for i, r in enumerate(A_t)]
                    res['E=0'] = all(x == 0 for r in E_f for x in r) and all(x == 0 for r in E_t for x in r)
                    ok_eto = True
                    for q in (range(w + 1) if M >= 3 else ()):
                        Wf = conn_toeplitz(Qf, p, w, q)
                        Wt = conn_toeplitz(Qt, p, w, q)
                        T = shift_mat(w, q)
                        Dp = sub(mul(Dm, T), sub(Wf, Wt))
                        prod = mul(Dp, E_f)
                        if any(x != 0 for r in prod for x in r):
                            ok_eto = False
                    res['ETO'] = ok_eto
                    key = tuple(sorted(res.items()))
                    stats[key] = stats.get(key, 0) + 1
                    count += 1
                    if limit and count >= limit:
                        return stats
    return stats


if __name__ == '__main__':
    st = main(int(sys.argv[1]) if len(sys.argv) > 1 else 8)
    for k, v in sorted(st.items(), key=lambda kv: -kv[1]):
        print(v, dict(k) if k and isinstance(k[0], tuple) else k)
    real = {k: v for k, v in st.items() if k and isinstance(k[0], tuple)}
    assert real, 'no instance'
    for k in real:
        d = dict(k)
        assert d['hZ'] and d['rowD'] and d['c+d=w'] and d['E=0'] and d['ETO'], d
        assert d['pivot'] == d['c<=d'], d
    assert any(dict(k)['c<=d'] for k in real) and any(not dict(k)['c<=d'] for k in real)
    print('PASS')
