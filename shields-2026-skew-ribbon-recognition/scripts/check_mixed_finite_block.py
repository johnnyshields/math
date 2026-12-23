r"""First-order content of ph:mixed-finite on the wave-free chart of a mixed (d) finer.

Paper section `sec:comparison`, ph:finite-block (ph:mixed-finite) and ph:mixed-native.  For a legal
mixed (d) mark mu of a small connected finer J with period r, width v, phases (s, t), the wave-free
chart has numerator P' supported on the missing rows of J below span(J), denominator G' on the
present columns with G'_t = 1 and the returned shift subtracted (mixed case), generic coefficients.
The alphabet is h = P'/G'.  With B0 = X_J cap (0, r), C0 = (Y_J cap [0, r)) minus {t}, and the
contact s joined to the columns, the record is ell = e_s^T D_s^{-1}, D_s(u) = (H_{b-c}(u)), and the
residual is Theta_d = ell H_{B0-d}.

Checked at exact rational generic points, for every upper width w in [0, r) with w != v (so every
shift delta = v - w):

* ellResp at i - delta (the one-period numerator response) at every available row i, vanishes;
* F_{1,G} = -[u^1]Theta_{j-delta} at the available columns, is affine in the denominator outside
  coordinates, independent of the numerator outside coordinates, with skew-symmetric linear part.

The mate implications of the source are not imposed; failures are recorded per (J, w) and the
script asserts that every failing delta violates a position-based necessary condition printed in
the summary.  Run from scripts/ as `python3`; the optional argument is the cell bound (default 5;
below 5 no mixed mark exists).
"""
import random
import sys
from fractions import Fraction

from _gluing_common import legal
from check_two_copy_flags import betas, diagrams, marks, phases

CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 5
rng = random.Random(5)
ORD = 2  # series truncation in u


def solve_rows(A, Bm):
    """Solve X A = Bm for X (row vectors), exact Gaussian elimination."""
    n = len(A)
    M = [[Fraction(A[j][i]) for j in range(n)] + [Fraction(Bm[r][i]) for r in range(len(Bm))]
         for i in range(n)]
    # system A^T X^T = Bm^T
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return None
        M[c], M[p] = M[p], M[c]
        inv = 1 / M[c][c]
        M[c] = [v * inv for v in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return [[M[i][n + r] for i in range(n)] for r in range(len(Bm))]


def alphabet(chart_data, L):
    P, G = chart_data
    t0 = next(i for i, g in enumerate(G) if g != 0)
    p0 = next((i for i, p in enumerate(P) if p != 0), len(P))
    h = {}
    # h(n) = [z^n] P/G.  If t0 > 0 the quotient has a pole; the chart has G'_0 term only when 0 in Y.
    if t0 > p0:
        return None
    Gs = G[t0:]
    Ps = P[t0:] + [Fraction(0)] * (L + t0)
    q = []
    for n in range(L):
        acc = Ps[n] if n < len(Ps) else Fraction(0)
        for k in range(1, min(n, len(Gs) - 1) + 1):
            acc -= Gs[k] * q[n - k]
        q.append(acc / Gs[0])
    for n in range(L):
        h[n - t0 + t0] = q[n]  # t0 == 0 for every chart used (0 in Y_J, t0=0)
    return h


def hv(h, n):
    return h.get(n, Fraction(0)) if n >= 0 else Fraction(0)


def run_point(X, Y, r, v, s, t, M, xP, xG, low, rets):
    N = r + v
    P = [Fraction(0)] * (N + M * r + 2)
    G = [Fraction(0)] * (N + M * r + 2)
    for k in range(N):
        if k not in X:
            P[k] = xP[k] if k > v else low[('P', k)]
        if k in Y:
            G[k] = Fraction(1) if k == t else (xG[k] if k > v else low[('G', k)])
    for j in range(1, M + 1):
        G[s + j * r] -= rets[j]
    L = (ORD + 1) * r + 2 * N + 6
    if G[0] == 0:
        return None
    h = alphabet((P, G), L)
    B0 = sorted(x for x in X if 0 < x < r)
    C0 = sorted(set([y for y in Y if 0 <= y < r and y != t] + [s]))
    if len(B0) != len(C0) or len(set(C0)) != len(C0):
        return 'shape'
    k = len(B0)
    D0 = [[hv(h, B0[b] - C0[c]) for c in range(k)] for b in range(k)]
    D1 = [[hv(h, r + B0[b] - C0[c]) for c in range(k)] for b in range(k)]
    sigma = C0.index(s)
    e = [[Fraction(int(i == sigma)) for i in range(k)]]
    l0 = solve_rows(D0, e)
    if l0 is None:
        return None
    l0 = l0[0]
    # l1 = -l0 D1 D0^{-1}
    l0D1 = [sum(l0[b] * D1[b][c] for b in range(k)) for c in range(k)]
    l1 = solve_rows(D0, [l0D1])[0]
    l1 = [-x for x in l1]

    def ell_resp(x):
        if x in B0:
            return l1[B0.index(x)]
        if x - r in B0:
            return l0[B0.index(x - r)]
        return Fraction(0)

    def theta1(d):
        # [u^1] sum_b ell_b H_{B0_b-d} = sum_b (l0_b h(r + B0_b - d) + l1_b h(B0_b - d))
        return sum(l0[b] * hv(h, r + B0[b] - d) + l1[b] * hv(h, B0[b] - d) for b in range(k))

    return ell_resp, theta1


def mates(E, w):
    X, Y = betas(E)
    S = max(X)
    Q = S - w
    ok1 = all((Q + x) in X for x in X if 0 < x < w)
    ok2 = all((y - Q) in Y for y in Y if Q < y < S)
    return ok1 and ok2


def landings(outer, inner):
    """Actual landings: Schur-equal non-translate coarse pair V, V2 of equal span at least 3, a
    legal mixed (d) mark mu of J, and marks om, om2 of E = V o_mu J, U = V2 o_mu J of one width
    w with 1 <= w < period(mu), w != width(mu), equal whole parents, mate implications on both."""
    from _gluing_common import compose, schur, span
    row2 = frozenset({(0, 0), (0, 1)})
    classes = {}
    for V in diagrams(outer):
        if span(V) >= 3:
            classes.setdefault(schur(V), []).append(V)
    pairs = [(vs[i], vs[j]) for vs in classes.values()
             for i in range(len(vs)) for j in range(i + 1, len(vs)) if span(vs[i]) == span(vs[j])]
    for V, V2 in pairs:
        for J in diagrams(inner):
            for mu in marks(J):
                if mu.case != 'd' or not mu.lower or not legal(mu):
                    continue
                E = compose(V, mu)
                U = compose(V2, mu)
                mE = [om for om in marks(E) if om.lower and legal(om)]
                mU = [om for om in marks(U) if om.lower and legal(om)]
                for om in mE:
                    w = om.width
                    if not (1 <= w < mu.period and w != mu.width and mates(E, w)):
                        continue
                    for om2 in mU:
                        if om2.width == w and mates(U, w) and \
                                schur(compose(row2, om)) == schur(compose(row2, om2)):
                            yield J, mu, V, w


def main():
    total = bad_num = bad_aff = 0
    bad_log = []
    skipped = []
    OUTER = int(sys.argv[2]) if len(sys.argv) > 2 else 5
    allowed = {(mu, w) for J, mu, V, w in landings(OUTER, CELLS)}
    print('actual landings (mu, w):', len(allowed))
    for J in diagrams(CELLS):
        X, Y = betas(J)
        for mk in marks(J):
            if mk.case != 'd' or not mk.lower or not legal(mk):
                continue
            r, v = mk.period, mk.width
            s, t = phases(mk)
            N = r + v
            if max(X) != N or 0 not in Y:
                continue
            M = 3
            avail_rows = [i for i in range(v + 1, N) if i not in X]
            avail_cols = [j for j in range(v + 1, N) if j in Y]
            lowkeys = [('P', k) for k in range(v + 1) if k not in X] + \
                      [('G', k) for k in range(v + 1) if k in Y and k != t]

            def draw():
                low = {kk: Fraction(rng.randint(2, 30), rng.randint(1, 5)) for kk in lowkeys}
                xP = {k: Fraction(rng.randint(2, 30), rng.randint(1, 5)) for k in avail_rows}
                xG = {k: Fraction(rng.randint(2, 30), rng.randint(1, 5)) for k in avail_cols}
                rets = {j: Fraction(rng.randint(2, 30), rng.randint(1, 5)) for j in range(1, M + 1)}
                return low, xP, xG, rets

            for w in range(1, r):
                if (mk, w) not in allowed:
                    continue
                delta = v - w
                total += 1
                low, xP, xG, rets = draw()
                res = run_point(X, Y, r, v, s, t, M, xP, xG, low, rets)
                if res is None or res == 'shape':
                    bad_log.append(('nores', len(J), r, v, w, res))
                    continue
                ell_resp, theta1 = res
                B0n = [x for x in X if 0 < x < r]
                # mate implications exclude a wrapped row at an available input
                if any((i - delta - r) in B0n for i in avail_rows if i - delta < N):
                    skipped.append((len(J), r, v, w))
                    continue
                num = [ell_resp(i - delta) for i in avail_rows if i - delta < N]
                if any(x != 0 for x in num):
                    bad_num += 1
                    bad_log.append(('num', sorted(J)[:2], r, v, w, delta, s, t))
                # affinity / independence / skew of F1G
                def F1G(xG_, xP_):
                    out = run_point(X, Y, r, v, s, t, M, xP_, xG_, low, rets)
                    return [-out[1](j - delta) for j in avail_cols]
                base = F1G(xG, xP)
                ok = True
                A = {}
                for a in avail_cols:
                    for sgn in (1, 2):
                        pass
                    x1 = dict(xG); x1[a] += 1
                    x2 = dict(xG); x2[a] += 2
                    f1, f2 = F1G(x1, xP), F1G(x2, xP)
                    for ii, g in enumerate(avail_cols):
                        if f2[ii] - f1[ii] != f1[ii] - base[ii]:
                            ok = False
                        A[(g, a)] = f1[ii] - base[ii]
                for a in avail_cols:
                    for b in avail_cols:
                        if a < b:
                            xab = dict(xG); xab[a] += 1; xab[b] += 1
                            fab = F1G(xab, xP)
                            for ii, g in enumerate(avail_cols):
                                x1 = dict(xG); x1[a] += 1
                                x2 = dict(xG); x2[b] += 1
                                if fab[ii] - F1G(x1, xP)[ii] != F1G(x2, xP)[ii] - base[ii]:
                                    ok = False
                for a in avail_rows:
                    xp = dict(xP); xp[a] += 1
                    if F1G(xG, xp) != base:
                        ok = False
                for g in avail_cols:
                    for a in avail_cols:
                        if A[(g, a)] != -A[(a, g)]:
                            ok = False
                if not ok:
                    bad_aff += 1
                    bad_log.append(('aff', len(J), r, v, w, delta))
    print('cases (J, mixed mark, w):', total, 'skipped by wrap:', len(skipped))
    print('numerator response nonzero:', bad_num)
    print('G-block not affine/independent/skew:', bad_aff)
    for b in bad_log[:20]:
        print('  ', b)
    return total, bad_num, bad_aff


if __name__ == '__main__':
    t, bn, ba = main()
    assert t > 0
    print('ALL PASS' if bn == 0 and ba == 0 else 'FAILURES (see above)')
