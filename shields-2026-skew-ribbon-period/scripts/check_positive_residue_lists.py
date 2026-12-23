r"""Paper section `app:aligned` (prop:noncell-realization, eq:capped-core-quotient, eq:positive-section).

List-level inputs of the positive coincident section, asserted on every connected outer J (up to 6
cells) glued through every legal ordinary-(a) coincident mark (s = t = tau, 0 < tau < v) of every
inner U (up to 10 cells), with E = J o_eta U of period q, width v, span R q + v:

  * residue quotient at the offset rho = tau:
        X_E cap (tau + qZ) = q X_J + tau,   Y_E cap (tau + qZ) = q Y_J + tau;
  * the coincident return is absent from the upper list and present in the lower one:
        tau not in X_E,  tau in Y_E,  R q + tau in X_E,  and v < q;
  * the physical top row R q + v is not in the selected class (v - tau is not a multiple of q),
    so the top row is a separate native cap record;
  * the offset is determined: tau is the only residue rho mod q whose class of the two lists is
    a connected diagram of span R (equal sizes, tops R and 0, positive height on [0, R));
  * the first end window against the inner U and, through the half-turn, the last end window
    (rotated E, rotated mark, transported phase v - tau):
        x in X_E, 0 < x < q  =>  x in X_U,        y in Y_U  =>  y in Y_E;
  * the rows of the selected class strictly between the ends are exactly the rows of the section
    diagram: x in X_E, x = tau mod q, x > tau  =>  (x - tau)/q in X_J.

The last two bullets are what the positive section vanishing consumes (positive_source_vanishing).

The section itself is then built from the definitions and tested end to end: low labels
h_1, ..., h_{q-1} random rationals, the lower native coframe g (constant term one, supported on the
columns of Y_E below q) solving the rows of X_E in (0, q), l = [H g]_{<q} (so tau not in X_E leaves
l_tau free and nonzero), the section diagram J with a coframe S solving its proper rows, the labels
Y with the top row of J solved, and
    G = g + g_tau z^tau (S(z^q) - 1),  L = l + l_tau z^tau (Y(z^q) S(z^q) - 1),  H = L / G.
Asserted: the system for g is square, g_tau != 0 and l_tau != 0 (generic labels), the low labels of
H are the given ones, and det[h_{x - y}]_{x in X_E, y in Y_E} at h_m = [z^m] H is zero.
"""
import random
import sys
from fractions import Fraction as Fr

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from _gluing_common import compose, rotate, rotated_mark, span  # noqa: E402
from _mark_builders import betas, diagrams, marks, phases  # noqa: E402
from check_empty_source_lists import is_skew_connected  # noqa: E402


def klass(L, q, a):
    return sorted((x - a) // q for x in L if (x - a) % q == 0)


def feasible_class(XE, YE, q, rho, R):
    """Whether the residue class rho mod q of the lists is a connected diagram of span R:
    equal sizes, tops R and 0, and the height H(j) = #{y <= j} - #{x <= j} positive on [0, R)."""
    X = [(x - rho) // q for x in XE if (x - rho) % q == 0]
    Y = [(y - rho) // q for y in YE if (y - rho) % q == 0]
    if len(X) != len(Y) or R not in X or 0 not in Y:
        return False
    if any(x <= 0 or x > R for x in X) or any(y < 0 or y >= R for y in Y):
        return False
    return all(sum(y <= j for y in Y) - sum(x <= j for x in X) > 0 for j in range(R))


def windows(E, U, q):
    XE, YE = betas(E)
    XU, YU = betas(U)
    w1 = all(x in XU for x in XE if 0 < x < q)
    w2 = all(y in YE for y in YU)
    return w1, w2


def solve(A, b):
    """Solve the square system A u = b over the rationals; None when singular."""
    n = len(A)
    M = [A[i][:] + [b[i]] for i in range(n)]
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return None
        M[c], M[p] = M[p], M[c]
        M[c] = [a / M[c][c] for a in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [a - f * bb for a, bb in zip(M[r], M[c])]
    return [M[i][n] for i in range(n)]


def det(M):
    n = len(M)
    M = [r[:] for r in M]
    d = Fr(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return Fr(0)
        if p != c:
            M[c], M[p] = M[p], M[c]
            d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            M[r] = [a - f * bb for a, bb in zip(M[r], M[c])]
    return d


def smul(a, b, n):
    return [sum(a[i] * b[k - i] for i in range(k + 1) if i < len(a) and k - i < len(b))
            for k in range(n)]


def sdiv(a, b, n):
    out = []
    for k in range(n):
        out.append((a[k] if k < len(a) else 0)
                   - sum(b[i] * out[k - i] for i in range(1, k + 1) if i < len(b)))
    return out


def vanishing(rng, E, J, q, v, tau, R):
    """The positive section built from the definitions; returns None when it is degenerate."""
    XE, YE = betas(E)
    XJ, YJ = betas(J)
    N = R * q + v + 1
    h = [Fr(1)] + [Fr(rng.randint(10, 10**6) * rng.choice((-1, 1)), rng.randint(1, 10**3)) for _ in range(q - 1)]
    f = lambda m: Fr(0) if m < 0 else (h[m] if m < q else Fr(0))
    cols = sorted(y for y in YE if y < q)
    assert cols[0] == 0 and tau in cols
    rows = sorted(x for x in XE if 0 < x < q)
    assert len(rows) == len(cols) - 1, (rows, cols)
    A = [[f(x - k) for k in cols[1:]] for x in rows]
    u = solve(A, [-f(x) for x in rows]) if rows else []
    if u is None:
        return None
    g = [Fr(0)] * q
    g[0] = Fr(1)
    for k, c in zip(cols[1:], u):
        g[k] = c
    l = smul(h, g, q)
    assert g[tau] != 0 and l[tau] != 0, (g[tau], l[tau], cols, rows, q, v, tau)
    assert all(l[x] == 0 for x in rows)
    # section diagram: coframe S of J solving its proper rows at the labels Y
    Y = [Fr(1)] + [Fr(rng.randint(10, 10**6) * rng.choice((-1, 1)), rng.randint(1, 10**3)) for _ in range(N)]
    dcols = sorted(YJ)
    prow = sorted(x for x in XJ if x < R)
    assert dcols[0] == 0 and len(prow) == len(dcols) - 1
    B = [[Y[x - m] if x - m >= 0 else Fr(0) for m in dcols[1:]] for x in prow]
    dd = solve(B, [-Y[x] for x in prow]) if prow else []
    if dd is None:
        return None
    S = [Fr(0)] * (R + 1)
    S[0] = Fr(1)
    for m, c in zip(dcols[1:], dd):
        S[m] = c
    top = sum(S[m] * Y[R - m] for m in range(R + 1))
    Y[R] -= top          # S has no entry at R unless R is a column; adjust the top label
    if R in dcols:
        return None
    assert sum(S[m] * Y[R - m] for m in range(R + 1)) == 0
    YS = smul(Y, S, R + 1)
    # sparse series in z^q
    Gs = [Fr(0)] * N
    Ls = [Fr(0)] * N
    for k in range(q):
        Gs[k] += g[k]
        Ls[k] += l[k]
    for m in range(R + 1):
        if tau + q * m < N:
            Gs[tau + q * m] += g[tau] * ((S[m] if m else 0))
            Ls[tau + q * m] += l[tau] * (YS[m] if m else 0)
    H = sdiv(Ls, Gs, N)
    assert all(H[m] == h[m] for m in range(q))
    hh = lambda m: Fr(0) if m < 0 else H[m]
    return det([[hh(x - y) for y in YE] for x in XE])


def main():
    outers = list(diagrams(6, 2))
    inners = list(diagrams(10, 2))
    n = 0
    n_vanish = [0]
    bad = {"w1": 0, "w2": 0, "w1r": 0, "w2r": 0}
    for U in inners:
        for mk in marks(U):
            if not mk.lower:
                continue
            s, t = phases(mk)
            q, v = mk.period, mk.width
            if not (s == t and mk.case == 'a'):
                continue
            tau = s
            assert 0 < tau < v
            assert v < q, (sorted(U), v, q)
            mr = rotated_mark(mk)
            for J in outers:
                try:
                    E = compose(J, mk)
                except AssertionError:
                    continue
                if not is_skew_connected(E):
                    continue
                R = span(J)
                XE, YE = betas(E)
                XJ, YJ = betas(J)
                assert span(E) == R * q + v
                assert klass(XE, q, tau) == sorted(XJ) and klass(YE, q, tau) == sorted(YJ)
                assert tau not in XE and tau in YE and R * q + tau in XE
                assert (v - tau) % q != 0 and R * q + v in XE
                assert all((x - tau) // q in XJ for x in XE if (x - tau) % q == 0 and x > tau)
                assert [r for r in range(q) if feasible_class(XE, YE, q, r, R)] == [tau], \
                    (sorted(E), q, v, tau)
                w1, w2 = windows(E, mk.inner, q)
                bad["w1"] += not w1
                bad["w2"] += not w2
                Er = rotate(E)
                w1r, w2r = windows(Er, mr.inner, q)
                bad["w1r"] += not w1r
                bad["w2r"] += not w2r
                n += 1
                if len(E) <= 60:
                    rng = random.Random(n)
                    d = vanishing(rng, E, J, q, v, tau, R)
                    if d is not None:
                        assert d == 0, (sorted(E), sorted(J), q, v, tau)
                        n_vanish[0] += 1
    assert n > 20, n
    assert n_vanish[0] > 30, n_vanish
    print(f"ok: {n} coincident (a) compositions, {n_vanish[0]} section vanishings; window failures {bad}")
    assert all(c == 0 for c in bad.values()), bad


if __name__ == "__main__":
    main()
