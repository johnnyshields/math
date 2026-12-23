"""Normalized power sums of the rank-`k` zeros: convergence, limit, and rate.

`thm:riesz` asserts `eq:weak-exterior`, the weak convergence of the empirical measures of
the zeros of `P_{n,k}` from `eq:Pnk`.  The route through `eq:exact-powers` closes rank one
only, so what is measured here is the rank-`k` power sums

    p_l(n, k) = sum_j (rho_{n,j}^{(k)})^l,

their limit shape, and the size of the departure from it.

The measurement rests on three exact algebraic identities, each checked here rather than
assumed:

  (i)  the rank-one staircase has generating function
           sum_m B_m(p) z^m = 1 / (1 - p h(z)),        h = 1 - f,
       so B_m(p) = sum_r p^r [z^m] h(z)^r;
  (ii) dual Jacobi-Trudi, `eq:candD`: D_{n,k}(p) = det[B_{n-i+j}(p)]_{i,j=1..k};
  (iii) the reversed rank-`k` polynomial is a Toeplitz pencil determinant,
           w^{n-k} P_{n,k}(1/w) = det(T_{n,k} - (1-w) S_n^k),
       from `eq:pencil-matrix` by substituting p = 1/w.

Identity (iii) exhibits the reversed polynomial as the n-th Toeplitz determinant of the
symbol z^{-k}(w + D(z) - 1), whose zeros in z are the negatives of the inverse branches
chi_nu(w) of `eq:Sigma-k`.  A Day-type expansion of such a determinant over the k-subsets S
of the branches, with n-independent coefficients and dominance of the modulus-minimal
cluster S_0 = {1,...,k} that defines Xfrak_k, predicts

    p_l(n, k) = n * m_l^{(k)} + gamma_l^{(k)} + O(theta^n),
    m_l^{(k)} = l [w^l] log( Xfrak_k(w) / (a_k w) ),
    theta     = |chi_k(0) / chi_{k+1}(0)| < 1,

which is `eq:exact-powers` at k = 1 (where the correction is identically zero for l <= n)
with an exponentially small correction at higher rank.  Equivalently the moment transform is

    M_{f,k}(w) = int dmu_{f,k}(p)/(1-wp) = sum_{nu=1}^{k} w / (chi_nu(w) h'(chi_nu(w))),

which at k = 1 is `eq:M-transform`.  Those `m_l^{(k)}` are exactly the moments of the
measure whose logarithmic potential is `eq:Uk`, so they are the moments `eq:potential-identity`
forces on the limit.

Everything on the polynomial side is computed in exact rational arithmetic: the staircase
determinants are evaluated at integers and interpolated, and the power sums are read off the
top coefficients through a formal logarithm.  The independent route to `m_l^{(k)}` is the
branch product: exact in sympy for the Plancherel symbol, where the branches are
chi_nu(w) = (-log(1-w) + 2 pi i nu)/gamma in closed form, and mpmath contour quadrature on
`M_{f,k}` for a rational symbol.
"""

from fractions import Fraction as Fr
from itertools import permutations
import math

import mpmath as mp
import sympy as sp

# ---------------------------------------------------------------- series utilities


def ser_mul(a, b, cap):
    """Truncated product of two coefficient lists."""
    out = [Fr(0)] * (cap + 1)
    for i, ai in enumerate(a):
        if ai == 0 or i > cap:
            continue
        for j, bj in enumerate(b):
            if i + j > cap:
                break
            if bj:
                out[i + j] += ai * bj
    return out


def h_series(dcoef, cap):
    """h(t) = 1 - f(t) = 1 - D(-t), so [t^n] h = -(-1)^n d_n for n >= 1."""
    return [Fr(0)] + [-Fr(-1) ** n * dcoef[n] for n in range(1, cap + 1)]


def h_powers(hser, cap):
    """Rows H[r][m] = [z^m] h(z)^r for r, m <= cap."""
    H = [[Fr(0)] * (cap + 1) for _ in range(cap + 1)]
    H[0][0] = Fr(1)
    cur = [Fr(0)] * (cap + 1)
    cur[0] = Fr(1)
    for r in range(1, cap + 1):
        cur = ser_mul(cur, hser, cap)
        H[r] = cur[:]
    return H


def B_at(H, m, p):
    """B_m(p) = sum_{r<=m} p^r [z^m] h^r, from the generating function 1/(1 - p h)."""
    tot = Fr(0)
    pw = Fr(1)
    for r in range(m + 1):
        c = H[r][m]
        if c:
            tot += c * pw
        pw *= p
    return tot


# ---------------------------------------------------------------- exact linear algebra


def det_fraction(M):
    """Fraction-free-enough exact determinant by Gaussian elimination over Q."""
    n = len(M)
    A = [row[:] for row in M]
    det = Fr(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] != 0), None)
        if piv is None:
            return Fr(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            det = -det
        det *= A[c][c]
        inv = Fr(1) / A[c][c]
        for r in range(c + 1, n):
            if A[r][c]:
                f = A[r][c] * inv
                for cc in range(c, n):
                    A[r][cc] -= f * A[c][cc]
    return det


def det_leibniz(M):
    """Small exact determinant, used to cross-check the elimination."""
    n = len(M)
    tot = Fr(0)
    for perm in permutations(range(n)):
        sgn = 1
        seen = list(perm)
        for i in range(n):
            for j in range(i + 1, n):
                if seen[i] > seen[j]:
                    sgn = -sgn
        prod = Fr(1)
        for i in range(n):
            prod *= M[i][perm[i]]
        tot += sgn * prod
    return tot


def interpolate(xs, ys):
    """Exact Newton interpolation, returned as an ascending coefficient list."""
    n = len(xs)
    coef = list(ys)
    for j in range(1, n):
        for i in range(n - 1, j - 1, -1):
            coef[i] = (coef[i] - coef[i - 1]) / (xs[i] - xs[i - j])
    poly = [Fr(0)] * n
    poly[0] = coef[n - 1]
    deg = 0
    for k in range(n - 2, -1, -1):
        newp = [Fr(0)] * n
        for i in range(deg + 1):
            newp[i + 1] += poly[i]
            newp[i] -= xs[k] * poly[i]
        deg += 1
        newp[0] += coef[k]
        poly = newp
    while len(poly) > 1 and poly[-1] == 0:
        poly.pop()
    return poly


# ---------------------------------------------------------------- the rank-k polynomial


def staircase_at(H, n, k, p):
    """D_{n,k}(p) = det[B_{n-i+j}(p)]_{i,j=1..k}, dual Jacobi-Trudi of `eq:candD`."""
    M = [[B_at(H, n - i + j, p) for j in range(1, k + 1)] for i in range(1, k + 1)]
    return det_fraction(M)


def rank_k_poly(H, n, k):
    """P_{n,k} as an ascending coefficient list in p, exact over Q."""
    xs = [Fr(i) for i in range(n + 2)]
    ys = [staircase_at(H, n, k, x) for x in xs]
    coef = interpolate(xs, ys)
    for r in range(k):
        assert r >= len(coef) or coef[r] == 0, (
            f"p^{k} does not divide D_{{{n},{k}}}: coefficient {r} is {coef[r]}"
        )
    P = coef[k:]
    while len(P) > 1 and P[-1] == 0:
        P.pop()
    return P


def pencil_det(dcoef, n, k, w):
    """det(T_{n,k} - (1-w) S_n^k) at a rational w, straight from `eq:pencil-matrix`."""
    M = []
    for i in range(n):
        row = []
        for j in range(n):
            s = k + j - i
            if s < 0:
                row.append(Fr(0))
            elif s == 0:
                row.append(w)
            else:
                row.append(dcoef[s])
        M.append(row)
    return det_fraction(M)


def power_sums(P, L):
    """Power sums of the roots of P from its top coefficients.

    With m = deg P, prod_j (1 - w rho_j) = sum_r (a_{m-r}/a_m) w^r =: g(w), so the power sums
    are p_l = -[w^{l-1}] g'/g.
    """
    m = len(P) - 1
    lead = P[m]
    assert lead != 0
    g = [P[m - r] / lead for r in range(min(L, m) + 1)]
    while len(g) < L + 1:
        g.append(Fr(0))
    gp = [(r + 1) * g[r + 1] for r in range(L)]
    # series division gp / g, truncated at order L-1
    q = [Fr(0)] * L
    for i in range(L):
        acc = gp[i]
        for j in range(1, i + 1):
            acc -= g[j] * q[i - j]
        q[i] = acc / g[0]
    return [None] + [-q[l - 1] for l in range(1, L + 1)]


# ---------------------------------------------------------------- symbols


def plancherel_d(cap, gamma=Fr(1)):
    """D(z) = exp(gamma z): d_n = gamma^n / n!.  Nonrational, a = b = 0."""
    return [gamma**n / Fr(math.factorial(n)) for n in range(cap + 1)]


def sym_d(cap, gamma, alphas, betas):
    """d_n of D(z) = e^{gamma z} prod (1 + alpha_i z) / prod (1 - beta_j z)."""
    out = [Fr(0)] * (cap + 1)
    for n in range(cap + 1):
        out[n] = gamma**n / Fr(math.factorial(n))
    for a in alphas:
        out = ser_mul(out, [Fr(1), Fr(a)], cap)
    for b in betas:
        geom = [Fr(b) ** n for n in range(cap + 1)]
        out = ser_mul(out, geom, cap)
    return out


# ---------------------------------------------------------------- exact limit, Plancherel


def plancherel_moments(k, L, gamma=1):
    """m_l^{(k)} = l [w^l] log(Xfrak_k(w)/(a_k w)) for D(z) = e^{gamma z}.

    h(t) = 1 - e^{-gamma t}, so h(t) = w has the closed-form branches
    chi_nu(w) = (L + 2 pi i nu)/gamma with L = -log(1-w).  The modulus-minimal cluster of
    odd size k is nu = 0, +-1, ..., +-(k-1)/2, so

        Xfrak_k(w)/(a_k w) = (L/w) prod_{j=1}^{(k-1)/2} (1 + L^2/(4 pi^2 j^2)).
    """
    assert k % 2 == 1
    w = sp.symbols("w")
    Lw = -sp.log(1 - w)
    expr = sp.log(Lw / w)
    for j in range(1, (k - 1) // 2 + 1):
        expr += sp.log(1 + Lw**2 / (4 * sp.pi**2 * j**2))
    ser = sp.series(expr, w, 0, L + 1).removeO().expand()
    poly = sp.Poly(ser, w)
    return [None] + [sp.nsimplify(l * poly.coeff_monomial(w**l)) for l in range(1, L + 1)]


# ---------------------------------------------------------------- branch route, rational


def rational_branch_moments(alphas, betas, k, L, radius=mp.mpf("0.03"), nodes=2048):
    """m_l^{(k)} by contour quadrature on M_{f,k}(w) = sum_{nu<=k} w/(chi_nu h'(chi_nu)).

    For a rational symbol the branch equation h(t) = w is A(t) - (1-w) C(t) = 0, a polynomial
    of degree R = max(a, b); the k modulus-smallest roots are the selected cluster.
    """
    mp.mp.dps = 40

    def poly_mul_asc(p, q):
        out = [mp.mpf(0)] * (len(p) + len(q) - 1)
        for i, pi in enumerate(p):
            for j, qj in enumerate(q):
                out[i + j] += pi * qj
        return out

    Aasc = [mp.mpf(1)]
    for a in alphas:
        Aasc = poly_mul_asc(Aasc, [mp.mpf(1), -mp.mpf(a)])
    Casc = [mp.mpf(1)]
    for b in betas:
        Casc = poly_mul_asc(Casc, [mp.mpf(1), mp.mpf(b)])

    def f_val(t):
        num = sum(Aasc[i] * t**i for i in range(len(Aasc)))
        den = sum(Casc[i] * t**i for i in range(len(Casc)))
        return num / den

    def hp_val(t):
        """h'(t) = -f'(t)."""
        num = sum(Aasc[i] * t**i for i in range(len(Aasc)))
        den = sum(Casc[i] * t**i for i in range(len(Casc)))
        dnum = sum(i * Aasc[i] * t ** (i - 1) for i in range(1, len(Aasc)))
        dden = sum(i * Casc[i] * t ** (i - 1) for i in range(1, len(Casc)))
        return -(dnum * den - num * dden) / den**2

    def branches(w):
        deg = max(len(Aasc), len(Casc)) - 1
        coef = [mp.mpf(0)] * (deg + 1)
        for i, c in enumerate(Aasc):
            coef[i] += c
        for i, c in enumerate(Casc):
            coef[i] -= (1 - w) * c
        desc = list(reversed(coef))
        while len(desc) > 1 and desc[0] == 0:
            desc.pop(0)
        rts = mp.polyroots(desc, maxsteps=200, extraprec=200)
        return sorted(rts, key=lambda t: abs(t))

    def Mk(w):
        rts = branches(w)
        return sum(w / (r * hp_val(r)) for r in rts[:k])

    out = [None]
    for l in range(1, L + 1):
        acc = mp.mpc(0)
        for j in range(nodes):
            th = 2 * mp.pi * j / nodes
            w = radius * mp.e ** (1j * th)
            acc += Mk(w) / w**l
        out.append(mp.re(acc / nodes))
    return out




def branch_moduli_at_zero(gamma, alphas, betas, count):
    """Moduli of the nonzero branches at w = 0, ascending: the roots of h(t) = 0, t != 0.

    For a rational symbol (gamma = 0) these are the roots of A(t) = C(t); for gamma > 0 the
    equation is transcendental and is solved by deflation from a grid of seeds.
    """
    mp.mp.dps = 30

    def f_val(t):
        num = mp.e ** (-gamma * t)
        for a in alphas:
            num *= 1 - a * t
        den = mp.mpf(1)
        for b in betas:
            den *= 1 + b * t
        return num / den

    def g(t):
        return f_val(t) - 1

    if gamma == 0:
        def poly_mul_asc(p, q):
            out = [mp.mpf(0)] * (len(p) + len(q) - 1)
            for i, pi in enumerate(p):
                for j, qj in enumerate(q):
                    out[i + j] += pi * qj
            return out

        Aasc = [mp.mpf(1)]
        for a in alphas:
            Aasc = poly_mul_asc(Aasc, [mp.mpf(1), -mp.mpf(a)])
        Casc = [mp.mpf(1)]
        for b in betas:
            Casc = poly_mul_asc(Casc, [mp.mpf(1), mp.mpf(b)])
        deg = max(len(Aasc), len(Casc)) - 1
        coef = [mp.mpf(0)] * (deg + 1)
        for i, c in enumerate(Aasc):
            coef[i] += c
        for i, c in enumerate(Casc):
            coef[i] -= c
        desc = list(reversed(coef))
        while len(desc) > 1 and desc[0] == 0:
            desc.pop(0)
        rts = mp.polyroots(desc, maxsteps=300, extraprec=300)
        mods = sorted(abs(r) for r in rts if abs(r) > mp.mpf("1e-20"))
        return mods[:count]

    found = []
    for re0 in [mp.mpf(x) / 2 for x in range(-40, 41)]:
        for im0 in [mp.mpf(y) / 2 for y in range(0, 41)]:
            seed = mp.mpc(re0, im0)
            if abs(seed) < mp.mpf("0.2"):
                continue
            try:
                r = mp.findroot(g, seed, maxsteps=60)
            except Exception:
                continue
            if abs(r) < mp.mpf("1e-12"):
                continue
            if any(abs(r - q) < mp.mpf("1e-10") for q in found):
                continue
            found.append(r)
    mods = sorted(abs(r) for r in found)
    return mods[:count]


def eval_poly(P, x):
    tot = Fr(0)
    for c in reversed(P):
        tot = tot * x + c
    return tot


# ---------------------------------------------------------------- identity checks


def check_identities(dcoef, cases):
    """Identities (i)-(iii) of the docstring, at exact rational arguments."""
    cap = max(n + k for n, k in cases) + 2
    H = h_powers(h_series(dcoef, cap), cap)
    for n, k in cases:
        # (i)+(ii): the dual Jacobi-Trudi k x k determinant in the B_m equals the n x n
        # pencil determinant det(p T_{n,k} + (1-p) S_n^k) of `eq:pencil-matrix`.
        for p in [Fr(1, 3), Fr(2), Fr(-5, 7)]:
            M = []
            for i in range(n):
                row = []
                for j in range(n):
                    s = k + j - i
                    if s < 0:
                        row.append(Fr(0))
                    elif s == 0:
                        row.append(Fr(1))
                    else:
                        row.append(p * dcoef[s])
                M.append(row)
            lhs = det_fraction(M)
            rhs = staircase_at(H, n, k, p)
            assert lhs == rhs, f"dual Jacobi-Trudi fails at (n,k,p)=({n},{k},{p})"
        # small determinants also by Leibniz, so the elimination is not self-certifying
        if n <= 5:
            M = [[B_at(H, n - i + j, Fr(3, 5)) for j in range(1, k + 1)]
                 for i in range(1, k + 1)]
            assert det_fraction(M) == det_leibniz(M)
        # (iii): w^{n-k} P_{n,k}(1/w) = det(T_{n,k} - (1-w) S_n^k)
        P = rank_k_poly(H, n, k)
        for w in [Fr(1, 3), Fr(2), Fr(-3, 4)]:
            lhs = w ** (n - k) * eval_poly(P, 1 / w)
            rhs = pencil_det(dcoef, n, k, w)
            assert lhs == rhs, f"pencil reversal fails at (n,k,w)=({n},{k},{w})"
    print(f"  identities (i)-(iii) exact on {cases}")


def check_roots_in_unit_interval(dcoef, cases):
    """Every zero of P_{n,k} is real and in [0,1], which `thm:transfer` predicts for odd k."""
    cap = max(n + k for n, k in cases) + 2
    H = h_powers(h_series(dcoef, cap), cap)
    p = sp.symbols("p")
    for n, k in cases:
        P = rank_k_poly(H, n, k)
        poly = sp.Poly(sum(sp.Rational(c.numerator, c.denominator) * p**i
                           for i, c in enumerate(P)), p)
        deg = poly.degree()
        assert deg == n - k, f"deg P_{{{n},{k}}} = {deg}, expected {n - k}"
        cnt = poly.count_roots(0, 1)
        assert cnt == deg, f"P_{{{n},{k}}} has {cnt} of {deg} roots in [0,1]"
    print(f"  all zeros real and in [0,1] on {cases}")


# ---------------------------------------------------------------- the measurement


def measure(dcoef, k, ns, L):
    """p_l(n,k) for n in ns, exact over Q."""
    cap = max(ns) + k + 2
    H = h_powers(h_series(dcoef, cap), cap)
    table = {}
    for n in ns:
        P = rank_k_poly(H, n, k)
        assert len(P) - 1 == n - k
        table[n] = power_sums(P, L)
    return table


def envelope_rate(nz):
    """Geometric rate of a residual envelope, by least squares on log|res| against n.

    A subdominant conjugate pair of branches makes the residual oscillate inside a geometric
    envelope, so consecutive ratios are meaningless near a sign change; the slope of the fit
    is not.
    """
    if len(nz) < 3:
        return 0.0
    xs = [float(n) for n, _ in nz]
    ys = [float(mp.log(r)) for _, r in nz]
    nn = len(xs)
    xb = sum(xs) / nn
    yb = sum(ys) / nn
    num = sum((x - xb) * (y - yb) for x, y in zip(xs, ys))
    den = sum((x - xb) ** 2 for x in xs)
    return math.exp(num / den)


def shape_report(label, table, ns, k, L, moments=None, theta_pred=None,
                 theta_bound=0.95):
    """Fit p_l(n) = n m_l + gamma_l and report the residual and its decay rate.

    Run at 50 digits so that a residual which is exactly zero -- the rank-one case of
    `eq:exact-powers` -- is not confused with float noise.
    """
    mp.mp.dps = 50
    print(f"\n{label}")
    n1, n2 = ns[-2], ns[-1]

    def mpq(x):
        return mp.mpf(x.numerator) / mp.mpf(x.denominator)

    exact_all, ratios_all = True, []
    for l in range(1, L + 1):
        m_fit = (mpq(table[n2][l]) - mpq(table[n1][l])) / (n2 - n1)
        gap = 0.0
        if moments is None:
            m_ref = m_fit
        else:
            m_ref = mp.mpf(str(sp.N(moments[l], 45)))
            # The two-point slope still carries the O(theta^n) correction, so the agreement
            # with the branch route is limited by theta^{n2}, not by precision.
            assert abs(m_fit - m_ref) < mp.mpf("2e-3"), (
                f"l={l}: fitted slope {m_fit} vs branch-route {m_ref}")
            gap = float(abs(m_fit - m_ref))
        g_ref = mpq(table[n2][l]) - n2 * m_ref
        res = [mpq(table[n][l]) - n * m_ref - g_ref for n in ns]
        scale = mp.mpf("1e-30") if moments is None else mp.mpf("1e-30")
        exact = max(abs(r) for r in res) < scale
        exact_all = exact_all and exact
        nz = [(n, abs(r)) for n, r in zip(ns, res) if abs(r) > scale]
        rate = envelope_rate(nz)
        norm = mpq(table[n2][l]) / (n2 - k)
        print(f"  l={l}: m={mp.nstr(m_ref, 12):>16}  gamma={mp.nstr(g_ref, 12):>16}  "
              f"|res| {float(abs(res[0])):.2e} -> {float(abs(res[-1])):.2e}  "
              f"rate~{rate:.4f}  |m_fit-m_branch|={gap:.1e}  "
              f"p_l/(n-k) at n={n2}: {mp.nstr(norm, 12)}")
        assert abs(norm - m_ref) < mp.mpf("0.5"), f"l={l}: normalized {norm} far from {m_ref}"
        if not exact:
            assert abs(res[-1]) < abs(res[0]) / 2, (
                f"l={l}: residual not decaying: {res[0]} -> {res[-1]}")
            ratios_all.append(rate)
    if exact_all:
        print("  residual identically zero: `eq:exact-powers` holds exactly at this rank")
        return
    obs = max(ratios_all)
    print(f"  observed geometric rate (max over l): {obs:.6f}")
    assert obs < theta_bound, f"rate {obs} not below {theta_bound}"
    if theta_pred is not None:
        print(f"  predicted rate |chi_(k-1)(0)/chi_k(0)| = {theta_pred:.6f}")
        # The predicted rate is the n -> infinity limit; at finite n the optimal Cauchy radius
        # is still shrinking, which biases a fitted envelope upward.  Bracket rather than match.
        assert 0.7 * theta_pred < obs < 1.4 * theta_pred, (
            f"observed rate {obs} outside [0.7, 1.4] x predicted {theta_pred}")
    else:
        print("  branch competitor absent or degenerate: the rate is measured, not predicted")


def check_normalized_converges(table, ns, k, L, moments):
    """The statement `thm:riesz` needs: p_l(n)/(n-k) -> m_l^{(k)}."""
    for l in range(1, L + 1):
        m = float(sp.N(moments[l], 30)) if not isinstance(moments[l], float) else moments[l]
        errs = [abs(float(table[n][l]) / (n - k) - m) for n in ns]
        assert errs[-1] <= errs[0], f"l={l}: normalized power sum not approaching m_l"
        assert errs[-1] < 3.0 / ns[-1], (
            f"l={l}: |p_l/(n-k) - m_l| = {errs[-1]:.3e} at n={ns[-1]}, not O(1/n)")


def main():
    L = 4

    print("=" * 78)
    print("Plancherel symbol D(z) = e^z: nonrational, a = b = 0, every rank survives")
    print("=" * 78)
    d = plancherel_d(70)
    check_identities(d, [(4, 1), (5, 3), (6, 3), (7, 5)])
    check_roots_in_unit_interval(d, [(8, 1), (9, 3), (11, 5)])

    for k, ns, theta in [
        (1, list(range(6, 31)), None),
        (3, list(range(8, 33)), 0.5),
        (5, list(range(12, 33)), 2.0 / 3.0),
    ]:
        mom = plancherel_moments(k, L)
        table = measure(d, k, ns, L)
        shape_report(f"D(z) = e^z, rank k = {k}", table, ns, k, L, moments=mom,
                     theta_pred=theta, theta_bound=0.80)
        check_normalized_converges(table, ns, k, L, mom)
        print(f"  exact moments from the branch product: "
              f"{[sp.nsimplify(mom[l]) for l in range(1, L + 1)]}")

    print()
    print("=" * 78)
    print("Rational symbol, a = b = 6, R = 6: odd k < R")
    print("=" * 78)
    alphas = [Fr(i, 6) for i in range(1, 7)]
    betas = [Fr(j, 7) for j in range(1, 7)]
    dR = sym_d(70, Fr(0), alphas, betas)
    check_identities(dR, [(4, 1), (6, 3), (8, 5)])
    check_roots_in_unit_interval(dR, [(8, 3), (11, 5)])
    mods = branch_moduli_at_zero(0, [float(a) for a in alphas], [float(b) for b in betas], 8)
    print(f"  |chi_nu(0)| ascending: {[float(m) for m in mods]}")
    for k, ns in [(3, list(range(8, 31))), (5, list(range(12, 31)))]:
        # The subdominant contribution is the nearest branch competing with the k-th, so the
        # prediction needs a branch strictly beyond the ones the product already takes.  At
        # k = 5 = R - 1 every finite branch is inside the product and there is no competitor;
        # the residual still decays geometrically, but no branch ratio names its rate.
        theta = float(mods[k - 2] / mods[k - 1]) if len(mods) > k else None
        mom = rational_branch_moments([float(a) for a in alphas],
                                      [float(b) for b in betas], k, L)
        table = measure(dR, k, ns, L)
        shape_report(f"rational a=b=6, rank k = {k}", table, ns, k, L, moments=mom,
                     theta_pred=theta, theta_bound=0.99)
        check_normalized_converges(table, ns, k, L, mom)

    print()
    print("=" * 78)
    print("Nonrational two-sided symbol D(z) = e^{z/2}(1+z)/(1-z/2)")
    print("=" * 78)
    dE = sym_d(70, Fr(1, 2), [Fr(1)], [Fr(1, 2)])
    check_identities(dE, [(4, 1), (6, 3)])
    check_roots_in_unit_interval(dE, [(8, 3), (11, 5)])
    for k, ns in [(3, list(range(8, 31))), (5, list(range(12, 31)))]:
        table = measure(dE, k, ns, L)
        shape_report(f"e^(z/2)(1+z)/(1-z/2), rank k = {k}", table, ns, k, L,
                     moments=None, theta_pred=None, theta_bound=0.99)

    print()
    print("ALL PASS")


if __name__ == "__main__":
    main()
