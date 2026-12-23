r"""Paper sections 3 (Classification), 8 (Terminal hook rank), 9 (Generic
bi-infinite bands) and Appendix B -- thm:classification(3), thm:terminal-rank,
prop:app-L1-rational, thm:principal-pair.

Whether the second no-rank-(k+2) case in thm:principal-pair's parenthetical
collides with thm:classification(3)'s four-way split of the terminal rank.

thm:classification(3) splits k = R into four cases: the spectrum collapses to
0 if a > b, to 1 if b > a, to one interior point if a = b with R odd, and has
no nonstructural zero in [0,1] if a = b with R even.  The parenthetical in
thm:principal-pair names a = b = R = k+2 with the degree-drop parameter p_* of
prop:app-L1-rational interior, where deg H_{p_*} = R-1 = k+1 and t_{k+2} does
not exist.  Both invoke the balanced odd-R mechanism, so they are checked
against each other here.

Asserted:

  (A) DISJOINT IN THE RANK.  thm:principal-pair's hypotheses a >= k+1 and
      b >= k+1 force R = max(a,b) >= k+1 > k, so the theorem never applies at
      the terminal rank k = R and its parenthetical cannot reach any of the
      four cases.  Both configurations the parenthetical names, R = k+1 and
      a = b = R = k+2, carry k < R.  Conversely, at k = R the hypotheses fail.

  (A2) THE CASE ENUMERATION IS EXHAUSTIVE.  Under those hypotheses R = k+1
      forces a = b = R with R even; R = k+2 with a = b gives R odd, the one
      configuration with an interior drop; and R >= k+3 leaves R-1 >= k+2
      finite roots even at a drop, so t_{k+2} survives.  No other
      configuration in scope can lose it.

  (B) THE SAME R.  R = max(a,b) is the degree of H_p = (1-p)C + pA on the
      rational strata, and it is that same R whose leading coefficient
      ell(p) = [t^R] H_p carries the drop parameter in prop:app-L1-rational,
      the terminal factor in eq:terminal-general, and the case split in
      thm:classification(3).  Checked against the expanded polynomial, and
      against the two wrong readings a+b and a*b.

  (C) THE SAME POINT.  ell is rank-free, so for a = b = R with R odd the
      interior degree-drop parameter of prop:app-L1-rational at any odd
      k < R and the collapse point of eq:balanced-collapse at k = R are one
      number, p_* = B_*/(A_* + B_*).  Verified exactly, and by two
      independent routes at k = R: the closed form eq:terminal-general and the
      staircase determinant eq:candD built from the coefficients of D.

  (D) COEXISTENCE IS CONSISTENT.  At the paper's smallest instance k = 1,
      alpha = beta = (1,2,3), a = b = R = 3, the shared point p_* = 1/2 lies
      strictly inside the band [p_{1,-}, p_{1,+}] of eq:sigma-band -- indeed at
      its midpoint, the symbol being self-dual.  There the rank-1/rank-2 pair
      is a nonreal conjugate pair, equimodular and finite, while t_3 = t_{k+2}
      has escaped.  Nothing in eq:packet-gaps or eq:sigma-band is violated:
      only the first k+1 = 2 level roots are claimed finite.

  (E) THE FOUR CASES.  Each of thm:classification(3)'s four terminal outcomes
      is confirmed on witnesses from the staircase determinant itself, the
      fourth included -- the a = b, R even case with no nonstructural zero in
      [0,1].

Exact rational arithmetic throughout; the band endpoints of (D) are located
with mpmath at 60 digits.
"""

import sympy as sp
import mpmath as mp

mp.mp.dps = 60

t, p = sp.symbols("t p")


# --------------------------------------------------------------------------
# Symbol machinery: eq:rational-f, eq:Hp, eq:candD, eq:terminal-resultant.
# --------------------------------------------------------------------------

def A_poly(alphas):
    return sp.expand(sp.prod([1 - a * t for a in alphas]))


def C_poly(betas):
    return sp.expand(sp.prod([1 + b * t for b in betas]))


def H_poly(alphas, betas, pval):
    """H_p = (1-p) C + p A of eq:Hp, at a given parameter value."""
    return sp.expand((1 - pval) * C_poly(betas) + pval * A_poly(alphas))


def ell(alphas, betas):
    """ell(p) = [t^R] H_p of thm:terminal-rank, R = max(a,b)."""
    R = max(len(alphas), len(betas))
    A_R = sp.Poly(A_poly(alphas), t).coeff_monomial(t**R)
    C_R = sp.Poly(C_poly(betas), t).coeff_monomial(t**R)
    return sp.expand((1 - p) * C_R + p * A_R)


def D_coeffs(alphas, betas, N):
    """d_0..d_N of D, where f(t) = D(-t) = A(t)/C(t).

    D(x) = prod(1 + alpha_i x) / prod(1 - beta_j x), by exact series division.
    """
    num = [sp.Integer(1)]
    for a in alphas:
        num = _mul(num, [sp.Integer(1), sp.sympify(a)], N)
    den = [sp.Integer(1)]
    for b in betas:
        den = _mul(den, [sp.Integer(1), -sp.sympify(b)], N)
    num += [sp.Integer(0)] * (N + 1 - len(num))
    den += [sp.Integer(0)] * (N + 1 - len(den))
    d = [sp.Integer(0)] * (N + 1)
    for m in range(N + 1):
        s = num[m] - sum(den[j] * d[m - j] for j in range(1, m + 1))
        d[m] = sp.cancel(s / den[0])
    return d


def _check_D_coeffs():
    """The recursion above, against a plain series expansion of D."""
    x = sp.symbols("x")
    for alphas, betas in [([1, 2, 5], [sp.Rational(1, 2), 3, 4]),
                          ([1, 2, 3], [1, 2, 3]),
                          ([3], [1, 2])]:
        N = 8
        ref = sp.series(sp.prod([1 + sp.sympify(a) * x for a in alphas])
                        / sp.prod([1 - sp.sympify(b) * x for b in betas]),
                        x, 0, N + 1).removeO()
        refc = [sp.Poly(sp.expand(ref), x).coeff_monomial(x**m)
                for m in range(N + 1)]
        got = D_coeffs(alphas, betas, N)
        for m in range(N + 1):
            assert sp.simplify(got[m] - refc[m]) == 0, (alphas, betas, m,
                                                        got[m], refc[m])


def _mul(u, v, N):
    out = [sp.Integer(0)] * (N + 1)
    for i, ui in enumerate(u):
        if i > N:
            break
        for j, vj in enumerate(v):
            if i + j > N:
                break
            out[i + j] += ui * vj
    return out


def staircase(alphas, betas, n, k):
    """cD_{n,k}(p) = det[c_{k+j-i}]_{i,j=0}^{n-1} of eq:candD, exactly.

    Evaluated at n+1 exact rational parameters and interpolated; the
    determinant is a polynomial in p of degree at most n.
    """
    d = D_coeffs(alphas, betas, k + n)
    pts = []
    for s in range(n + 1):
        pv = sp.Rational(s + 1, n + 3)          # n+1 distinct rationals in (0,1)
        M = sp.Matrix(n, n, lambda i, j: _c(d, k + j - i, pv))
        pts.append((pv, M.det(method="berkowitz")))
    return sp.expand(sp.interpolate(pts, p))


def _c(d, m, pv):
    if m < 0:
        return sp.Integer(0)
    if m == 0:
        return sp.Integer(1)
    return pv * d[m]


def terminal_closed_form(alphas, betas, n):
    """eq:terminal-general: cD_{n,R} = K_{A,C} p^b ((-1)^R ell)^{n-b}."""
    b = len(betas)
    R = max(len(alphas), b)
    K = sp.Integer(1)
    for bj in betas:
        bj = sp.sympify(bj)
        K *= bj**R * A_poly(alphas).subs(t, -1 / bj)
    K = sp.cancel(sp.simplify(K))
    assert K > 0, (alphas, betas, K)                # eq:terminal-resultant
    return sp.expand(K * p**b * ((-1)**R * ell(alphas, betas))**(n - b))


def p_star(alphas, betas):
    """The single real zero of ell, or None when ell is constant."""
    roots = sp.solve(sp.Eq(ell(alphas, betas), 0), p)
    return roots[0] if roots else None


# ==========================================================================
# (A) Disjoint in the rank.
# ==========================================================================

def check_A_disjoint_ranks():
    hyp_cases, terminal_cases = 0, 0
    for k in range(1, 10, 2):                 # thm:principal-pair: k odd
        for a in range(1, 14):
            for b in range(1, 14):
                R = max(a, b)
                hyp = (a >= k + 1) and (b >= k + 1)
                if hyp:
                    # The hypotheses force k < R, so k = R is unreachable.
                    assert R >= k + 1, (k, a, b, R)
                    assert k < R and k != R, (k, a, b, R)
                    hyp_cases += 1
                if k == R:
                    # At the terminal rank the hypotheses fail: a >= k+1 and
                    # b >= k+1 would give max(a,b) >= k+1 > k = R.
                    assert not hyp, (k, a, b, R)
                    terminal_cases += 1
    assert hyp_cases > 0 and terminal_cases > 0

    # Both configurations the parenthetical names carry k < R.
    for k in range(1, 10, 2):
        # "Where R = k+1": with a,b >= k+1 and max(a,b) = k+1 this is a=b=k+1.
        assert k < k + 1
        # "where a = b = R = k+2".
        assert k < k + 2
        # and R = k+2 with k odd makes R odd, so the balanced odd-R mechanism
        # of prop:app-L1-rational is the one in force -- no extra hypothesis
        # on the parity of R is needed in the parenthetical.
        assert (k + 2) % 2 == 1


def check_A2_parenthetical_exhaustive():
    """The parenthetical's two configurations are the only ones in scope.

    Under thm:principal-pair's hypotheses R = k+1 forces a = b = R with R even,
    where the drop parameter is not interior and t_{k+2} is absent throughout
    (0,1); R = k+2 with a = b gives R odd and the absence at p_* alone; and
    R >= k+3 leaves R-1 >= k+2 finite roots even at a drop, so t_{k+2} always
    exists.  Nothing else can lose t_{k+2}.
    """
    for k in range(1, 10, 2):
        for a in range(k + 1, k + 8):
            for b in range(k + 1, k + 8):
                R = max(a, b)
                if R == k + 1:
                    # a,b >= k+1 with max = k+1 pins both.
                    assert a == b == R, (k, a, b)
                    assert R % 2 == 0, (k, R)        # k odd
                    # deg H_p = R = k+1 off the drop parameter, and the drop
                    # parameter is not interior (check_C, R even balanced), so
                    # t_{k+2} is absent at every p in (0,1).
                    assert R - 1 == k, (k, R)
                elif R == k + 2:
                    assert R % 2 == 1, (k, R)        # k odd
                    # only the balanced sub-case has an interior drop
                    if a == b:
                        assert a == b == R
                        assert R - 1 == k + 1, (k, R)
                    else:
                        assert min(a, b) == k + 1
                else:
                    assert R >= k + 3, (k, a, b, R)
                    assert R - 1 >= k + 2, (k, R)    # t_{k+2} survives a drop

    # The unbalanced R = k+2 sub-cases: the drop parameter is an endpoint.
    for alphas, betas in [([1, 2, 3], [2, 5]), ([2, 5], [1, 2, 3])]:
        assert max(len(alphas), len(betas)) == 3      # k = 1, R = k+2
        ps = p_star(alphas, betas)
        assert ps in (sp.Integer(0), sp.Integer(1)), (alphas, betas, ps)
        # so deg H_p = R = 3 > k+2 = 3 - ... at every interior p
        for q in [sp.Rational(1, 5), sp.Rational(1, 2), sp.Rational(4, 5)]:
            assert sp.Poly(H_poly(alphas, betas, q), t).degree() == 3


# ==========================================================================
# (B) The same R in both statements.
# ==========================================================================

def check_B_same_R():
    witnesses = [
        ([1, 2, 3], [1, 2, 3]),
        ([1, 2, 3], [sp.Rational(1, 2), 5]),
        ([2], [1, 3, 4]),
        ([1, 2, 3, 5, 7], [sp.Rational(3, 2), 2, 4, 6, 11]),
    ]
    for alphas, betas in witnesses:
        a, b = len(alphas), len(betas)
        R = max(a, b)
        # deg H_p = R off the zero set of ell, and the top coefficient is ell.
        Hgen = sp.expand((1 - p) * C_poly(betas) + p * A_poly(alphas))
        poly = sp.Poly(Hgen, t)
        assert poly.degree() == R, (alphas, betas, poly.degree(), R)
        assert sp.simplify(poly.coeff_monomial(t**R) - ell(alphas, betas)) == 0
        # The two wrong readings.
        if a + b != R:
            assert poly.degree() != a + b, (alphas, betas)
        if a * b != R:
            assert poly.degree() != a * b, (alphas, betas)
        # Same R drives the terminal factorization.
        for n in range(b + 1, b + 4):
            assert sp.simplify(staircase(alphas, betas, n, R)
                               - terminal_closed_form(alphas, betas, n)) == 0, \
                (alphas, betas, n)


# ==========================================================================
# (C) The same point: the drop parameter at k < R and the collapse point at
#     k = R are one number.
# ==========================================================================

def check_C_same_point():
    # Balanced, R odd: a = b = R, so p_* = B_*/(A_* + B_*) in (0,1).
    balanced_odd = [
        ([1, 2, 3], [1, 2, 3]),                       # the paper's instance
        ([1, 2, 5], [sp.Rational(1, 2), 3, 4]),
        ([1, 2, 3, 4, 5], [sp.Rational(2, 3), 1, 3, 5, 7]),
    ]
    for alphas, betas in balanced_odd:
        R = len(alphas)
        assert len(betas) == R and R % 2 == 1
        A_star = sp.prod(alphas)
        B_star = sp.prod(betas)
        expected = sp.Rational(1, 1) * B_star / (A_star + B_star)

        # Route 1: the zero of ell -- prop:app-L1-rational's drop parameter,
        # which is what the k < R statement uses.
        ps = p_star(alphas, betas)
        assert sp.simplify(ps - expected) == 0, (alphas, betas, ps, expected)
        assert 0 < ps < 1, (alphas, betas, ps)

        # Route 2: eq:balanced-collapse -- the k = R collapse point of
        # thm:classification(3).  Read off the staircase determinant itself.
        for n in range(R + 1, R + 4):
            det = staircase(alphas, betas, n, R)
            assert sp.simplify(det.subs(p, expected)) == 0, (alphas, betas, n)
            # p^R (structural) times an (n-R)-fold factor, all of it at p_*.
            nonstruct = sp.Poly(sp.cancel(det / p**R), p)
            assert nonstruct.degree() == n - R, (alphas, betas, n)
            lead = nonstruct.LC()
            assert sp.simplify(nonstruct.as_expr()
                               - lead * (p - expected)**(n - R)) == 0, \
                (alphas, betas, n)
            for r in sp.solve(sp.Eq(nonstruct.as_expr(), 0), p):
                assert sp.simplify(r - expected) == 0, (alphas, betas, n, r)

        # THE SAME NUMBER.  p_* is rank-free: it is the zero of ell, and ell
        # depends only on (a, b, alpha, beta), never on k.
        for k in range(1, R, 2):
            assert sp.simplify(p_star(alphas, betas) - expected) == 0, (k,)

        # At p_* the degree falls by exactly one, and only there.
        Hstar = sp.Poly(H_poly(alphas, betas, expected), t)
        assert Hstar.degree() == R - 1, (alphas, betas, Hstar.degree())
        for other in [sp.Rational(1, 7), sp.Rational(2, 7), sp.Rational(5, 7),
                      sp.Rational(6, 7)]:
            if other == expected:
                continue
            assert sp.Poly(H_poly(alphas, betas, other), t).degree() == R

        # t_{k+2} is lost exactly at k = R-2: R-1 = k+1 there, and > k+1 above.
        for k in range(1, R, 2):
            finite_roots_at_pstar = R - 1
            if k == R - 2:
                assert finite_roots_at_pstar == k + 1, (alphas, k)
            else:
                assert finite_roots_at_pstar > k + 1, (alphas, k)

    # Balanced, R even: the drop parameter is B_*/(B_* - A_*), outside (0,1),
    # so no interior point is shared and there is nothing to compare.
    for alphas, betas in [([1, 2], [1, 3]), ([1, 2], [1, 2]),
                          ([1, 2, 3, 4], [sp.Rational(1, 2), 2, 3, 6])]:
        R = len(alphas)
        assert len(betas) == R and R % 2 == 0
        A_star, B_star = sp.prod(alphas), sp.prod(betas)
        ps = p_star(alphas, betas)
        if ps is None:                       # A_* = B_*: ell is the constant B_*
            assert sp.simplify(A_star - B_star) == 0
        else:
            assert sp.simplify(ps - B_star / (B_star - A_star)) == 0
            assert not (0 < ps < 1), (alphas, betas, ps)

    # Unbalanced: the drop parameter is an endpoint, again not interior.
    for alphas, betas in [([1, 2, 3], [2, 5]), ([3], [1, 2, 4])]:
        a, b = len(alphas), len(betas)
        ps = p_star(alphas, betas)
        assert ps in (sp.Integer(0), sp.Integer(1)), (alphas, betas, ps)
        assert ps == (0 if a > b else 1), (alphas, betas, ps)


# ==========================================================================
# (D) The shared parameter sits inside the band, consistently.
# ==========================================================================

def check_D_band_contains_pstar():
    alphas = betas = [1, 2, 3]
    k, R = 1, 3
    assert R == k + 2 and R % 2 == 1
    ps = sp.Rational(1, 2)
    assert sp.simplify(p_star(alphas, betas) - ps) == 0

    # thm:principal-pair's hypotheses at this symbol.
    xs = sorted(sp.Rational(1, 1) / a for a in alphas)
    ys = sorted(sp.Rational(1, 1) / b for b in betas)
    assert len(alphas) >= k + 1 and len(betas) >= k + 1
    assert xs[k - 1] < xs[k] and ys[k - 1] < ys[k]

    # Band endpoints: eq:pkpm, p_{k,pm} = 1/(1 - f(tau_{k,pm})), with
    # tau_{1,+} the critical point of f in (x_1, x_2) and tau_{1,-} the one
    # in (-y_2, -y_1) -- lem:rank-critical-points.
    f = sp.prod([1 - a * t for a in alphas]) / sp.prod([1 + b * t for b in betas])
    fp = sp.diff(f, t)
    ff = sp.lambdify(t, f, "mpmath")
    ffp = sp.lambdify(t, fp, "mpmath")

    # Bracket each critical point in its own zero--pole gap and bisect, so
    # neither solve can wander into the other half-axis.
    def critical_point(lo, hi):
        """The unique critical point of f in a zero--pole gap.

        Bracketed by bisection so neither solve can wander into the other
        half-axis, then polished by secant.
        """
        lo, hi = mp.mpf(lo), mp.mpf(hi)
        eps = (hi - lo) / 1000
        assert ffp(lo + eps) * ffp(hi - eps) < 0, (lo, hi)
        seed = mp.findroot(ffp, (lo + eps, hi - eps), solver="bisect",
                           tol=mp.mpf(10) ** (-25))
        tau = mp.findroot(ffp, seed, solver="secant")
        assert lo < tau < hi, (lo, tau, hi)
        return tau

    tau_plus = critical_point(xs[0], xs[1])                # (x_1, x_2)
    tau_minus = critical_point(-ys[1], -ys[0])             # (-y_2, -y_1)
    assert float(xs[0]) < tau_plus < float(xs[1]), tau_plus
    assert -float(ys[1]) < tau_minus < -float(ys[0]), tau_minus
    assert ff(tau_plus) < 0 and ff(tau_minus) < 0            # negative values

    p_plus = 1 / (1 - ff(tau_plus))
    p_minus = 1 / (1 - ff(tau_minus))
    assert 0 < p_minus < p_plus < 1, (p_minus, p_plus)

    # p_* is interior to the band -- and at its midpoint, the symbol being
    # self-dual (alpha = beta).
    assert p_minus < mp.mpf(1) / 2 < p_plus, (p_minus, p_plus)
    assert abs((p_minus + p_plus) - 1) < mp.mpf(10) ** (-50), p_minus + p_plus

    # At p_* the rank-k/rank-(k+1) pair is a finite nonreal conjugate pair of
    # equal modulus, and there is no third level root.
    Hstar = sp.Poly(H_poly(alphas, betas, ps), t)
    assert sp.expand(Hstar.as_expr() - (1 + 11 * t**2)) == 0, Hstar.as_expr()
    assert Hstar.degree() == 2 == k + 1
    roots = sp.Poly(Hstar, t).all_roots()
    assert len(roots) == k + 1
    mods = sorted(abs(mp.mpmathify(complex(sp.N(r, 50)))) for r in roots)
    assert all(m > 0 for m in mods)
    assert abs(mods[0] - mods[1]) < mp.mpf(10) ** (-45)      # equimodular
    assert all(sp.im(r) != 0 for r in roots)                 # nonreal pair
    # so p_* lies in Sigma_k, consistent with eq:sigma-band; t_{k+2} = t_3 is
    # absent and eq:packet-gaps is read with |t_{k+2}| = infinity.
    assert Hstar.degree() < k + 2


# ==========================================================================
# (E) All four terminal cases of thm:classification(3).
# ==========================================================================

def check_E_four_cases():
    seen = set()

    # 1. a > b: collapse to 0.
    for alphas, betas in [([1, 2, 3], [2, 5]), ([1, 2], [3])]:
        a, b = len(alphas), len(betas)
        assert a > b
        for n in range(a + 1, a + 4):
            det = staircase(alphas, betas, n, max(a, b))
            poly = sp.Poly(det, p)
            assert poly.degree() == n, (alphas, betas, n, poly.degree())
            # cD_{n,a} = K A_*^{n-b} p^n: every zero at 0.
            assert sp.simplify(det / p**n).free_symbols == set(), (alphas, n)
            for r in sp.solve(sp.Eq(det, 0), p):
                assert r == 0, (alphas, betas, n, r)
        seen.add("a>b")

    # 2. b > a: collapse to 1 (plus the structural p^b).
    for alphas, betas in [([2, 5], [1, 2, 3]), ([3], [1, 2])]:
        a, b = len(alphas), len(betas)
        assert b > a
        for n in range(b + 1, b + 4):
            det = staircase(alphas, betas, n, max(a, b))
            nonstruct = sp.simplify(det / p**b)
            for r in sp.solve(sp.Eq(nonstruct, 0), p):
                assert r == 1, (alphas, betas, n, r)
            assert sp.Poly(nonstruct, p).degree() == n - b
        seen.add("b>a")

    # 3. a = b = R, R odd: collapse to the single interior point p_*.
    for alphas, betas in [([1, 2, 3], [1, 2, 3]), ([1, 2, 5], [sp.Rational(1, 2), 3, 4])]:
        R = len(alphas)
        assert len(betas) == R and R % 2 == 1
        ps = p_star(alphas, betas)
        assert 0 < ps < 1
        for n in range(R + 1, R + 4):
            det = staircase(alphas, betas, n, R)
            nonstruct = sp.simplify(det / p**R)
            for r in sp.solve(sp.Eq(nonstruct, 0), p):
                assert sp.simplify(r - ps) == 0, (alphas, betas, n, r)
        seen.add("a=b odd")

    # 4. a = b = R, R even: NO nonstructural zero in [0,1].  This is the case
    #    fig:classification-map's terminal leaf omits.
    for alphas, betas in [([1, 2], [1, 3]), ([1, 2], [1, 2]),
                          ([1, 2, 3, 4], [sp.Rational(1, 2), 2, 3, 6]),
                          ([3, 5], [1, 2])]:
        R = len(alphas)
        assert len(betas) == R and R % 2 == 0
        for n in range(R + 1, R + 4):
            det = staircase(alphas, betas, n, R)
            nonstruct = sp.simplify(det / p**R)
            roots = sp.solve(sp.Eq(nonstruct, 0), p)
            for r in roots:
                assert not (0 <= sp.re(sp.N(r)) <= 1) or sp.im(r) != 0, \
                    (alphas, betas, n, r)
            # the affine factor p A_* + (1-p) B_* is positive on [0,1]
            A_star, B_star = sp.prod(alphas), sp.prod(betas)
            for q in [sp.Integer(0), sp.Rational(1, 3), sp.Rational(1, 2),
                      sp.Rational(2, 3), sp.Integer(1)]:
                assert q * A_star + (1 - q) * B_star > 0, (alphas, betas, q)
        seen.add("a=b even")

    assert seen == {"a>b", "b>a", "a=b odd", "a=b even"}, seen
    assert len(seen) == 4


if __name__ == "__main__":
    _check_D_coeffs()
    print("    coefficient recursion agrees with a series expansion         OK")
    check_A_disjoint_ranks()
    print("(A) disjoint in the rank: thm:principal-pair forces k < R          OK")
    check_A2_parenthetical_exhaustive()
    print("    the parenthetical's two configurations are exhaustive          OK")
    check_B_same_R()
    print("(B) both statements use R = max(a,b), deg H_p = R                  OK")
    check_C_same_point()
    print("(C) drop parameter at k < R = collapse point at k = R = p_*        OK")
    check_D_band_contains_pstar()
    print("(D) p_* interior to [p_{k,-}, p_{k,+}], coexistence consistent     OK")
    check_E_four_cases()
    print("(E) all four terminal cases of thm:classification(3) confirmed     OK")
    print("PASS")
