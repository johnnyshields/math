r"""Paper section 5.3 (Logistic transfer operators) -- subsec:functor-logistic.

Corollary cor:fugacity-reconstruction, eq:fugacity-map,
eq:reconstructed-fugacity-polynomial, eq:reconstructed-fugacity-zeros.

Four claims, each checked by an independent route:

  (a) s(p) = -(1-p)/p is a strictly INCREASING bijection of (0,1] onto
      (-oo,0], with explicit inverse p = 1/(1-z).  s'(p) = 1/p^2 > 0, so the
      "decreasing" reading is wrong; the s(0) = -oo convention of
      eq:fugacity-map is the continuous extension at the left endpoint, and it
      makes s a bijection of [0,1] onto the compactified interval [-oo,0].
      Bimeasurability of s and s^{-1} is what makes nu_f = s_# mu_f determine
      mu_f, including any atom mu_f({0}), which lands at -oo.

  (b) s(lambda/(1+lambda)) = -1/lambda for lambda > 0, the identity the proof
      of cor:fugacity-reconstruction uses to join eq:logistic-spectrum to
      eq:reconstructed-fugacity-zeros.

  (c) For a totally nonnegative (oscillatory) K of size m = n-k and odd k, the
      zeros of the fugacity polynomial det(Id_m + zK) of
      eq:reconstructed-fugacity-polynomial are exactly the s-images of the
      zeros in p of the odd-rank pencil det(p Id_m - (1-p)K) of
      eq:operator-det.  Both root sets are obtained from principal minors and
      polyroots, sharing no code with the eigen-decomposition; a third route
      through mpmath's symmetric eigensolver corroborates -1/lambda_j.

  (d) The compactification in (a) is load-bearing: mu_f({0}) > 0 occurs.  For
      D(z) = (1+z)^a the rank-one array of eq:Qn has a root at p = 0 of exact
      multiplicity ceil(n/a) - 1 out of n - 1, so mu_f({0}) = 1/a, confirmed
      independently by lim_{w -> -oo} M_f(w) of eq:M-transform and by
      theta_0 = (k-b)/(a-b) at k = 1 of cor:atomic-compactification.  The
      balanced Moebius symbol (1+z)/(1-z) carries no such atom, so the
      phenomenon is a property of the symbol, not of every symbol.

Arbitrary precision throughout for the numerics (mpmath, 40 digits); no float
arithmetic in the verification loop.  The exact rank-one arrays of (d) are
symbolic (SymPy over the rationals), so nothing there is a tolerance.
"""
from itertools import combinations

import mpmath as mp
import sympy as sp

mp.mp.dps = 40

TOL = mp.mpf(10) ** (-25)


def s(p):
    """eq:fugacity-map on (0,1]; s(0) = -inf."""
    p = mp.mpf(p)
    if p == 0:
        return mp.mpf('-inf')
    return -(1 - p) / p


def s_inverse(z):
    """The inverse of eq:fugacity-map: p = 1/(1-z), with s^{-1}(-inf) = 0."""
    if z == mp.mpf('-inf'):
        return mp.mpf(0)
    return 1 / (1 - mp.mpf(z))


# ---------------------------------------------------------------- (a) the map

def check_map():
    grid = [mp.mpf(j) / 400 for j in range(1, 401)]  # (0,1]

    # strictly increasing, hence injective on (0,1]
    for a, b in zip(grid, grid[1:]):
        assert s(a) < s(b), (a, b, s(a), s(b))
    # the sign of the derivative, stated rather than inferred: s'(p) = 1/p^2
    for p in grid:
        d = mp.diff(lambda x: -(1 - x) / x, p)
        assert abs(d - 1 / p**2) < TOL, (p, d)
        assert d > 0, (p, d)
    print('PASS  s is strictly increasing on (0,1]; s\'(p) = 1/p^2 > 0')

    # endpoints and the compactification
    assert s(1) == 0
    assert s(mp.mpf('0.5')) == -1
    for e in range(1, 30):
        assert s(mp.mpf(10) ** (-e)) < -(mp.mpf(10) ** (e - 1))
    assert s(0) == mp.mpf('-inf')
    print('PASS  s(1) = 0, s(1/2) = -1, s(p) -> -oo as p -> 0+, s(0) := -oo')

    # onto (-oo,0], via the explicit inverse: this is the bijectivity the proof
    # of cor:fugacity-reconstruction asserts
    for p in grid:
        assert abs(s_inverse(s(p)) - p) < TOL, p
    for z in [-mp.mpf(10) ** e for e in range(-10, 11)] + [mp.mpf(0)]:
        p = s_inverse(z)
        assert 0 < p <= 1, (z, p)
        assert abs(s(p) - z) < TOL * max(1, abs(z)), (z, p)
    assert s_inverse(mp.mpf('-inf')) == 0
    assert s(s_inverse(mp.mpf('-inf'))) == mp.mpf('-inf')
    print('PASS  s: [0,1] -> [-oo,0] is a bijection; s^{-1}(z) = 1/(1-z), '
          's^{-1}(-oo) = 0')

    # the atom at 0 is carried, not lost: a two-sided inverse on the
    # compactified interval makes s_# injective on measures, so nu_f = s_# mu_f
    # separates measures that differ only in their mass at p = 0.  That such an
    # atom actually occurs for mu_f is check_atom_at_zero below.
    for m0 in [mp.mpf('0.1'), mp.mpf('0.4')]:
        mu = [(mp.mpf(0), m0), (mp.mpf('0.25'), 1 - m0)]
        nu = [(s(p), w) for p, w in mu]
        assert nu[0][0] == mp.mpf('-inf') and nu[0][1] == m0
        assert abs(s_inverse(nu[0][0]) - mp.mpf(0)) < TOL
        assert abs(s_inverse(nu[1][0]) - mp.mpf('0.25')) < TOL
    print('PASS  an atom of mu_f at p = 0 pushes to an atom of nu_f at -oo '
          'and is recovered')


# ------------------------------------------------- (b) the logistic identity

def check_logistic_identity():
    lams = ([mp.mpf(10) ** e for e in range(-12, 13)]
            + [mp.mpf(j) / 7 for j in range(1, 60)])
    for lam in lams:
        rho = lam / (1 + lam)
        assert 0 < rho < 1, (lam, rho)
        assert abs(s(rho) + 1 / lam) < TOL * max(1, 1 / lam), (lam, s(rho))
        # and back through eq:logistic-spectrum
        assert abs(s_inverse(-1 / lam) - rho) < TOL, lam
    print('PASS  s(lambda/(1+lambda)) = -1/lambda over %d values of lambda > 0'
          % len(lams))


# ------------------------------------- (c) the two polynomials on a sample K

def principal_minor_sums(K):
    """E_r(K) = sum of the principal r x r minors, r = 0..m.

    det(Id + zK) = sum_r E_r(K) z^r, and det(a Id + b K) = sum_r a^{m-r} b^r
    E_r(K).  Computed from minors, so this route never forms the spectrum.
    """
    m = K.rows
    E = [mp.mpf(1)]
    for r in range(1, m + 1):
        tot = mp.mpf(0)
        for idx in combinations(range(m), r):
            sub = mp.matrix(r, r)
            for i, ii in enumerate(idx):
                for j, jj in enumerate(idx):
                    sub[i, j] = K[ii, jj]
            tot += mp.det(sub)
        E.append(tot)
    return E


def poly_mul(a, b):
    """Ascending-order coefficient lists."""
    out = [mp.mpf(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            out[i + j] += ai * bj
    return out


def fugacity_poly_coeffs(E):
    """eq:reconstructed-fugacity-polynomial: det(Id_m + zK), ascending in z."""
    return list(E)


def odd_pencil_coeffs(E):
    """eq:operator-det at odd k: det(p Id_m - (1-p)K), ascending in p.

    = sum_r p^{m-r} (-(1-p))^r E_r  =  sum_r (-1)^r E_r p^{m-r} (1-p)^r.
    """
    m = len(E) - 1
    total = [mp.mpf(0)] * (m + 1)
    for r, Er in enumerate(E):
        term = [mp.mpf(0)] * (m - r) + [mp.mpf(1)]          # p^{m-r}
        for _ in range(r):
            term = poly_mul(term, [mp.mpf(1), mp.mpf(-1)])  # (1-p)
        sign = mp.mpf(-1) ** r
        for i, c in enumerate(term):
            total[i] += sign * Er * c
    return total


def roots_ascending(coeffs, degree):
    """Roots of an ascending-order coefficient list, degree asserted."""
    desc = list(reversed(coeffs))
    assert len(desc) == degree + 1, (len(desc), degree)
    assert abs(desc[0]) > TOL, desc[0]
    roots = mp.polyroots(desc, maxsteps=200, extraprec=400)
    assert len(roots) == degree, (len(roots), degree)
    return roots


def filled(m, entry):
    """mp.matrix(m, m, callable) silently returns zeros; fill entrywise."""
    K = mp.matrix(m, m)
    for i in range(m):
        for j in range(m):
            K[i, j] = entry(i, j)
    assert any(K[i, j] != 0 for i in range(m) for j in range(m))
    return K


def cauchy_tn(m):
    """Cauchy matrix 1/(x_i+y_j), x,y increasing positive: totally positive."""
    x = [mp.mpf(1) + mp.mpf(i) / 3 for i in range(m)]
    y = [mp.mpf(2) + mp.mpf(j) / 5 for j in range(m)]
    return filled(m, lambda i, j: 1 / (x[i] + y[j]))


def min_tn(m):
    """K_ij = min(i+1,j+1): the single-pair matrix, totally nonnegative."""
    return filled(m, lambda i, j: mp.mpf(min(i, j) + 1))


def jacobi_osc(m):
    """Tridiagonal with positive diagonal and off-diagonal: oscillatory."""
    K = mp.matrix(m, m)
    for i in range(m):
        K[i, i] = mp.mpf(3) + mp.mpf(i) / 4
        if i + 1 < m:
            K[i, i + 1] = K[i + 1, i] = mp.mpf(1) + mp.mpf(i) / 8
    return K


def check_sample(name, K):
    m = K.rows
    E = principal_minor_sums(K)

    # route 1: the two polynomials, from principal minors
    z_roots = sorted(mp.re(r) for r in roots_ascending(fugacity_poly_coeffs(E), m))
    p_roots = sorted(mp.re(r) for r in roots_ascending(odd_pencil_coeffs(E), m))

    # the pencil zeros are the rank-k array rho_{n,j}^{(k)}: all in (0,1)
    for p in p_roots:
        assert 0 < p < 1, (name, p)

    # eq:reconstructed-fugacity-zeros: s(rho) are the fugacity zeros, negative
    s_of_p = sorted(s(p) for p in p_roots)
    for a, b in zip(s_of_p, z_roots):
        assert b < 0, (name, b)
        assert abs(a - b) < TOL * max(1, abs(b)), (name, a, b)

    # route 2: independently, through the eigensolver.  mp.eig handles the
    # nonsymmetric samples too; a totally positive K has m distinct positive
    # eigenvalues, so the imaginary parts must vanish.
    ev = mp.eig(mp.matrix(K), left=False, right=False)
    for e in ev:
        assert abs(mp.im(e)) < TOL * max(1, abs(e)), (name, e)
    lam = sorted(mp.re(e) for e in ev)
    for l in lam:
        assert l > 0, (name, l)
    from_lam = sorted(-1 / l for l in lam)
    for a, b in zip(from_lam, z_roots):
        assert abs(a - b) < TOL * max(1, abs(b)), (name, a, b)
    # and eq:logistic-spectrum itself on this sample
    for a, b in zip(sorted(l / (1 + l) for l in lam), p_roots):
        assert abs(a - b) < TOL, (name, a, b)

    print('PASS  %-22s m=%d  zeros of det(Id+zK) = s(rho_j) = -1/lambda_j '
          '(3 routes agree)' % (name, m))


def check_samples():
    for m in (2, 3, 4, 5):
        check_sample('Cauchy', cauchy_tn(m))
        check_sample('min(i,j)', min_tn(m))
        check_sample('Jacobi tridiagonal', jacobi_osc(m))


# --------------------------------- scope: the sign claim is load-bearing

def check_negativity_is_conditional():
    """eq:reconstructed-fugacity-zeros asserts the zeros are < 0.

    That sign is exactly eq:logistic-spectrum's hypothesis lambda_j > 0.  A
    nonsingular K with a negative eigenvalue still makes det(Id + zK) well
    defined, but a zero moves to the positive axis and the corresponding pencil
    zero leaves [0,1] -- so the hypothesis is load-bearing, not ornamental.
    """
    K = mp.matrix([[mp.mpf(2), mp.mpf(0)], [mp.mpf(0), mp.mpf(-3)]])
    E = principal_minor_sums(K)
    z_roots = sorted(mp.re(r) for r in roots_ascending(fugacity_poly_coeffs(E), 2))
    p_roots = sorted(mp.re(r) for r in roots_ascending(odd_pencil_coeffs(E), 2))
    assert any(z > 0 for z in z_roots), z_roots
    assert any(not (0 < p < 1) for p in p_roots), p_roots
    # the identity s(rho) = -1/lambda survives; only the sign claim fails
    for a, b in zip(sorted(s(p) for p in p_roots), z_roots):
        assert abs(a - b) < TOL * max(1, abs(b)), (a, b)
    print('PASS  with a negative eigenvalue the identity persists but the '
          'sign claim fails: lambda_j > 0 is load-bearing')


# ------------------- (d) mu_f can charge {0}: the compactification is needed

_p, _t, _w = sp.symbols('p t w')


def rank_one_arrays(a, N):
    r"""B_0..B_N of eq:candD at rank one, for D(z) = (1+z)^a, exact in p.

    eq:fAC with gamma = 0 and a alphas equal to 1 gives A(t) = (1-t)^a and
    C(t) = 1, so eq:Hp reads H_p(t) = (1-p) + p(1-t)^a and F_p = 1/H_p.  The
    B_n are its Taylor coefficients, so F_p H_p = 1 is the recurrence used.
    """
    H = sp.Poly(sp.expand((1 - _p) + _p * (1 - _t) ** a), _t)
    h = [H.coeff_monomial(_t ** i) for i in range(a + 1)]
    assert h[0] == 1, h[0]                       # the p-dependence cancels
    B = [sp.Integer(1)]
    for n in range(1, N + 1):
        acc = sp.Integer(0)
        for i in range(1, min(n, a) + 1):
            acc -= h[i] * B[n - i]
        B.append(sp.expand(acc))
    return B


def normalized_array(a, n, B):
    """eq:Qn: Q_n = B_n/(p d_1^n) with d_1 = a; monic of degree n-1."""
    Q = sp.Poly(sp.cancel(B[n] / (_p * sp.Integer(a) ** n)), _p)
    assert Q.degree() == n - 1, (a, n, Q.degree())
    assert Q.LC() == 1, (a, n, Q.LC())
    return Q


def zero_multiplicity(Q):
    for i, c in enumerate(Q.all_coeffs()[::-1]):     # ascending
        if c != 0:
            return i
    raise AssertionError('zero polynomial')


def series_coeffs(expr, var, L):
    ps = sp.Poly(sp.expand(sp.series(expr, var, 0, L + 1).removeO()), var)
    return [ps.coeff_monomial(var ** i) for i in range(L + 1)]


def check_arrays_are_the_papers(a, N=12, L=6):
    r"""eq:exact-powers ties the B_n above to thm:power-sums.

    sum_j rho_{n,j}^l = n m_l + gamma_l for 1 <= l <= n, with m_l of
    eq:moments and gamma_l of eq:corrections.  Power sums come from
    log R_n(w), R_n(w) = w^{n-1} Q_n(1/w), never from root-finding.
    """
    B = rank_one_arrays(a, N)
    f = (1 - _t) ** a
    m = [None] + [series_coeffs((_t / (1 - f)) ** l, _t, l)[l]
                  for l in range(1, L + 1)]
    chi = 1 - (1 - _w) ** sp.Rational(1, a)
    assert sp.simplify(1 - (1 - chi) ** a - _w) == 0, a      # chi inverts h
    M = sp.simplify(_w * sp.diff(chi, _w) / chi)             # eq:M-transform
    gc = series_coeffs(sp.log(M), _w, L)
    gam = [None] + [-l * gc[l] for l in range(1, L + 1)]
    for n in range(L, N + 1):
        Q = sp.cancel(B[n] / (_p * sp.Integer(a) ** n))
        R = sp.expand(sp.cancel(_w ** (n - 1) * Q.subs(_p, 1 / _w)))
        assert sp.Poly(R, _w).eval(0) == 1, (a, n)
        c = series_coeffs(sp.log(R), _w, L)
        for l in range(1, L + 1):
            assert sp.simplify(-l * c[l] - (n * m[l] + gam[l])) == 0, (a, n, l)
    return M


def check_atom_at_zero():
    N, n_sym = 25, sp.Symbol('n', positive=True)
    for a in (2, 3, 4, 5):
        M = check_arrays_are_the_papers(a)

        # route 1: exact multiplicity of the root at p = 0 in eq:Qn, and the
        # mass it leaves in the limit of the empirical measures of thm:power-sums
        B = rank_one_arrays(a, N)
        for n in range(1, N + 1):
            mult = zero_multiplicity(normalized_array(a, n, B))
            assert mult == -(-n // a) - 1, (a, n, mult)      # ceil(n/a) - 1
        for n in range(2, N + 1):                            # rate, not just limit
            mass = sp.Rational(-(-n // a) - 1, n - 1)
            assert abs(mass - sp.Rational(1, a)) < sp.Rational(2, n - 1), (a, n)
        route1 = sp.limit((sp.ceiling(n_sym / a) - 1) / (n_sym - 1), n_sym, sp.oo)

        # route 2: the atom read off eq:M-transform, mu_f({0}) = M_f(-oo)
        assert sp.limit(M, _w, 0) == 1, a                    # total mass one
        route2 = sp.limit(M, _w, -sp.oo)

        # route 3: cor:atomic-compactification, theta_0 = (k-b)/(a-b) at k=1,
        # b=0, which is where the paper itself predicts the atom
        route3 = sp.Rational(1 - 0, a - 0)

        assert sp.simplify(route1 - route2) == 0, (a, route1, route2)
        assert sp.simplify(route2 - route3) == 0, (a, route2, route3)
        assert route3 > 0, (a, route3)
        print('PASS  D=(1+z)^%d: mu_f({0}) = %s by 3 routes '
              '(array multiplicity, M_f(-oo), theta_0)' % (a, route3))

    # contrast: the balanced Moebius symbol carries no atom at 0, so the
    # compactification is needed for some symbols, not forced by all of them
    chi = _w / (2 - _w)
    assert sp.simplify(1 - (1 - chi) / (1 + chi) - _w) == 0
    M = sp.simplify(_w * sp.diff(chi, _w) / chi)
    assert sp.limit(M, _w, 0) == 1
    assert sp.limit(M, _w, -sp.oo) == 0
    print('PASS  D=(1+z)/(1-z): mu_f = delta_{1/2}, mu_f({0}) = 0')

    print('PASS  mu_f({0}) > 0 occurs, so s(0) := -oo and the compactified '
          'target of eq:fugacity-map are load-bearing')


if __name__ == '__main__':
    check_map()
    check_logistic_identity()
    check_samples()
    check_negativity_is_conditional()
    check_atom_at_zero()
    print('ALL PASS  cor:fugacity-reconstruction')
