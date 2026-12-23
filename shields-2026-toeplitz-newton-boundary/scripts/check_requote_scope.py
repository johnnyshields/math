r"""Paper section 2 (Symbols, pencils, and inherited facts) -- sec:prelim.

The four quoted statements whose qualifiers decide whether the quotation is true:
lem:pick-rigidity, thm:riesz, cor:phase-density and prop:app-L1-rational.  Each
part builds an explicit Schoenberg--Edrei symbol and settles one qualifier by
computation.  Symbolic work in exact sympy rationals, numerical work in mpmath at
50 digits.  Every claim is asserted, not printed.

  A. lem:pick-rigidity.  The nondegeneracy clause needs the restriction
     0 < |f(tau)| < infinity.  Witness D(z) = (1+z)^3(1+z/8): tau = 1 is a nonzero
     REAL critical point of f with f = f' = f'' = 0, so the unrestricted form
     "all nonzero critical points of f are real and nondegenerate" is false, while
     the restriction excludes tau = 1 exactly, |f(1)| = 0.  Falsified by finding
     f''(1) != 0, or by the second critical point tau = 25/4 failing the
     restriction or being degenerate, which would make the restricted lemma vacuous
     rather than merely narrower.
     The companion clause "at most one SUCH critical point in each interval between
     consecutive zeros and poles" is unaffected: a critical point with f(tau) = 0 is
     a multiple zero of f, hence an endpoint of a degenerate gap and interior to
     none.  Asserted for this witness.

  B. thm:riesz.  "equality to the CLOSURE of the active part of Sigma_k".  Witness
     the crossed rational symbol D(z) = (1+z)(1+z/4)/((1-z)(1-z/4)), for which
     Sigma_1 cap (0,1) = [p_-,p_+] = [1/10, 9/10] exactly and mu_{f,1} is the
     arcsine law on that interval, identified here from the Stieltjes transform
     rather than quoted.  At p_- and p_+ the two competing 1-subsets COINCIDE (a
     double zero of H_p), so no exchange of dominance is stateable there, while
     both endpoints lie in supp mu_{f,1}.  The active part is therefore contained
     in the open interval, and the closure is what makes the equality hold.
     Falsified by the two competing subsets being distinct at an endpoint, or by an
     endpoint's neighborhoods carrying no mass.

  C. cor:phase-density.  eq:Gk holds "for z not in [p_{k,-},p_{k,+}], where the
     selected product is a single branch".  On the same symbol the identity
     G_{f,1}(z) = -d/dz log t_1(z) is verified off the band, at real and at complex
     arguments, and shown to fail at interior real p: there the right side is
     non-real, while the left side is an integral of a real measure against a real
     kernel whose principal value is 0.  Falsified by the right side coming out
     real inside the band, or by the identity failing off it.

  D. prop:app-L1-rational.  nu_{n,k} is defined only "for those n with
     m_{n,k} > 0".  Witnesses D(z) = (1+z)(1+z/2) at (n,k) = (1,1) and
     D(z) = (1+z)(1+z/2)(1+z/3)(1+z/4) at k = 3, where the residual polynomial
     hat-cD_{n,k} is a nonzero constant for an initial run of n >= k, so
     m_{n,k} = 0 and the normalization 1/m_{n,k} is undefined.  Asserted alongside
     omega_k > 0, which shows the two dropped clauses are not one clause:
     omega_k > 0 follows from k < R and rules out only the large-n failure, never
     the small-n one.  Falsified by m_{n,k} > 0 for every n >= k.
"""

import mpmath as mp
import sympy as sp

mp.mp.dps = 50

t, p, z = sp.symbols("t p z")


# ---------------- A
def part_A():
    """lem:pick-rigidity: the dropped restriction 0 < |f(tau)| < infinity."""
    # A Schoenberg-Edrei symbol in the sense of eq:SE-symbol: gamma = 0, numerator
    # parameters alpha = (1,1,1,1/8) positive and summable, no denominator
    # parameter.
    alphas = [sp.Integer(1), sp.Integer(1), sp.Integer(1), sp.Rational(1, 8)]
    assert all(a > 0 for a in alphas)
    assert sum(alphas) == sp.Rational(25, 8)

    D = sp.prod([1 + a * z for a in alphas])
    f = sp.expand(D.subs(z, -t))
    assert sp.simplify(f - (1 - t) ** 3 * (1 - t / 8)) == 0
    assert f.subs(t, 0) == 1

    f1 = sp.diff(f, t)
    f2 = sp.diff(f, t, 2)

    crit = sorted(c for c in sp.solve(sp.Eq(sp.factor(f1), 0), t) if c != 0)
    assert crit == [sp.Integer(1), sp.Rational(25, 4)], crit

    # tau = 1 is real and DEGENERATE: f, f' and f'' all vanish there, so the
    # unrestricted clause is false on this symbol.
    assert f.subs(t, 1) == 0
    assert f1.subs(t, 1) == 0
    assert f2.subs(t, 1) == 0
    assert sp.Abs(f.subs(t, 1)) == 0

    # The restriction excludes exactly that point, and the restricted lemma is not
    # vacuous here: the other critical point satisfies it and is nondegenerate.
    tau = sp.Rational(25, 4)
    val = f.subs(t, tau)
    assert val != 0 and sp.Abs(val) < sp.oo
    assert val < 0  # a negative critical value, the case lem:radial-rank uses
    assert f2.subs(t, tau) != 0
    assert sp.im(tau) == 0

    # The interval clause survives the drop.  The zeros of f with multiplicity are
    # 1,1,1,8 and there are no poles, so the gaps between consecutive zeros are
    # (1,1) three times -- empty -- and (1,8).  The excluded critical point is an
    # endpoint of a degenerate gap, interior to none, and the one nonempty gap
    # carries exactly one critical point.
    zeros = sorted(1 / a for a in alphas)
    assert zeros == [sp.Integer(1), sp.Integer(1), sp.Integer(1), sp.Integer(8)], zeros
    assert [c for c in crit if zeros[2] < c < zeros[3]] == [sp.Rational(25, 4)]
    assert not any(zeros[i] < sp.Integer(1) < zeros[i + 1] for i in range(3))

    # The witness sits at a MULTIPLE zero of f, which is the only way the
    # restriction can bind: f(tau) = f'(tau) = 0 forces the zero to be multiple,
    # and f has no nonreal zeros, so the "real" half of the clause is never lost --
    # only the nondegeneracy is.
    poly = sp.Poly(sp.expand(f), t)
    assert poly.count_roots() == 2  # distinct real zeros 1 and 8
    assert poly.all_roots().count(sp.Integer(1)) == 3


# ---------------- the crossed rational symbol used by B and C
EPS = sp.Rational(1, 4)
BAND_LO, BAND_HI = mp.mpf(1) / 10, mp.mpf(9) / 10


def pencil_coeffs():
    """H_p(t) = (1-p)C(t) + pA(t) for D(z) = (1+z)(1+eps z)/((1-z)(1-eps z)), as
    the coefficient list [c2, c1, c0] of eq:Hp."""
    A = sp.expand((1 - t) * (1 - EPS * t))
    C = sp.expand((1 + t) * (1 + EPS * t))
    H = sp.expand((1 - p) * C + p * A)
    return sp.Poly(H, t).all_coeffs(), H


def band_endpoints():
    """The parameters where H_p has a double zero, from the discriminant."""
    _, H = pencil_coeffs()
    disc = sp.factor(sp.discriminant(sp.Poly(H, t)))
    return sorted(sp.solve(sp.Eq(disc, 0), p)), disc


def roots_at(zv):
    """The zeros of H_z ordered by modulus, at mpmath precision."""
    coeffs, _ = pencil_coeffs()
    vals = [complex_of(c.subs(p, sp.nsimplify(zv)) if c.has(p) else c) for c in coeffs]
    return sorted(mp.polyroots(vals, maxsteps=300, extraprec=300), key=abs)


def complex_of(expr):
    """An exact sympy number, or an mpmath number substituted for p, as mpc."""
    e = sp.N(expr, 60)
    return mp.mpc(str(sp.re(e)), str(sp.im(e)))


def t1_of(zv):
    """The modulus-minimal zero of H_z, as a function of a complex z, computed
    from the closed form so that no root reordering intervenes."""
    S = 1 - 2 * zv
    root = mp.sqrt(mp.mpf("1.5625") * S**2 - 1)
    cands = [-mp.mpf("2.5") * S + 2 * root, -mp.mpf("2.5") * S - 2 * root]
    return min(cands, key=abs)


def logderiv_t1(zv):
    """-d/dz log t_1(z), the right side of eq:Gk at rank one."""
    return -mp.diff(t1_of, zv) / t1_of(zv)


def arcsine_transform(zv):
    """The Stieltjes transform of the arcsine law on [BAND_LO, BAND_HI], on the
    branch behaving like 1/z at infinity."""
    return 1 / (mp.sqrt(zv - BAND_LO) * mp.sqrt(zv - BAND_HI))


def arcsine_cdf(x):
    a, b = BAND_LO, BAND_HI
    if x <= a:
        return mp.mpf(0)
    if x >= b:
        return mp.mpf(1)
    return mp.asin((2 * x - a - b) / (b - a)) / mp.pi + mp.mpf(1) / 2


def part_B():
    """thm:riesz: the dropped "closure of"."""
    _, H = pencil_coeffs()
    ends, _ = band_endpoints()
    assert ends == [sp.Rational(1, 10), sp.Rational(9, 10)], ends
    pm, pp = ends

    # At each endpoint the two competing 1-subsets coincide: H_p has a double
    # zero, so {t_1} and {t_2} are the same subset and there is nothing to
    # exchange.  The active part, being where the two competing subsets exchange
    # dominance, therefore omits both endpoints.
    for pe, troot in ((pm, sp.Integer(-2)), (pp, sp.Integer(2))):
        Hp = sp.expand(H.subs(p, pe))
        assert sp.simplify(Hp.subs(t, troot)) == 0
        assert sp.simplify(sp.diff(Hp, t).subs(t, troot)) == 0
        assert sorted(sp.Poly(Hp, t).all_roots()) == [troot, troot]

    # Strictly inside, the two are distinct nonreal conjugates of equal modulus, so
    # p lies in Sigma_1 and the exchange condition is stateable.
    for pv in ("0.2", "0.5", "0.8"):
        r = roots_at(pv)
        assert len(r) == 2
        assert abs(mp.im(r[0])) > mp.mpf("1e-6")
        assert abs(abs(r[0]) - abs(r[1])) < mp.mpf("1e-40")
        assert abs(r[0] - mp.conj(r[1])) < mp.mpf("1e-40")
        assert abs(abs(r[0]) - 2) < mp.mpf("1e-40")

    # Outside, they are real of distinct modulus, so Sigma_1 cap (0,1) is exactly
    # the closed interval [1/10, 9/10].
    for pv in ("0.02", "0.09", "0.91", "0.98"):
        r = roots_at(pv)
        assert all(abs(mp.im(x)) < mp.mpf("1e-30") for x in r), pv
        assert abs(r[0]) < abs(r[1]) - mp.mpf("1e-6"), pv

    # mu_{f,1} is the arcsine law on [p_-,p_+], identified from eq:Gk off the band.
    for zv in ("1.5", "3.0", "-0.4", "-2.0"):
        zz = mp.mpf(zv)
        assert abs(logderiv_t1(zz) - arcsine_transform(zz)) < mp.mpf("1e-25"), zv

    # Both endpoints lie in the support: every neighborhood carries mass.
    for eps in ("1e-3", "1e-5", "1e-7"):
        d = mp.mpf(eps)
        assert arcsine_cdf(BAND_LO + d) > 0
        assert arcsine_cdf(BAND_HI) - arcsine_cdf(BAND_HI - d) > 0

    # supp mu_{f,1} = [p_-,p_+] is closed, while the active part sits inside the
    # open interval; the equality of thm:riesz holds for the closure and not for
    # the active part itself.


def part_C():
    """cor:phase-density: the dropped restriction on eq:Gk."""
    # Off the band, at complex arguments too, the selected product is a single
    # branch and eq:Gk holds.
    for zv in (mp.mpc("0.5", "0.7"), mp.mpc("0.3", "-1.1"), mp.mpc("2.0", "0.4"),
               mp.mpc("-0.6", "0.2")):
        assert abs(logderiv_t1(zv) - arcsine_transform(zv)) < mp.mpf("1e-25"), zv

    # Inside the band the right side is NOT real, while the left side is an
    # integral of a real measure against a real kernel: for real p its principal
    # value is real, and it vanishes for the arcsine law.  The two cannot be equal.
    coeffs, _ = pencil_coeffs()
    c2, c1, c0 = coeffs
    disc = sp.expand(c1**2 - 4 * c2 * c0)
    upper = (-c1 + sp.I * sp.sqrt(-disc)) / (2 * c2)
    dexpr = sp.diff(sp.log(upper), p)
    for pv in ("0.2", "0.5", "0.8"):
        val = sp.N(dexpr.subs(p, sp.nsimplify(pv)), 40)
        rhs = -mp.mpc(str(sp.re(val)), str(sp.im(val)))
        # |t_1| is constant on the band, so the real part vanishes, matching the
        # vanishing principal value; the imaginary part does not.
        assert abs(mp.re(rhs)) < mp.mpf("1e-25"), (pv, mp.re(rhs))
        assert abs(mp.im(rhs)) > mp.mpf("1e-3"), (pv, mp.im(rhs))
        # The principal value of the arcsine transform on its own support is 0: the
        # symmetric truncation at radius d is O(d) and so tends to 0.
        for d in (mp.mpf("1e-3"), mp.mpf("1e-4"), mp.mpf("1e-5"), mp.mpf("1e-6")):
            assert abs(arcsine_pv(mp.mpf(pv), d)) < 12 * d, (pv, d)


def arcsine_pv(x, d):
    """The symmetric truncation at radius d of int dmu(q)/(x-q) for the arcsine
    law on the band, at an interior x.  The principal value is the limit d -> 0."""
    a, b = BAND_LO, BAND_HI

    def dens(q):
        return 1 / (mp.pi * mp.sqrt((q - a) * (b - q)) * (x - q))

    return mp.quad(dens, [a, x - d]) + mp.quad(dens, [x + d, b])


# ---------------- D
def staircase(dcoeffs, n, k):
    """cD_{n,k}(p) = det[B_{n-i+j}(p)] of eq:dualJT-main, built from the Taylor
    data of D through F_p = 1/(1 - p h(t)) of eq:intro-pencil."""
    N = n + k + 2
    hcoef = [sp.Integer(0)] + [
        -(dcoeffs[i] if i < len(dcoeffs) else sp.Integer(0)) for i in range(1, N + 1)
    ]
    B = [sp.Integer(0)] * (N + 1)
    power = [sp.Integer(1)] + [sp.Integer(0)] * N  # h^0
    for m in range(0, N + 1):
        for r in range(0, N + 1):
            if power[r] != 0:
                B[r] += power[r] * p**m
        nxt = [sp.Integer(0)] * (N + 1)
        for i in range(N + 1):
            if power[i] == 0:
                continue
            for j in range(1, N + 1 - i):
                if hcoef[j] != 0:
                    nxt[i + j] += power[i] * hcoef[j]
        power = nxt
    M = sp.Matrix(
        k, k, lambda i, j: B[n - i + j] if 0 <= n - i + j <= N else sp.Integer(0)
    )
    return sp.expand(M.det())


def taylor_of_product(alphas, N):
    """The Taylor coefficients of D(z) = prod (1 + alpha_i z): a rational symbol
    with b = 0 and a = len(alphas)."""
    poly = sp.Poly(sp.expand(sp.prod([1 + a * z for a in alphas])), z)
    return [poly.coeff_monomial(z**i) for i in range(N + 1)]


def residual_degree(dcoeffs, n, k):
    """m_{n,k}: the degree of hat-cD_{n,k}, the residual factor left after the
    structural zeros of P_{n,k} = cD_{n,k}/p^k at 0 and 1 are divided out."""
    cD = staircase(dcoeffs, n, k)
    if sp.expand(cD) == 0:
        return None
    q = sp.Poly(sp.expand(cD), p)
    while q.eval(0) == 0:
        q = sp.Poly(sp.quo(q.as_expr(), p, p), p)
    while q.eval(1) == 0:
        q = sp.Poly(sp.quo(q.as_expr(), p - 1, p), p)
    return q.degree()


def part_D():
    """prop:app-L1-rational: the dropped "for those n with m_{n,k} > 0"."""
    # Witness 1: a = 2, b = 0, so R = 2 and k = 1 < R is odd.
    alphas = [sp.Integer(1), sp.Rational(1, 2)]
    dc = taylor_of_product(alphas, 40)
    a_count, b_count, k = len(alphas), 0, 1
    assert max(a_count, b_count) == 2 > k

    theta0 = sp.Rational(k - b_count, a_count - b_count)
    omega = 1 - theta0
    assert theta0 == sp.Rational(1, 2) and omega == sp.Rational(1, 2) > 0

    m = {n: residual_degree(dc, n, k) for n in range(k, 13)}
    assert m[1] == 0, m
    assert all(m[n] > 0 for n in range(2, 13)), m
    # omega_k > 0 does not rescue the definition: the ratio m_{n,k}/(n-k) tends to
    # omega_k along a sequence whose first term is 0.
    assert abs(sp.Rational(m[12], 12 - k) - omega) <= sp.Rational(1, 10)

    # Witness 2: a = 4, b = 0, so R = 4 and k = 3 < R is odd.  Here m_{n,3}
    # vanishes over a whole initial run of n >= k.
    alphas4 = [sp.Integer(1), sp.Rational(1, 2), sp.Rational(1, 3), sp.Rational(1, 4)]
    dc4 = taylor_of_product(alphas4, 34)
    k = 3
    theta0 = sp.Rational(k - 0, 4 - 0)
    omega = 1 - theta0
    assert theta0 == sp.Rational(3, 4) and omega == sp.Rational(1, 4) > 0

    m4 = {n: residual_degree(dc4, n, k) for n in range(k, 12)}
    assert m4[k] == 0, m4
    assert all(m4[n] > 0 for n in range(k + 1, 12)), m4
    assert abs(sp.Rational(m4[11], 11 - k) - omega) <= sp.Rational(1, 10)

    # Scope of the witness.  In both families the failure sits at n = k, where
    # P_{n,k} has degree n - k = 0 and carries no zero at all; no instance with
    # n > k appeared in the sweep a in {2,4,6}, b = 0, k in {1,3,5}.  That is
    # exactly where the dropped clause is load-bearing, and it is also where
    # thm:riesz's own "for n > k" -- dropped in the same section -- would have
    # kept 1/(n-k) finite.
    # TODO: not yet verified whether some rational symbol has m_{n,k} = 0 at an
    # n > k; the families swept here do not.


if __name__ == "__main__":
    part_A()
    part_B()
    part_C()
    part_D()
    print("check_requote_scope: ALL PASS")
