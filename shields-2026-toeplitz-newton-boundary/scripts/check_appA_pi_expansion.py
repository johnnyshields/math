"""The several-parameter monomial expansion and the face estimate it feeds (Appendix A).

Equation \\ref{eq:appNF-W} expands the Weierstrass polynomial into monomials
a_{j,kappa} x^j u^kappa, and Lemma \\ref{lem:appNF-face-expansion} reads the exposed face off
those coefficients.  The formal proof forms the expansion by iterating the ONE-variable Cauchy
expansion with the coefficients kept in contour form, which is why no joint-analyticity theorem is
needed; this script checks the arithmetic that iteration rests on, and the face estimate it
produces.  Every claim is asserted, not printed.

(1) The iterated expansion is the double expansion.  For f(z,w) holomorphic on a bidisc, the
    coefficient obtained by expanding in z and then expanding each z-coefficient in w agrees with
    the direct coefficient of z^j w^k.  Checked against exact rational coefficients for
    f = 1/((1 - z/2)(1 - w/3)) + z*w/(1 - z*w/5), whose double series is known in closed form, and
    against a numerical double contour integral.

(2) The Cauchy estimate chains.  ||a_{j,k}|| <= M/(R^j S^k) with M the maximum of |f| on the
    torus |z| = R, |w| = S.  This is the bound the formal proof carries through the induction: the
    first stage's M/R^j is the second stage's M, which is exactly what makes the double family
    summable.

(3) The d-fold geometric series.  sum over multi-indices of prod t_l^{kappa_l} equals
    prod 1/(1 - t_l), so the domination used for summability is the right one and is finite
    precisely when every t_l < 1.

(4) Local finiteness of the weighted support.  With every mu_l > 0, every index with
    j + <mu, kappa> < r + 1 has j <= r0 and kappa_l < (r+1)/mu_l, one coordinate at a time.  The
    per-coordinate bound is checked to be correct and the resulting box to contain the support.

(5) The face estimate.  For a concrete d = 2 family with a bounded x-degree, positive weights and
    the balance, the scaled series is the exposed face up to n^{-delta} times the total mass,
    with delta the first positive weight gap.

(6) The order along a monomial scaling, Lemma \\ref{lem:appNF-order-strata}: the weight levels are
    finite, the least level carrying a nonzero coefficient is the order rho, that level is the
    leading polynomial, and n^rho c(u_n) -> A_rho(lambda).  Run on the paper's own witness
    b_0 = u_1 - u_2 with mu = (1,1), including the order jump from 1 to 2 on lambda_1 = lambda_2 --
    the cancellation that makes a smaller stratum necessary.

mpmath at 40 digits throughout.  The trapezoid rule in (1) is exact up to its aliasing tail
a_{j+n} R^n, which the geometric decay of these coefficients keeps near 1e-18 at n = 96 -- well
inside the 1e-12 tolerance asserted, and far enough inside that the check is about the identity
rather than about the quadrature.
"""

import itertools

import mpmath as mp

mp.mp.dps = 40


# ----------------------------------------------------------------------------------
# The model bidisc function, with coefficients in closed form.
# ----------------------------------------------------------------------------------

A2, A3, A5 = mp.mpf(2), mp.mpf(3), mp.mpf(5)


def f_model(z, w):
    """f(z,w) = 1/((1 - z/2)(1 - w/3)) + z*w/(1 - z*w/5)."""
    return 1 / ((1 - z / A2) * (1 - w / A3)) + z * w / (1 - z * w / A5)


def coeff_exact(j, k):
    """The (z^j w^k) coefficient of f_model.

    The first term contributes 2^-j 3^-k.  The second is z*w * sum_m (zw/5)^m, i.e.
    5^-(j-1) on the diagonal j = k >= 1 and nothing off it.
    """
    c = A2 ** (-j) * A3 ** (-k)
    if j == k and j >= 1:
        c += A5 ** (-(j - 1))
    return c


R_TORUS, S_TORUS = mp.mpf("1.3"), mp.mpf("1.7")


def torus_max(R, S, n=64):
    """max |f| over |z| = R, |w| = S, by sampling the torus."""
    best = mp.mpf(0)
    for i in range(n):
        for l in range(n):
            z = R * mp.exp(2j * mp.pi * i / n)
            w = S * mp.exp(2j * mp.pi * l / n)
            best = max(best, abs(f_model(z, w)))
    return best


# ----------------------------------------------------------------------------------
# (1) The iterated expansion is the double expansion.
# ----------------------------------------------------------------------------------

def cauchy_coeff_z(w, j, R, n=96):
    """(1/2pi i) oint f(z,w) z^-(j+1) dz over |z| = R, by the trapezoid rule."""
    tot = mp.mpc(0)
    for i in range(n):
        theta = 2 * mp.pi * i / n
        z = R * mp.exp(1j * theta)
        tot += f_model(z, w) / z ** j
    return tot / n


def cauchy_coeff_zw(j, k, R, S, n=96):
    """The same, iterated: expand in z, then expand the z-coefficient in w."""
    tot = mp.mpc(0)
    for l in range(n):
        phi = 2 * mp.pi * l / n
        w = S * mp.exp(1j * phi)
        tot += cauchy_coeff_z(w, j, R, n) / w ** k
    return tot / n


def check_iterated_is_double():
    for j, k in [(0, 0), (1, 0), (0, 1), (1, 1), (2, 1), (2, 2), (3, 1)]:
        num = cauchy_coeff_zw(j, k, R_TORUS, S_TORUS)
        exact = coeff_exact(j, k)
        assert abs(num - exact) < mp.mpf("1e-12"), (j, k, num, exact)


# ----------------------------------------------------------------------------------
# (2) The Cauchy estimate chains.
# ----------------------------------------------------------------------------------

def check_cauchy_estimate_chains():
    R, S = R_TORUS, S_TORUS
    M = torus_max(R, S)
    # the first stage: the z-coefficients are bounded by M/R^j on |w| = S
    for j in range(0, 8):
        for l in range(16):
            w = S * mp.exp(2j * mp.pi * l / 16)
            cj = cauchy_coeff_z(w, j, R)
            assert abs(cj) <= M / R ** j + mp.mpf("1e-20"), (j, l, abs(cj), M / R ** j)
    # the second stage: the first stage's bound is the second stage's M
    for j in range(0, 8):
        for k in range(0, 8):
            a = coeff_exact(j, k)
            assert abs(a) <= M / (R ** j * S ** k) + mp.mpf("1e-20"), (j, k, abs(a))


# ----------------------------------------------------------------------------------
# (3) The d-fold geometric series.
# ----------------------------------------------------------------------------------

def check_pi_geometric():
    """The multi-index sum really is the product, checked by an honest box sum.

    The box is truncated, so the check is that the partial sums INCREASE to the product and
    come within the truncation tail; nothing here assumes the factorization it is testing.
    """
    cases = [((mp.mpf("0.5"),), 60),
             ((mp.mpf("0.5"), mp.mpf("0.25")), 45),
             ((mp.mpf("0.3"), mp.mpf("0.6"), mp.mpf("0.1")), 30),
             ((mp.mpf("0.5"), mp.mpf("0.2"), mp.mpf("0.45"), mp.mpf("0.05")), 22)]
    for t, N in cases:
        d = len(t)
        exact = mp.mpf(1)
        for x in t:
            exact *= 1 / (1 - x)
        totals = []
        for cut in (N // 2, N):
            total = mp.mpf(0)
            for kappa in itertools.product(range(cut), repeat=d):
                term = mp.mpf(1)
                for l in range(d):
                    term *= t[l] ** kappa[l]
                total += term
            totals.append(total)
        # increasing, below the product, and within the truncation tail
        assert totals[0] < totals[1] <= exact, (t, totals, exact)
        tail = mp.mpf(0)
        for l in range(d):
            tail += t[l] ** N / (1 - t[l]) * exact
        assert exact - totals[1] <= tail, (t, exact - totals[1], tail)


# ----------------------------------------------------------------------------------
# (4) Local finiteness of the weighted support.
# ----------------------------------------------------------------------------------

def check_support_box():
    cases = [((mp.mpf("0.5"), mp.mpf("2")), mp.mpf("1.5"), 3),
             ((mp.mpf("0.4"), mp.mpf("0.4"), mp.mpf("3")), mp.mpf("0"), 2),
             ((mp.mpf("1"),), mp.mpf("4.5"), 5)]
    for mu, r, r0 in cases:
        d = len(mu)
        bound = [int(mp.ceil((r + 1) / mu[l])) for l in range(d)]
        N = max(bound) + 6
        found = 0
        for j in range(0, r0 + 8):
            for kappa in itertools.product(range(N), repeat=d):
                wt = mp.mpf(j) + sum(mu[l] * kappa[l] for l in range(d))
                if wt >= r + 1:
                    continue
                # the coefficient is zero past the degree, so only j <= r0 counts
                if j > r0:
                    continue
                found += 1
                # the per-coordinate bound of monoWeight_support_finite
                for l in range(d):
                    assert kappa[l] < bound[l], (mu, r, j, kappa, l, bound[l])
        # and the support is nonempty, so the box bound is not vacuous
        assert found > 0, (mu, r, r0)


# ----------------------------------------------------------------------------------
# (5) The face estimate.
# ----------------------------------------------------------------------------------

def check_face_estimate():
    """A d = 2 family: a_{j,kappa} nonzero only for j <= 2, weights mu = (1/2, 1)."""
    mu = (mp.mpf("0.5"), mp.mpf(1))
    r0 = 2
    r = mp.mpf(2)  # the monic term x^2 sits at (2, 0), of weight 2

    def a(j, kappa):
        if j > r0:
            return mp.mpf(0)
        # weight j + kappa0/2 + kappa1; keep only indices with weight >= r (the balance)
        wt = mp.mpf(j) + mu[0] * kappa[0] + mu[1] * kappa[1]
        if wt < r:
            return mp.mpf(0)
        return mp.mpf(1) / (mp.mpf(2) ** (j + kappa[0] + kappa[1]))

    z = mp.mpf("0.4")
    lam = (mp.mpf("0.3"), mp.mpf("0.2"))
    N = 40
    idx = [(j, kappa) for j in range(r0 + 1)
           for kappa in itertools.product(range(N), repeat=2)]

    def wt(j, kappa):
        return mp.mpf(j) + mu[0] * kappa[0] + mu[1] * kappa[1]

    # the balance holds by construction
    for j, kappa in idx:
        if a(j, kappa) != 0:
            assert wt(j, kappa) >= r, (j, kappa)

    face = [(j, kappa) for (j, kappa) in idx if a(j, kappa) != 0 and wt(j, kappa) == r]
    assert face, "the face is empty"
    # the first positive gap
    gaps = sorted({wt(j, kappa) - r for (j, kappa) in idx
                   if a(j, kappa) != 0 and wt(j, kappa) != r})
    delta = min(mp.mpf(1), gaps[0])
    assert delta > 0

    mono = {(j, kappa): z ** j * lam[0] ** kappa[0] * lam[1] ** kappa[1]
            for (j, kappa) in idx}
    mass = sum(abs(a(j, kappa) * mono[(j, kappa)]) for (j, kappa) in idx)
    face_sum = sum(a(j, kappa) * mono[(j, kappa)] for (j, kappa) in face)

    for n in [mp.mpf(1), mp.mpf("1.5"), mp.mpf(4), mp.mpf(20), mp.mpf(500)]:
        scaled = sum(a(j, kappa) * mono[(j, kappa)] * n ** (-wt(j, kappa))
                     for (j, kappa) in idx)
        lhs = abs(n ** r * scaled - face_sum)
        rhs = n ** (-delta) * mass
        assert lhs <= rhs + mp.mpf("1e-25"), (n, lhs, rhs)
    # and the estimate is not vacuous: the error really does decay
    err = []
    for n in [mp.mpf(4), mp.mpf(40), mp.mpf(400)]:
        scaled = sum(a(j, kappa) * mono[(j, kappa)] * n ** (-wt(j, kappa))
                     for (j, kappa) in idx)
        err.append(abs(n ** r * scaled - face_sum))
    for x, y in zip(err, err[1:]):
        assert y < x, (err,)


# ----------------------------------------------------------------------------------
# (6) The order along a monomial scaling.
# ----------------------------------------------------------------------------------

def check_monomial_order():
    """Lemma \ref{lem:appNF-order-strata} on the paper's witness b_0 = u_1 - u_2 + u_1 u_2.

    Coefficients: a_{(1,0)} = 1, a_{(0,1)} = -1, a_{(1,1)} = 1, and mu = (1,1).  So the weight-1
    level is lambda_1 - lambda_2 and the weight-2 level is lambda_1 lambda_2.  Generically the
    order is 1; on lambda_1 = lambda_2 the leading level vanishes and the order becomes 2, which
    is exactly the restriction the paper's dimension induction follows.
    """
    mu = (mp.mpf(1), mp.mpf(1))
    coeff = {(1, 0): mp.mpf(1), (0, 1): mp.mpf(-1), (1, 1): mp.mpf(1)}

    def wt(kappa):
        return sum(mu[l] * kappa[l] for l in range(2))

    # the weight levels are finite, and bounded per coordinate by T/mu_l
    for T in [mp.mpf(1), mp.mpf(2), mp.mpf("3.5")]:
        box = [int(mp.ceil(T / mu[l])) for l in range(2)]
        for kappa in itertools.product(range(box[0] + 4), range(box[1] + 4)):
            if wt(kappa) <= T:
                for l in range(2):
                    assert kappa[l] <= T / mu[l], (T, kappa, l)

    def level(w, lam):
        return sum(c for k, c in coeff.items() if wt(k) == w) if False else \
            sum(c * lam[0] ** k[0] * lam[1] ** k[1] for k, c in coeff.items() if wt(k) == w)

    def c_of_u(lam, n):
        return sum(c * (lam[0] / n) ** k[0] * (lam[1] / n) ** k[1] for k, c in coeff.items())

    # generic point: order 1, leading value lambda_1 - lambda_2
    lam = (mp.mpf("0.3"), mp.mpf("0.7"))
    assert level(1, lam) != 0
    rho = 1
    assert abs(level(rho, lam) - (lam[0] - lam[1])) < mp.mpf("1e-30")
    prev = None
    for k in range(2, 9):
        n = mp.mpf(10) ** k
        err = abs(n ** rho * c_of_u(lam, n) - level(rho, lam))
        if prev is not None:
            assert err < prev, (k, prev, err)
        prev = err
    assert prev < mp.mpf("1e-7"), prev

    # on the cancellation stratum lambda_1 = lambda_2 the order jumps to 2
    lam = (mp.mpf("0.4"), mp.mpf("0.4"))
    assert level(1, lam) == 0
    assert level(2, lam) != 0
    rho = 2
    assert abs(level(rho, lam) - lam[0] * lam[1]) < mp.mpf("1e-30")
    # here the expansion is EXACT: the weight-1 level vanishes and there is no level above 2,
    # so n^2 c(u_n) equals the leading value at every n rather than converging to it.  Asserting
    # a decreasing error would be asserting a rounding artifact.
    for k in range(2, 9):
        n = mp.mpf(10) ** k
        err = abs(n ** rho * c_of_u(lam, n) - level(rho, lam))
        assert err < mp.mpf("1e-30"), (k, err)
    # and the generic order is NOT valid there: n^1 c(u_n) -> 0, not to a nonzero limit
    assert abs(mp.mpf(10) ** 8 * c_of_u(lam, mp.mpf(10) ** 8)) < mp.mpf("1e-7")


def main():
    check_iterated_is_double()
    check_cauchy_estimate_chains()
    check_pi_geometric()
    check_support_box()
    check_monomial_order()
    check_face_estimate()
    print("check_appA_pi_expansion: PASS")


if __name__ == "__main__":
    main()
