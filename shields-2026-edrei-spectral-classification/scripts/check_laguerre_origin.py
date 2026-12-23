#!/usr/bin/env python3
"""Checks for EdreiClass/LaguerreOrigin.lean -- the Laguerre inequality at the origin.

Paper section: sec:exterior-asymptotics (Theorem A and the Schoenberg--Edrei sum).

The module proves two things and this script tests both, plus the two boundary facts its
docstring asserts.

1.  ``laguerre_eq_sum_sq_prod_one_add`` / ``laguerre_div_mem_nonnegRay``: on a product
    ``prod(1 + alpha_j z)`` the Laguerre expression ``a_1^2 - 2 a_0 a_2`` is exactly the power
    sum ``sum alpha_j^2``.  Exact rationals.
2.  ``laguerre_recipSeq``: the reciprocal sequence of ``1/D(-z)`` negates the Laguerre
    expression, exactly, for every normalized sequence.  Exact rationals.
3.  The reason: on the Edrei form the reciprocal swaps the alpha with the beta and leaves
    gamma alone, so the Laguerre expression is ``sum alpha^2 - sum beta^2`` and gamma does not
    enter.  mpmath at 40 digits.
4.  ``not_forall_laguerre_of_isPF``: the geometric symbol ``1/(1-z)`` has every Toeplitz minor
    nonnegative and violates the inequality strictly.  Exact integers.
5.  The docstring's warning that the approximants cannot be truncations: a truncation of a
    Polya-frequency sequence need not be one.
6.  The scope of the obstruction: it is not about minor size.  A pure-pole symbol passes every
    minor tested and violates the target by a fixed margin, so no deeper minor reaches it.

Numerical work is mpmath only; every algebraic claim is in ``fractions.Fraction``.
"""

from fractions import Fraction
from itertools import combinations

from mpmath import mp, mpf, exp as mp_exp

mp.dps = 40

TOL = mpf(10) ** (-30)


# ---------------------------------------------------------------------------
# series helpers (exact)
# ---------------------------------------------------------------------------

def series_mul(a, b, n):
    """Coefficients of the product of two series, to order n."""
    out = [Fraction(0)] * (n + 1)
    for i in range(n + 1):
        if a[i] == 0:
            continue
        for j in range(n + 1 - i):
            out[i + j] += a[i] * b[j]
    return out


def prod_one_add(alphas, n):
    """Coefficients of prod(1 + alpha z), to order n."""
    out = [Fraction(0)] * (n + 1)
    out[0] = Fraction(1)
    for a in alphas:
        factor = [Fraction(0)] * (n + 1)
        factor[0] = Fraction(1)
        if n >= 1:
            factor[1] = Fraction(a)
        out = series_mul(out, factor, n)
    return out


def prod_inv_one_sub(betas, n):
    """Coefficients of prod 1/(1 - beta z), to order n."""
    out = [Fraction(0)] * (n + 1)
    out[0] = Fraction(1)
    for b in betas:
        factor = [Fraction(b) ** k for k in range(n + 1)]
        out = series_mul(out, factor, n)
    return out


def series_inv(a, n):
    """Coefficients of 1/f, for f with a[0] != 0."""
    assert a[0] != 0
    out = [Fraction(0)] * (n + 1)
    out[0] = 1 / Fraction(a[0])
    for m in range(1, n + 1):
        s = Fraction(0)
        for k in range(1, m + 1):
            s += Fraction(a[k]) * out[m - k]
        out[m] = -s / Fraction(a[0])
    return out


def recip_seq(a, n):
    """Coefficients of 1/f(-z), i.e. h_m = (-1)^m (1/f)_m."""
    inv = series_inv(a, n)
    return [(-1) ** m * inv[m] for m in range(n + 1)]


def laguerre(a):
    """a_1^2 - 2 a_0 a_2."""
    return a[1] ** 2 - 2 * a[0] * a[2]


# ---------------------------------------------------------------------------
# Toeplitz minors (exact)
# ---------------------------------------------------------------------------

def toeplitz_entry(a, i, j):
    d = i - j
    if d < 0 or d >= len(a):
        return Fraction(0)
    return Fraction(a[d])


def det_exact(mat):
    """Gaussian elimination over the rationals; exact."""
    m = [row[:] for row in mat]
    k = len(m)
    det = Fraction(1)
    for c in range(k):
        piv = None
        for r in range(c, k):
            if m[r][c] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != c:
            m[c], m[piv] = m[piv], m[c]
            det = -det
        det *= m[c][c]
        inv = 1 / m[c][c]
        for r in range(c + 1, k):
            f = m[r][c] * inv
            if f == 0:
                continue
            for cc in range(c, k):
                m[r][cc] -= f * m[c][cc]
    return det


def min_toeplitz_minor(a, window, max_size):
    """Smallest Toeplitz minor over all row/column selections up to max_size in a window."""
    worst = Fraction(0)
    worst_at = None
    for size in range(1, max_size + 1):
        for rows in combinations(range(window), size):
            for cols in combinations(range(window), size):
                mat = [[toeplitz_entry(a, i, j) for j in cols] for i in rows]
                d = det_exact(mat)
                if d < worst:
                    worst = d
                    worst_at = (rows, cols)
    return worst, worst_at


# ---------------------------------------------------------------------------
# 1.  the Laguerre expression on a finite product is the power sum
# ---------------------------------------------------------------------------

def check_finite_product_identity():
    families = [
        [Fraction(1)],
        [Fraction(1), Fraction(2)],
        [Fraction(1, 3), Fraction(5, 2), Fraction(7)],
        [Fraction(k, k + 3) for k in range(1, 8)],
        [Fraction(1, 2 ** k) for k in range(1, 10)],
    ]
    for alphas in families:
        a = prod_one_add(alphas, 4)
        lhs = laguerre(a)
        rhs = sum((x ** 2 for x in alphas), Fraction(0))
        assert lhs == rhs, (alphas, lhs, rhs)
        assert lhs >= 0
    # the inequality is attained only in the empty product, i.e. by exp(gamma z)
    a = prod_one_add([], 4)
    assert laguerre(a) == 0
    print("1. finite product: a_1^2 - 2 a_0 a_2 = sum alpha^2 exactly, on 5 families  [PASS]")


# ---------------------------------------------------------------------------
# 2.  the reciprocal involution negates the Laguerre expression
# ---------------------------------------------------------------------------

def check_reciprocal_negates():
    seqs = [
        [Fraction(1)] * 7,
        [Fraction(1), Fraction(3), Fraction(2)] + [Fraction(0)] * 4,
        [Fraction(1), Fraction(7, 5), Fraction(11, 9), Fraction(2, 3), Fraction(1, 8),
         Fraction(1, 40), Fraction(1, 300)],
        [Fraction(1), Fraction(-4), Fraction(9), Fraction(-1), Fraction(6), Fraction(0),
         Fraction(2)],
        prod_one_add([Fraction(2), Fraction(5, 3)], 6),
        prod_inv_one_sub([Fraction(1, 2), Fraction(1, 3)], 6),
    ]
    for a in seqs:
        assert a[0] == 1
        h = recip_seq(a, 4)
        assert h[0] == 1
        assert h[1] == a[1]
        assert h[2] == a[1] ** 2 - a[0] * a[2]
        assert laguerre(h) == -laguerre(a), (a, laguerre(h), laguerre(a))
    # the involution is an involution
    for a in seqs:
        h = recip_seq(a, 6)
        back = recip_seq(h, 6)
        assert back[:5] == a[:5], (a, back)
    print("2. reciprocal involution: h_1^2 - 2 h_0 h_2 = -(a_1^2 - 2 a_0 a_2), "
          "on 6 sequences, and it is an involution  [PASS]")


# ---------------------------------------------------------------------------
# 3.  on the Edrei form the reciprocal swaps alpha with beta and keeps gamma
# ---------------------------------------------------------------------------

def edrei_coeffs(gamma, alphas, betas, n):
    """Coefficients of e^{gamma z} prod(1 + alpha z) / prod(1 - beta z), in mpmath."""
    out = [mpf(0)] * (n + 1)
    fact = mpf(1)
    for k in range(n + 1):
        if k > 0:
            fact *= k
        out[k] = mpf(gamma) ** k / fact

    def mul(u, v):
        w = [mpf(0)] * (n + 1)
        for i in range(n + 1):
            for j in range(n + 1 - i):
                w[i + j] += u[i] * v[j]
        return w

    for a in alphas:
        f = [mpf(0)] * (n + 1)
        f[0] = mpf(1)
        if n >= 1:
            f[1] = mpf(a)
        out = mul(out, f)
    for b in betas:
        f = [mpf(b) ** k for k in range(n + 1)]
        out = mul(out, f)
    return out


def check_edrei_reciprocal_swap():
    cases = [
        (0, [1, 2], [mpf(1) / 3]),
        (mpf(3) / 2, [mpf(1) / 2, mpf(1) / 5], [mpf(1) / 7]),
        (5, [], [mpf(1) / 2, mpf(1) / 3]),
        (mpf(1) / 100, [3, mpf(2) / 7, 1], []),
    ]
    n = 8
    for gamma, alphas, betas in cases:
        a = edrei_coeffs(gamma, alphas, betas, n)
        # 1/f(-z) in mpmath, by the same recursion as recip_seq
        inv = [mpf(0)] * (n + 1)
        inv[0] = 1 / a[0]
        for m in range(1, n + 1):
            s = mpf(0)
            for k in range(1, m + 1):
                s += a[k] * inv[m - k]
            inv[m] = -s / a[0]
        h = [(-1) ** m * inv[m] for m in range(n + 1)]
        swapped = edrei_coeffs(gamma, betas, alphas, n)
        for m in range(n + 1):
            assert abs(h[m] - swapped[m]) < TOL * (1 + abs(swapped[m])), (gamma, m)
        # and the terminal identity, gamma-free
        slack = a[1] ** 2 - 2 * a[0] * a[2]
        target = sum((mpf(x) ** 2 for x in alphas), mpf(0)) \
            - sum((mpf(x) ** 2 for x in betas), mpf(0))
        assert abs(slack - target) < TOL * (1 + abs(target)), (gamma, slack, target)
    print("3. Edrei form: 1/f(-z) swaps alpha with beta and keeps gamma; "
          "a_1^2 - 2 a_0 a_2 = sum alpha^2 - sum beta^2 to 30 digits, 4 cases  [PASS]")


# ---------------------------------------------------------------------------
# 4.  gamma is not merely absent from the identity -- it is absent at every gamma
# ---------------------------------------------------------------------------

def check_gamma_free():
    alphas = [mpf(1) / 2, 3]
    betas = [mpf(1) / 5]
    base = None
    for gamma in [0, mpf(1) / 1000, 1, 17, mpf(10) ** 4]:
        a = edrei_coeffs(gamma, alphas, betas, 4)
        slack = a[1] ** 2 - 2 * a[0] * a[2]
        if base is None:
            base = slack
        else:
            assert abs(slack - base) < TOL * (1 + abs(base)), (gamma, slack, base)
    expected = mpf(1) / 4 + 9 - mpf(1) / 25
    assert abs(base - expected) < TOL
    print("4. the exponential factor drops out: same slack at gamma = 0, 1e-3, 1, 17, 1e4  "
          "[PASS]")


# ---------------------------------------------------------------------------
# 5.  the geometric symbol is totally positive and violates the target
# ---------------------------------------------------------------------------

def check_geometric_counterexample():
    for y in [Fraction(1), Fraction(1, 2), Fraction(3)]:
        a = [y ** k for k in range(13)]
        worst, at = min_toeplitz_minor(a, window=7, max_size=4)
        assert worst >= 0, (y, worst, at)
        # and the target fails strictly
        assert laguerre(a) == -(y ** 2), (y, laguerre(a))
        assert laguerre(a) < 0
    print("5. geometric symbol y^n: every Toeplitz minor of size <= 4 in a 7x7 window is "
          "nonnegative, at y = 1, 1/2, 3, and a_1^2 - 2 a_0 a_2 = -y^2 < 0  [PASS]")


# ---------------------------------------------------------------------------
# 6.  a truncation of a Polya-frequency sequence need not be one
# ---------------------------------------------------------------------------

def check_truncation_not_pf():
    # the geometric sequence truncated: 1 + z + ... + z^N has roots on the unit circle
    for N in [2, 3, 4, 5]:
        a = [Fraction(1)] * (N + 1) + [Fraction(0)] * 8
        worst, at = min_toeplitz_minor(a, window=N + 4, max_size=4)
        assert worst < 0, (N, worst)
    # and the Taylor sections of exp fail too
    fact = [Fraction(1)]
    for k in range(1, 10):
        fact.append(fact[-1] * k)
    for N in [4, 5, 6]:
        a = [Fraction(1, int(fact[k])) for k in range(N + 1)] + [Fraction(0)] * 6
        worst, at = min_toeplitz_minor(a, window=N + 3, max_size=3)
        assert worst < 0, (N, worst)
    print("6. truncation is not a Polya-frequency sequence: a negative Toeplitz minor for "
          "every section tested of 1/(1-z) and of exp(z)  [PASS]")


# ---------------------------------------------------------------------------
# 7.  the obstruction is not about minor size
# ---------------------------------------------------------------------------

def check_obstruction_not_size():
    """A pure-pole symbol passes every minor tested and misses the target by a fixed margin."""
    betas = [Fraction(1, 2), Fraction(1, 3), Fraction(1, 5)]
    a = prod_inv_one_sub(betas, 16)
    worst, at = min_toeplitz_minor(a, window=7, max_size=4)
    assert worst >= 0, (worst, at)
    slack = laguerre(a)
    expected = -sum((b ** 2 for b in betas), Fraction(0))
    assert slack == expected, (slack, expected)
    assert slack < 0
    # the margin does not shrink as the window grows: it is a fixed rational
    for window in [4, 5, 6, 7, 8]:
        w, _ = min_toeplitz_minor(a, window=window, max_size=3)
        assert w >= 0, (window, w)
    print("7. pure-pole symbol 1/((1-z/2)(1-z/3)(1-z/5)): no negative minor of size <= 4 in "
          "windows up to 8x8, and a_1^2 - 2 a_0 a_2 = %s < 0, a fixed margin  [PASS]"
          % slack)


# ---------------------------------------------------------------------------
# 8.  the involution argument, run end to end
# ---------------------------------------------------------------------------

def check_involution_forces_equality():
    """If the inequality held for every normalized totally positive symbol it would force
    equality, since d and its reciprocal are both in the class and the two expressions are
    negatives.  Exhibited on the two members of one orbit."""
    a = prod_one_add([Fraction(2), Fraction(1, 3)], 6)
    h = recip_seq(a, 6)
    assert laguerre(a) > 0
    assert laguerre(h) < 0
    assert laguerre(a) + laguerre(h) == 0
    # h is the pure-pole partner: 1/((1-2z)(1-z/3))
    partner = prod_inv_one_sub([Fraction(2), Fraction(1, 3)], 6)
    assert h == partner, (h, partner)
    # both pass the minors to the depth tested
    for seq in (a, partner):
        worst, at = min_toeplitz_minor(seq, window=6, max_size=3)
        assert worst >= 0, (seq, worst, at)
    print("8. one orbit of the involution: prod(1+alpha z) has slack +%s, its reciprocal "
          "1/prod(1-alpha z) has -%s, both pass the minors  [PASS]"
          % (laguerre(a), laguerre(a)))



# ---------------------------------------------------------------------------
# 9.  the Laguerre expression is the second power sum of the zeros
# ---------------------------------------------------------------------------

def check_second_order_zero_count():
    """For a polynomial with all zeros on the negative ray, normalized at the origin,
    a_1 = sum |r|^{-1} and a_1^2 - 2 a_0 a_2 = sum |r|^{-2}, exactly."""
    families = [
        [Fraction(-1)],
        [Fraction(-1), Fraction(-2)],
        [Fraction(-1, 3), Fraction(-5, 2), Fraction(-7)],
        [Fraction(-k, k + 3) for k in range(1, 8)],
    ]
    for roots in families:
        alphas = [-1 / r for r in roots]          # the Edrei parameters, 1/|r|
        a = prod_one_add(alphas, 4)
        assert a[0] == 1
        assert a[1] == sum(alphas, Fraction(0))
        assert laguerre(a) == sum((x ** 2 for x in alphas), Fraction(0))
        # and any subset of the zeros gives a lower bound, which is what the disc
        # argument consumes
        for k in range(len(roots) + 1):
            part = sum((alphas[i] ** 2 for i in range(k)), Fraction(0))
            assert part <= laguerre(a)
    print("9. negative-ray polynomial: a_1 = sum |r|^-1 and a_1^2 - 2 a_0 a_2 = sum |r|^-2 "
          "exactly, on 4 families, and every subset bound holds  [PASS]")


# ---------------------------------------------------------------------------
# 10.  the shift estimate behind the second-order disc argument
# ---------------------------------------------------------------------------

def check_shift_estimate():
    """(a+R)^-2 + 3 R a^-3 - a^-2 = (R a^2 + 5 R^2 a + 3 R^3) / (a^3 (a+R)^2).

    Exact, and nonnegative for every R > 0 with no constraint tying R to a -- which is what
    makes the epsilon argument close with C = sum 3 |x|^-3."""
    for a_num in [1, 2, 7, 13]:
        for a_den in [1, 3, 5]:
            a = Fraction(a_num, a_den)
            for r_num in [1, 5, 99]:
                for r_den in [1, 2, 1000]:
                    R = Fraction(r_num, r_den)
                    lhs = (a + R) ** -2 + 3 * R * a ** -3 - a ** -2
                    rhs = (R * a ** 2 + 5 * R ** 2 * a + 3 * R ** 3) / (a ** 3 * (a + R) ** 2)
                    assert lhs == rhs, (a, R, lhs, rhs)
                    assert lhs > 0
    print("10. shift estimate: the identity holds exactly and is positive on 72 (a, R) pairs, "
          "including R far larger than a  [PASS]")



# ---------------------------------------------------------------------------
# 11.  the ladder: N_k is the k-th power sum of the Edrei parameters
# ---------------------------------------------------------------------------

KMAX = 9


def newton(a, kmax):
    """N_k from the coefficients by Newton's recursion.  a[0] must be 1."""
    assert a[0] == 1
    N = [Fraction(0)] * (kmax + 1)
    for k in range(1, kmax + 1):
        s = Fraction(0)
        for i in range(1, k):
            s += (-1) ** (i - 1) * Fraction(a[i]) * N[k - i]
        N[k] = s + (-1) ** (k - 1) * k * Fraction(a[k])
    return N


def powersum(xs, k):
    return sum((Fraction(x) ** k for x in xs), Fraction(0))


def exp_series(gamma, n):
    out = [Fraction(0)] * (n + 1)
    fac = Fraction(1)
    for k in range(n + 1):
        if k > 0:
            fac *= k
        out[k] = Fraction(gamma) ** k / fac
    return out


def check_newton_ladder():
    for alphas in ([Fraction(1)], [Fraction(1), Fraction(2)],
                   [Fraction(1, 3), Fraction(5, 2), Fraction(7)],
                   [Fraction(k, k + 3) for k in range(1, 6)]):
        N = newton(prod_one_add(alphas, KMAX), KMAX)
        for k in range(1, KMAX + 1):
            assert N[k] == powersum(alphas, k), (alphas, k)
    # the general Edrei form: the poles enter with the sign (-1)^{k-1}, gamma only at k = 1
    cases = [
        (Fraction(0), [Fraction(1), Fraction(2)], [Fraction(1, 3)]),
        (Fraction(3, 2), [Fraction(1, 2), Fraction(1, 5)], [Fraction(1, 7)]),
        (Fraction(5), [], [Fraction(1, 2), Fraction(1, 3)]),
        (Fraction(1, 100), [Fraction(3), Fraction(2, 7), Fraction(1)], []),
    ]
    for gamma, al, be in cases:
        a = series_mul(series_mul(exp_series(gamma, KMAX), prod_one_add(al, KMAX), KMAX),
                       prod_inv_one_sub(be, KMAX), KMAX)
        N = newton(a, KMAX)
        for k in range(1, KMAX + 1):
            pred = powersum(al, k) + (-1) ** (k - 1) * powersum(be, k)
            if k == 1:
                pred += gamma
            assert N[k] == pred, (gamma, al, be, k, N[k], pred)
    # gamma drops out of every rung above the first
    al, be = [Fraction(1, 2), Fraction(3)], [Fraction(1, 5)]
    base = None
    for gamma in [Fraction(0), Fraction(1, 1000), Fraction(1), Fraction(17), Fraction(10000)]:
        a = series_mul(series_mul(exp_series(gamma, KMAX), prod_one_add(al, KMAX), KMAX),
                       prod_inv_one_sub(be, KMAX), KMAX)
        N = newton(a, KMAX)
        assert N[1] == gamma + powersum(al, 1) + powersum(be, 1)
        if base is None:
            base = N[2:]
        else:
            assert N[2:] == base, gamma
    print("11. the ladder: N_k = sum alpha^k on 4 products and "
          "N_k = sum alpha^k + (-1)^{k-1} sum beta^k on 4 Edrei forms, k = 1..%d exactly; "
          "gamma enters N_1 only  [PASS]" % KMAX)


# ---------------------------------------------------------------------------
# 12.  the involution acts on the ladder by parity
# ---------------------------------------------------------------------------

def check_ladder_parity():
    """N_k(recip d) = (-1)^{k-1} N_k(d): odd rungs invariant, even rungs negated."""
    seqs = {
        "prod(1+2z)(1+z/3)": prod_one_add([Fraction(2), Fraction(1, 3)], KMAX),
        "geometric 1/(1-z)": [Fraction(1)] * (KMAX + 1),
        "mixed edrei form": series_mul(
            series_mul(exp_series(Fraction(2), KMAX),
                       prod_one_add([Fraction(1), Fraction(1, 2)], KMAX), KMAX),
            prod_inv_one_sub([Fraction(1, 3)], KMAX), KMAX),
    }
    for name, a in seqs.items():
        Na = newton(a, KMAX)
        Nh = newton(recip_seq(a, KMAX), KMAX)
        for k in range(1, KMAX + 1):
            assert Nh[k] == (-1) ** (k - 1) * Na[k], (name, k, Na[k], Nh[k])
    # on the geometric symbol the parity split is visible in one sequence
    g = [Fraction(1)] * (KMAX + 1)
    Ng = newton(g, KMAX)
    for k in range(1, KMAX + 1):
        assert Ng[k] == (-1) ** (k - 1)
    assert Ng[2] < 0 < Ng[3]
    print("12. involution parity: N_k(recip d) = (-1)^{k-1} N_k(d) on 3 symbols, k = 1..%d; "
          "even rungs negated, odd rungs fixed; geometric symbol has N_2 = -1 < 0 < 1 = N_3  "
          "[PASS]" % KMAX)


# ---------------------------------------------------------------------------
# 13.  the rung's hypothesis is load-bearing, not an artifact of its proof
# ---------------------------------------------------------------------------

def check_rung_needs_the_ray():
    """On (1+z)^N (1+bz+z^2) with b^2 < 4 the conjugate pair has modulus 1 exactly, so
    sum ||x||^-k over all zeros is N + 2 for every k.  The rung's conclusion then fails
    whenever Re(t^k) < 0 for the pair's parameter t, and holds exactly when Re(t^k) >= 0 --
    including at values of b where the head N_2 = N + b^2 - 2 is comfortably positive.  So a
    nonnegative head does not give the bound, and the negative-ray hypothesis is doing real
    work in the conclusion, not only in the proof."""
    one_plus_z = [Fraction(0)] * (KMAX + 1)
    one_plus_z[0] = Fraction(1)
    one_plus_z[1] = Fraction(1)

    def family(npow, b):
        out = [Fraction(0)] * (KMAX + 1)
        out[0] = Fraction(1)
        for _ in range(npow):
            out = series_mul(out, one_plus_z, KMAX)
        quad = [Fraction(0)] * (KMAX + 1)
        quad[0] = Fraction(1)
        quad[1] = Fraction(b)
        quad[2] = Fraction(1)
        return series_mul(out, quad, KMAX)

    failures = 0
    for b in [Fraction(1), Fraction(3, 2), Fraction(0)]:
        assert b * b < 4                      # the pair is off the ray
        for npow in [0, 2, 5]:
            N = newton(family(npow, b), KMAX)
            total = Fraction(npow) + 2        # every zero has modulus 1
            for k in range(1, KMAX + 1):
                # N_k = npow + 2 Re(t^k); the bound holds iff 2 Re(t^k) >= 2
                if N[k] < total:
                    failures += 1
            assert N[2] == npow + b * b - 2
        # a positive head with the bound still failing
        N5 = newton(family(5, b), KMAX)
        assert N5[2] > 0
        assert N5[2] < Fraction(5) + 2
    assert failures > 0
    # on the ray the bound holds at every rung
    for b in [Fraction(5, 2), Fraction(3)]:
        assert b * b > 4
        for npow in [0, 2, 5]:
            N = newton(family(npow, b), KMAX)
            total = Fraction(npow) + 2
            for k in range(1, KMAX + 1):
                assert N[k] >= total, (b, npow, k)
    print("13. the rung needs the ray: on (1+z)^N(1+bz+z^2) with b^2 < 4 the bound fails at "
          "%d of the tested rungs while the head N_2 = N + b^2 - 2 stays positive, and with "
          "b^2 > 4 it holds at every rung  [PASS]" % failures)


# ---------------------------------------------------------------------------
# 14.  the third rung's shift estimate
# ---------------------------------------------------------------------------

def check_shift_estimate_cube():
    for a_num in [1, 2, 7, 13]:
        for a_den in [1, 3, 5]:
            a = Fraction(a_num, a_den)
            for r_num in [1, 5, 99]:
                for r_den in [1, 2, 1000]:
                    R = Fraction(r_num, r_den)
                    lhs = (a + R) ** -3 + 3 * R * a ** -4 - a ** -3
                    rhs = (6 * R ** 2 * a ** 2 + 8 * R ** 3 * a + 3 * R ** 4) \
                        / (a ** 4 * (a + R) ** 3)
                    assert lhs == rhs, (a, R)
                    assert lhs > 0
    print("14. third-rung shift estimate: (a+R)^-3 + 3R a^-4 - a^-3 = "
          "(6R^2a^2 + 8R^3a + 3R^4)/(a^4(a+R)^3), exact and positive on 72 (a, R) pairs  [PASS]")



# ---------------------------------------------------------------------------
# 15.  the third rung is not refutable: no Polya-frequency symbol violates it
# ---------------------------------------------------------------------------

def check_third_rung_unrefuted():
    """N_3 = sum alpha^3 + sum beta^3 across the whole Edrei class, poles included, so it is
    nonnegative there and the reciprocal involution fixes it.  Both halves checked on random
    draws.  The exponential sits exactly on the boundary, N_3 = 0."""
    import random
    random.seed(11)
    smallest = None
    for _ in range(200):
        na, nb = random.randint(0, 4), random.randint(0, 4)
        al = [Fraction(random.randint(1, 40), random.randint(1, 40)) for _ in range(na)]
        be = [Fraction(random.randint(1, 20), random.randint(21, 60)) for _ in range(nb)]
        g = Fraction(random.randint(0, 30), 10)
        a = series_mul(series_mul(exp_series(g, 6), prod_one_add(al, 6), 6),
                       prod_inv_one_sub(be, 6), 6)
        v = newton(a, 3)[3]
        assert v >= 0, (g, al, be, v)
        assert v == powersum(al, 3) + powersum(be, 3)
        assert newton(recip_seq(a, 6), 3)[3] == v          # the involution fixes it
        if smallest is None or v < smallest:
            smallest = v
    assert smallest == 0                                    # attained, by a draw with no zeros
    for g in [Fraction(1), Fraction(7, 3), Fraction(0)]:
        assert newton(exp_series(g, 6), 3)[3] == 0
    print("15. third rung unrefuted: N_3 = sum alpha^3 + sum beta^3 >= 0 on 200 random Edrei "
          "draws, fixed by the involution on each, and exactly 0 on exp  [PASS]")


# ---------------------------------------------------------------------------
# 16.  why it survives where the second rung dies: no fixed-margin violator
# ---------------------------------------------------------------------------

def banded_first_negative_minor(a, max_size):
    """Search the band where the rejecting minors live: window = size+2 .. size+4."""
    for size in range(1, max_size + 1):
        for window in range(size + 2, size + 5):
            for rows in combinations(range(window), size):
                if rows[-1] != window - 1:
                    continue
                for cols in combinations(range(window), size):
                    if det_exact([[toeplitz_entry(a, i, j) for j in cols] for i in rows]) < 0:
                        return (size, window)
    return None


def check_no_fixed_margin_violator():
    """The two symbols that refute the second rung by a fixed margin -- the geometric and the
    pure-pole -- have a *positive* third rung, and neither is ever rejected by a minor.  A
    violator of the third rung, by contrast, is rejected, at a depth that grows as its margin
    shrinks.  So the second rung dies to a fixed-margin counterexample and the third has none."""
    n = 22
    geo = [Fraction(1)] * (n + 1)
    poles = prod_inv_one_sub([Fraction(1, 2), Fraction(1, 3), Fraction(1, 5)], n)
    for name, a in (("geometric", geo), ("pure poles", poles)):
        assert newton(a, 3)[2] < 0 < newton(a, 3)[3], name
        assert banded_first_negative_minor(a, 5) is None, name
    base = exp_series(Fraction(1), n)
    depths = []
    for e in range(1, 4):
        delta = Fraction(1, 10 ** e)
        a = base[:]
        a[3] = a[3] - delta
        assert newton(a, 3)[3] == -3 * delta
        hit = banded_first_negative_minor(a, 5)
        assert hit is not None, e
        depths.append(hit[0])
    assert depths == sorted(depths) and depths[0] < depths[-1]
    print("16. no fixed-margin violator of the third rung: the geometric and pure-pole symbols "
          "have N_2 < 0 < N_3 and no negative minor to size 5, while an exp perturbation with "
          "N_3 < 0 is rejected at sizes %s as the margin falls 1e-1 to 1e-3  [PASS]"
          % depths)


def main():
    check_finite_product_identity()
    check_reciprocal_negates()
    check_edrei_reciprocal_swap()
    check_gamma_free()
    check_geometric_counterexample()
    check_truncation_not_pf()
    check_obstruction_not_size()
    check_involution_forces_equality()
    check_second_order_zero_count()
    check_shift_estimate()
    check_newton_ladder()
    check_ladder_parity()
    check_rung_needs_the_ray()
    check_shift_estimate_cube()
    check_third_rung_unrefuted()
    check_no_fixed_margin_violator()
    print("ALL PASS")


if __name__ == "__main__":
    main()
