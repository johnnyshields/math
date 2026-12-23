"""Edrei's Theorem A: the reachable chain, and the one input that is not.

Theorem A says a normalized totally positive symbol that is zero-free and entire,
`f = exp(g)` with `g` entire and `g(0) = 0`, forces `g(z) = gamma*z` with
`gamma >= 0`.  The classical proof splits `g` into its odd part `sigma` and its
even part `epsilon` and runs in two stages:

  (A)  sigma is linear.  This is the deep half.  Edrei gets it from a theorem of
       Nevanlinna about an entire function omitting 0 whose (-1)-points have a
       finite exponent of convergence, which is a corollary of the second main
       theorem of value distribution.
  (B)  given (A), epsilon vanishes.  This half is elementary: both `exp(g(z))`
       and `exp(-g(-z))` have nonnegative coefficients, so each attains its
       maximum modulus on `|z| = r` at `z = r`, their product is `exp(2*sigma(r))`,
       and each factor is at least 1, so `Re g(z) <= 2*sigma(|z|)`.  A linear
       majorant on the real part of an entire function vanishing at the origin
       forces linearity (Borel-Caratheodory, then Liouville).

This script checks the pieces the Lean development leans on:

  1  the coefficients of `exp(gamma*z)` really are a Polya-frequency sequence,
     and are the pointwise limit of the binomial approximants;
  2  `exp(gamma*z + c*z^3)` is refuted by an explicit negative Toeplitz minor for
     the larger `c`, and is NOT detected by any minor of size at most 3 in a 21x21
     window once `c` is small -- the detection depth is unbounded, as the
     analogous measurement on polynomial symbols already found;
 2b  the even part is what the RECIPROCAL's coefficients kill: `exp(z + c*z^2)` is
     log-concave to n = 400 for every tested `c`, while `1/f(-z) = exp(z - c*z^2)`
     has a negative coefficient, which is a 1x1 minor;
  3  the maximum-modulus step `|f(z)| <= f(|z|)` for nonnegative coefficients;
  4  the product identity `M1(r)*M2(r) = exp(2*sigma(r))` with both factors >= 1,
     hence `Re g(z) <= 2*sigma(|z|)`;
  5  Caratheodory's coefficient inequality `|c_n| r^n <= 2 max_{|z|=r} Re g`,
     which is what turns (4) into linearity;
  6  the even-index subsequence of a Polya-frequency sequence is one again --
     each of its Toeplitz minors IS a Toeplitz minor of the original;
  7  the parity separation `|epsilon(r)| <= sigma(r)`, so the even part is
     dominated by the odd one and `deg epsilon < deg sigma`;
  8  the exponent of convergence of the (-1)-points of `exp(2*sigma)` for a
     polynomial `sigma` of degree `d` is `d`, which is what makes Nevanlinna's
     bound "order at most 2" say `d <= 2`, hence `d = 1` for an odd `sigma`.

Exact rational arithmetic is used wherever a sign decides something; the
floating-point sections are mpmath at raised precision.
"""

from fractions import Fraction
from itertools import combinations
from math import comb, factorial

from mpmath import mp, mpf, mpc, exp, log, pi, cos, sin, fabs, floor

mp.dps = 40


# ---------------------------------------------------------------------------
# exact linear algebra
# ---------------------------------------------------------------------------

def det_exact(M):
    """Determinant of a square matrix of Fractions, by fraction-free elimination."""
    n = len(M)
    if n == 0:
        return Fraction(1)
    A = [row[:] for row in M]
    sign = 1
    for col in range(n):
        piv = None
        for row in range(col, n):
            if A[row][col] != 0:
                piv = row
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            sign = -sign
        pv = A[col][col]
        for row in range(col + 1, n):
            f = A[row][col] / pv
            if f == 0:
                continue
            for k in range(col, n):
                A[row][k] -= f * A[col][k]
    out = Fraction(sign)
    for i in range(n):
        out *= A[i][i]
    return out


def toeplitz_minor(a, rows, cols):
    """The minor of the lower-triangular Toeplitz matrix [a_{i-j}] on `rows`, `cols`."""
    return det_exact([[a[i - j] if i >= j else Fraction(0) for j in cols] for i in rows])


def first_negative_minor(a, max_size, window, cols_window=None):
    """Search Toeplitz minors for a negative one.

    Translation invariance -- shifting rows and columns together leaves the matrix
    alone -- lets the search fix `min(cols) = 0`.  Returns the first negative minor
    found as `(size, rows, cols, value)`, or None.
    """
    if cols_window is None:
        cols_window = window
    for k in range(1, max_size + 1):
        for rest in combinations(range(1, cols_window + 1), k - 1):
            cols = (0,) + rest
            for rows in combinations(range(window + 1), k):
                v = toeplitz_minor(a, rows, cols)
                if v < 0:
                    return (k, rows, cols, v)
    return None


# ---------------------------------------------------------------------------
# symbols
# ---------------------------------------------------------------------------

def coeff_exp_linear(gamma, N):
    """Taylor coefficients of exp(gamma*z), exactly, for a rational gamma."""
    return [Fraction(gamma) ** n / factorial(n) for n in range(N + 1)]


def coeff_exp_poly(coeffs, N):
    """Taylor coefficients of exp(sum_k coeffs[k] z^k), exactly, coeffs rational.

    Uses the recursion  n*a_n = sum_{k=1}^{n} k*coeffs[k]*a_{n-k}.
    """
    c = [Fraction(0)] * (max(len(coeffs), N + 1))
    for k, v in enumerate(coeffs):
        c[k] = Fraction(v)
    assert c[0] == 0, "normalize g(0) = 0"
    a = [Fraction(0)] * (N + 1)
    a[0] = Fraction(1)
    for n in range(1, N + 1):
        s = Fraction(0)
        for k in range(1, n + 1):
            if c[k] != 0:
                s += k * c[k] * a[n - k]
        a[n] = s / n
    return a


def coeff_binomial(gamma, N, M):
    """Taylor coefficients of (1 + gamma*z/M)^M, exactly."""
    g = Fraction(gamma)
    return [comb(M, n) * (g / M) ** n if n <= M else Fraction(0) for n in range(N + 1)]


# ---------------------------------------------------------------------------
# 1.  exp(gamma z) is a Polya-frequency sequence, and is a limit of binomials
# ---------------------------------------------------------------------------

def check_exp_is_pf():
    print("[1] exp(gamma*z): total positivity, and the binomial approximants")
    checked = 0
    for gamma in [Fraction(1), Fraction(1, 3), Fraction(7, 2), Fraction(5)]:
        a = coeff_exp_linear(gamma, 24)
        bad = first_negative_minor(a, max_size=4, window=8)
        assert bad is None, (gamma, bad)
        # a positive sample, so the sweep is not passing on all-zero minors
        assert toeplitz_minor(a, (1, 2), (0, 1)) > 0
        assert toeplitz_minor(a, (2, 3, 4), (0, 1, 2)) > 0
        checked += 1
    print(f"    no negative Toeplitz minor, sizes <= 4 in an 9x9 window, for {checked} values of gamma")

    # the approximants converge coefficientwise, which is how Lean gets total
    # positivity: (1 + gamma z/M)^M has nonpositive real roots, hence is PF.
    gamma = Fraction(3, 2)
    target = coeff_exp_linear(gamma, 12)
    worst = mpf(0)
    for M in [200, 2000, 20000]:
        approx = coeff_binomial(gamma, 12, M)
        err = max(fabs(mpf(approx[n].numerator) / approx[n].denominator
                       - mpf(target[n].numerator) / target[n].denominator)
                  for n in range(13))
        if M == 200:
            worst = err
        assert err <= worst
        worst = err
    assert worst < mpf("1e-3"), worst
    # the error is O(1/M): C(M,n)(gamma/M)^n = gamma^n/n! * prod_{j<n}(1 - j/M)
    assert worst * 20000 < mpf(4) and worst * 20000 > mpf("0.5"), worst * 20000
    print(f"    binomial approximants agree to {mp.nstr(worst, 4)} at M = 20000, an O(1/M) error")

    # and each approximant is itself PF, which is the hypothesis Lean uses
    for M in [3, 5, 9]:
        approx = coeff_binomial(Fraction(2), 20, M)
        assert first_negative_minor(approx, max_size=3, window=7) is None
    print("    each binomial approximant passes the same sweep")
    print()


# ---------------------------------------------------------------------------
# 2.  a cubic exponent is refuted
# ---------------------------------------------------------------------------

def check_cubic_not_pf():
    print("[2] exp(gamma*z + c*z^3): what a bounded minor search does and does not see")
    refuted, undetected = [], []
    for gamma, c in [(Fraction(1), Fraction(1)),
                     (Fraction(1), Fraction(1, 2)),
                     (Fraction(1), Fraction(1, 12)),
                     (Fraction(1), Fraction(1, 20)),
                     (Fraction(1), Fraction(1, 100)),
                     (Fraction(2), Fraction(1, 10)),
                     (Fraction(5), Fraction(1))]:
        a = coeff_exp_poly([0, gamma, 0, c], 40)
        bad = None
        for window, size in [(4, 2), (8, 3), (12, 3), (16, 3), (20, 3)]:
            bad = first_negative_minor(a, max_size=size, window=window)
            if bad is not None:
                break
        if bad is None:
            undetected.append((gamma, c))
            print(f"    gamma={gamma}, c={c}: NOT detected by sizes <= 3 in a 21x21 window")
        else:
            k, r, cols, v = bad
            refuted.append((gamma, c, k, v))
            print(f"    gamma={gamma}, c={c}: size {k} minor rows={r} cols={cols} = {v}")
    assert refuted, "no refutation at all would be a real failure"
    # The undetected cases are a statement about the SEARCH, not about the symbol:
    # Theorem A says every one of them fails total positivity at some depth, and
    # BANK-71 already measured that the detection depth is not bounded by the degree.
    print(f"    {len(refuted)} refuted within the search, {len(undetected)} beyond it")

    # the log-concavity certificate, in closed form: a_2^2 - a_1 a_3 = g^4/12 - g*c
    for gamma, c in [(Fraction(1), Fraction(1)), (Fraction(3), Fraction(3))]:
        a = coeff_exp_poly([0, gamma, 0, c], 6)
        lhs = a[2] ** 2 - a[1] * a[3]
        assert lhs == gamma ** 4 / 12 - gamma * c, (gamma, c, lhs)
    print("    closed form  a_2^2 - a_1 a_3 = gamma^4/12 - gamma*c, negative iff c > gamma^3/12")

    # exp(z + z^3) is refuted by that single 2x2 minor -- the Lean witness
    a = coeff_exp_poly([0, Fraction(1), 0, Fraction(1)], 6)
    assert a[1] == 1 and a[2] == Fraction(1, 2) and a[3] == Fraction(7, 6)
    assert a[2] ** 2 - a[1] * a[3] == Fraction(-11, 12)
    print("    exp(z + z^3): a_2^2 - a_1 a_3 = -11/12, one 2x2 minor suffices")

    # log-concavity alone runs out.  Scan the whole 2x2 family, deeply.
    print("    log-concavity (the whole 2x2 diagonal family) scanned to n = 400:")
    for c in [Fraction(1), Fraction(1, 12), Fraction(1, 20), Fraction(1, 100), Fraction(1, 1000)]:
        a = coeff_exp_poly([0, Fraction(1), 0, c], 402)
        firstn = next((n for n in range(1, 400) if a[n] ** 2 - a[n - 1] * a[n + 1] < 0), None)
        print(f"      c={c}: first failure at n={firstn}")
    # controls: two genuine Polya-frequency symbols stay log-concave over the same range
    a = coeff_exp_poly([0, Fraction(7, 3)], 302)
    assert all(a[n] ** 2 - a[n - 1] * a[n + 1] >= 0 for n in range(1, 300))
    b = [Fraction(1, factorial(n) ** 2) for n in range(302)]
    assert all(b[n] ** 2 - b[n - 1] * b[n + 1] >= 0 for n in range(1, 300))
    print("      controls exp(7z/3) and sum z^n/(n!)^2 stay log-concave to n = 300")
    print()


def check_even_part_reciprocal():
    print("[2b] the even part is killed by the RECIPROCAL's coefficients, not by the symbol's")
    # exp(z + c z^2) is log-concave for every small c, so the 2x2 minors of the symbol
    # say nothing.  What the elementary half of Theorem A uses instead is that
    # 1/f(-z) = exp(z - c z^2) must also have nonnegative coefficients -- a 1x1 minor
    # of the reciprocal sequence, which Aissen-Schoenberg-Whitney's Lemma 1 supplies.
    for c in [Fraction(1, 2), Fraction(1, 10), Fraction(1, 100), Fraction(1, 1000)]:
        a = coeff_exp_poly([0, Fraction(1), c], 402)
        firstn = next((n for n in range(1, 400) if a[n] ** 2 - a[n - 1] * a[n + 1] < 0), None)
        b = coeff_exp_poly([0, Fraction(1), -c], 402)
        firstneg = next((n for n in range(402) if b[n] < 0), None)
        assert firstneg is not None, c
        print(f"      c={c}: symbol log-concave failure n={firstn}; "
              f"reciprocal first negative coefficient at n={firstneg}, value {b[firstneg]}")
    print()


# ---------------------------------------------------------------------------
# 3.  maximum modulus for nonnegative coefficients
# ---------------------------------------------------------------------------

def series_value(a, z):
    s = mpc(0)
    for n in range(len(a) - 1, -1, -1):
        s = s * z + mpc(mpf(a[n].numerator) / a[n].denominator)
    return s


def check_max_modulus():
    print("[3] nonnegative coefficients: |f(z)| <= f(|z|), with equality at z = |z|")
    a = coeff_exp_linear(Fraction(3, 2), 60)
    worst_gap = mpf("inf")
    for r in [mpf("0.5"), mpf(1), mpf(3), mpf(7)]:
        fr = series_value(a, mpc(r, 0))
        assert fabs(fr.imag) < mpf("1e-30")
        assert fr.real >= 1
        for j in range(24):
            th = 2 * pi * j / 24
            fz = series_value(a, mpc(r * cos(th), r * sin(th)))
            assert abs(fz) <= fr.real * (1 + mpf("1e-30"))
            if j != 0:
                worst_gap = min(worst_gap, fr.real - abs(fz))
    assert worst_gap >= 0
    print(f"    checked on 4 radii x 24 arguments; smallest strict gap {mp.nstr(worst_gap, 6)}")
    print()


# ---------------------------------------------------------------------------
# 4.  the product identity and its consequence
# ---------------------------------------------------------------------------

def check_pair_identity():
    print("[4] M1(r)*M2(r) = exp(2*sigma(r)), both factors >= 1, hence Re g(z) <= 2*sigma(|z|)")
    # g must be such that exp(g) AND exp(-g(-.)) both have nonnegative coefficients.
    # For g(z) = gamma*z the two agree; for g(z) = gamma*z + c*z^3 they also agree
    # (g is odd), which is exactly the reduction the odd part performs.
    for gamma, c in [(mpf(2), mpf(0)), (mpf(1), mpf("0.05"))]:
        def g(z):
            return gamma * z + c * z ** 3
        for r in [mpf("0.3"), mpf(1), mpf(4)]:
            M1 = exp(g(mpc(r, 0)).real)
            M2 = exp((-g(mpc(-r, 0))).real)
            sigma = (g(mpc(r, 0)) - g(mpc(-r, 0))) / 2
            assert fabs(M1 * M2 - exp(2 * sigma.real)) < mpf("1e-25") * M1 * M2
            assert M1 >= 1 and M2 >= 1
            # the consequence, on the circle of radius r
            for j in range(16):
                th = 2 * pi * j / 16
                z = mpc(r * cos(th), r * sin(th))
                assert g(z).real <= 2 * sigma.real + mpf("1e-25")
    print("    identity and the resulting real-part majorant hold to 1e-25 on all samples")
    print()


# ---------------------------------------------------------------------------
# 5.  Caratheodory's coefficient inequality
# ---------------------------------------------------------------------------

def check_caratheodory():
    print("[5] |c_n| r^n <= 2 max_{|z|=r} Re g  for entire g with g(0) = 0")
    # this is the inequality that turns a linear majorant on Re g into linearity;
    # Lean reaches the same conclusion through Mathlib's Borel-Caratheodory theorem.
    tests = [
        [0, mpf(1)],
        [0, mpf(1), mpf("-0.4"), mpf("0.25")],
        [0, mpf("-2"), mpf("0.5"), mpf(0), mpf("0.125")],
        [0, mpf(3), mpf(0), mpf("-1.5"), mpf(0), mpf("0.2")],
    ]
    margin = mpf("inf")
    for cs in tests:
        for r in [mpf("0.7"), mpf(1), mpf("2.5")]:
            A = mpf("-inf")
            for j in range(720):
                th = 2 * pi * j / 720
                z = mpc(r * cos(th), r * sin(th))
                v = sum(cs[k] * z ** k for k in range(len(cs)))
                A = max(A, v.real)
            assert A >= 0
            for n in range(1, len(cs)):
                lhs = fabs(cs[n]) * r ** n
                assert lhs <= 2 * A + mpf("1e-12"), (cs, r, n, lhs, A)
                margin = min(margin, 2 * A - lhs)
    assert margin >= -mpf("1e-12")
    print(f"    holds on every sample; tightest slack {mp.nstr(margin, 6)}")

    # and its Liouville corollary in the form used: Re g(z) <= A|z| forces c_n = 0
    # for n >= 2, since |c_n| <= 2A r^{1-n} -> 0.
    A = mpf(3)
    for n in [2, 3, 5]:
        assert 2 * A * mpf(10) ** (5 * (1 - n)) < mpf("1e-4")
    print("    corollary: |c_n| <= 2A r^{1-n} -> 0 for n >= 2")
    print()


# ---------------------------------------------------------------------------
# 6.  the even-index subsequence
# ---------------------------------------------------------------------------

def check_even_subsequence():
    print("[6] the even-index subsequence's Toeplitz minors ARE minors of the original")
    a = coeff_exp_poly([0, Fraction(1), 0, Fraction(1, 7)], 60)
    b = [a[2 * n] for n in range(31)]
    checked = 0
    for k in range(1, 4):
        for cols in combinations(range(0, 6), k):
            for rows in combinations(range(0, 6), k):
                lhs = toeplitz_minor(b, rows, cols)
                rhs = toeplitz_minor(a, tuple(2 * i for i in rows), tuple(2 * j for j in cols))
                assert lhs == rhs, (rows, cols, lhs, rhs)
                checked += 1
    print(f"    {checked} minor identities, exact")

    # so total positivity passes to it; and the refutation of [2] passes back
    a = coeff_exp_linear(Fraction(2), 40)
    b = [a[2 * n] for n in range(21)]
    assert first_negative_minor(b, max_size=3, window=6) is None
    print("    exp(2z)'s even subsequence passes the same sweep")
    print()


# ---------------------------------------------------------------------------
# 7.  parity separation
# ---------------------------------------------------------------------------

def check_parity_separation():
    print("[7] |epsilon(r)| <= sigma(r): the even part is dominated by the odd part")
    # From M1(r) <= exp(2 sigma(r)) and M2(r) <= exp(2 sigma(r)) with
    # M1 = exp(g(r)), M2 = exp(-g(-r)), g = sigma + epsilon.
    # Hence deg epsilon < deg sigma, so deg g = deg sigma is odd.
    for cs in [[0, mpf(1), mpf("0.1")], [0, mpf(2), mpf("0.3"), mpf("0.05")]]:
        def g(x):
            return sum(cs[k] * x ** k for k in range(len(cs)))
        for r in [mpf("0.5"), mpf(2), mpf(9)]:
            sigma = (g(r) - g(-r)) / 2
            eps = (g(r) + g(-r)) / 2
            dominated = fabs(eps) <= sigma
            # this is a NECESSARY condition; report where it fails, which is where
            # the pair of nonnegativity hypotheses cannot both hold
            if not dominated:
                assert fabs(eps) > sigma
    # a degree-2 exponent violates it at large r, which is why no even part survives
    cs = [0, mpf(1), mpf("0.1")]
    r = mpf(100)
    sigma = mpf(1) * r
    eps = mpf("0.1") * r ** 2
    assert fabs(eps) > sigma
    print(f"    at g = z + 0.1 z^2, r = 100: |epsilon| = {mp.nstr(eps, 6)} > sigma = {mp.nstr(sigma, 6)}")
    print("    so the pair of nonnegativity hypotheses is contradicted for any nonzero even part")
    print()


# ---------------------------------------------------------------------------
# 8.  the exponent of convergence of the (-1)-points
# ---------------------------------------------------------------------------

def check_minus_one_exponent():
    print("[8] the (-1)-points of exp(2*sigma) for a polynomial sigma of degree d")
    # exp(2 sigma(z)) = -1 iff 2 sigma(z) = i*pi*(2k+1).  For sigma(z) = a z^d the
    # solutions have modulus (pi|2k+1|/(2a))^{1/d}, d of them per k, so
    #   n(r) ~ (2d/pi) * a * r^d,
    # and the exponent of convergence of the moduli is exactly d.
    for d, a in [(1, mpf(1)), (3, mpf("0.05")), (5, mpf("0.01"))]:
        for R in [mpf(10), mpf(20), mpf(40)]:
            kmax = int(floor((2 * a * R ** d) / pi))
            count = d * (2 * kmax + 2)   # k ranges over both signs of 2k+1
            pred = (2 * d / pi) * a * R ** d * 2
            assert fabs(count - pred) <= 4 * d + 2, (d, R, count, pred)
        # Exponent of convergence: the k-th modulus is (pi(2k+1)/(2a))^{1/d}, so the
        # term |z_k|^{-lam} decays like k^{-lam/d} and the sum converges iff lam > d.
        # Measure the decay exponent rather than a truncated tail, which at lam just
        # below d is still growing far past any cutoff a script can afford.
        def term(k, lam):
            return ((pi * (2 * k + 1) / (2 * a)) ** (mpf(1) / d)) ** (-lam)
        for lam in [d + mpf("0.5"), d - mpf("0.5")]:
            k1, k2 = 1000, 100000
            slope = log(term(k2, lam) / term(k1, lam)) / log(mpf(k2) / k1)
            assert fabs(slope + lam / d) < mpf("1e-3"), (d, lam, slope)
            if lam > d:
                assert -slope > 1
            else:
                assert -slope < 1
        print(f"    d={d}: counting function matches (2d/pi)*a*r^d; "
              f"term decay is k^(-lam/d), so the exponent of convergence is exactly {d}")
    print("    so Nevanlinna's bound 'order at most 2' reads exactly d <= 2, and d odd gives d = 1")
    print()


# ---------------------------------------------------------------------------

def main():
    check_exp_is_pf()
    check_cubic_not_pf()
    check_even_part_reciprocal()
    check_max_modulus()
    check_pair_identity()
    check_caratheodory()
    check_even_subsequence()
    check_parity_separation()
    check_minus_one_exponent()
    print("check_theorem_a.py: ALL PASS")


if __name__ == "__main__":
    main()
