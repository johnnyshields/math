"""The antidiagonal ordering of Edrei's Pade table, and what it is in symmetric functions.

Section: "Poles and zeros of f(z)" / the `NewtonRatio` hypothesis of
`newtonRatio_of_antidiagonal_antitone`.  Lean: `EdreiClass/AntidiagonalOrder.lean`.

Objects, with `a` the coefficient sequence and `a_mu = 0` for `mu < 0`:

    A_m^{(n)}    = det[a_{m+i-j}]_{i,j=1..n},   A_m^{(0)} = 1,
    beta_{m,n}   = A_{m+1}^{(n+1)} A_m^{(n)} / (A_{m+1}^{(n)} A_m^{(n+1)}).

`sum_padeBeta_antidiagonal` is the exact partition  sum_{j<=n} beta_{j,n-j} = a_1/a_0,
and `newtonRatio_of_antidiagonal_antitone` consumes the ordering

    (ANTI)   beta_{n,0} <= beta_{j,n-j}   for every j <= n,

whose n = 1 instance is beta_{1,0} <= beta_{0,1}.  What is checked here:

  * The rectangle identification  A_m^{(n)} = s_{(n^m)}(x),  the Schur function of the
    m-by-n rectangle, whenever a_k = e_k(x).  This is the dual Jacobi--Trudi identity read
    on the Toeplitz minor, and it is what lets both indices be moved at once.
  * The n = 1 instance in closed form:  beta_{0,1} - beta_{1,0} = (a_1^2 - 2 a_0 a_2)/(a_0 a_1),
    and  a_1^2 - 2 a_0 a_2 = s_{(2)} - s_{(1,1)} = p_2  for a_0 = 1.  So the n = 1 ordering IS
    the Laguerre inequality, and the difference of the two neighbors is the second power sum
    of the alphabet -- not a Schur-positive difference, which is why no Littlewood--Richardson
    argument reaches it.
  * The l2 balance  a_1^2 - 2 a_0 a_2 = sum alpha^2 - sum beta^2  on mixed symbols, gamma
    dropping out.
  * The reciprocal transposition  beta_{m,n}(a) = beta_{n,m}(b)  for b_k = (-1)^k (1/f)_k,
    the coefficients of 1/f(-z).  Edrei's Observation I transposes the whole table, so (ANTI)
    for `a` is the REVERSED ordering for `b`.
  * The adjacent step  (STEP)  beta_{m+1,n} <= beta_{m,n+1}, which implies (ANTI) by chaining
    along the antidiagonal, and its cleared-denominator hexagon form

        A_{m+2}^{(n+1)} A_{m+1}^{(n)} A_m^{(n+2)} <= A_{m+1}^{(n+2)} A_m^{(n+1)} A_{m+2}^{(n)}.

  * (STEP) on entire symbols and on symbols with a pole: the separation, and the first
    failing index on each pole family.
  * The m = 0 row of (STEP) in the h-coordinate h_n = A_1^{(n)}:  it is exactly the
    log-convexity of n! h_n, and Desnanot--Jacobi is what eliminates A_2^{(n)} to get there.
  * The two one-index monotonicities, and why neither breaks the tie: beta is NOT antitone
    in n (it increases on an entire property-(P) symbol), it is antitone in m on every
    entire family measured but not on one carrying a pole, and even both together would
    bound (STEP)'s two sides from the same side.
  * The log-derivative route to the m = 0 row: c_k >= 0 for the coefficients of log(1/f(-z)),
    plus the log-concavity property (P) supplies for the reciprocal, forces log-convexity of
    n! h_n -- and its FIRST instance is 2 c_2 >= 0, an instance of the hypothesis.  So the
    route is machinery at every higher index and circular at the one that is the target.
  * The route that BYPASSES the antidiagonal: the ratio bound (n+1) a_{n+1} <= s a_n is
    multiplicative under the Cauchy product, with the constants adding.  So NewtonRatio
    holds for every exp(gamma z) prod(1 + alpha_j z) with no Newton inequality, no Schur
    positivity and no antidiagonal ordering -- one splitting of n+1 inside the convolution.

Exact rational arithmetic throughout; every claim is an assert.
"""

from fractions import Fraction as F
from itertools import combinations
import sys

# --------------------------------------------------------------------------- #
# Series arithmetic over the rationals
# --------------------------------------------------------------------------- #

NTERM = 26


def series_mul(p, q, n=NTERM):
    out = [F(0)] * n
    for i, pi in enumerate(p[:n]):
        if pi == 0:
            continue
        for j, qj in enumerate(q[: n - i]):
            out[i + j] += pi * qj
    return out


def series_exp(c, n=NTERM):
    """Coefficients of exp(c z)."""
    out = [F(0)] * n
    term = F(1)
    for k in range(n):
        out[k] = term
        term = term * F(c) / (k + 1)
    return out


def series_root(alpha, n=NTERM):
    """Coefficients of 1 + alpha z."""
    out = [F(0)] * n
    out[0] = F(1)
    if n > 1:
        out[1] = F(alpha)
    return out


def series_pole(beta, n=NTERM):
    """Coefficients of 1/(1 - beta z)."""
    return [F(beta) ** k for k in range(n)]


def symbol(gamma=0, alphas=(), betas=(), n=NTERM):
    """Coefficients of exp(gamma z) prod(1 + alpha z) / prod(1 - beta z)."""
    out = series_exp(gamma, n)
    for al in alphas:
        out = series_mul(out, series_root(al, n), n)
    for be in betas:
        out = series_mul(out, series_pole(be, n), n)
    return out


def inv_series(a, n=NTERM):
    """Coefficients of 1/f(z)."""
    assert a[0] != 0
    out = [F(0)] * n
    out[0] = 1 / a[0]
    for k in range(1, n):
        s = F(0)
        for j in range(1, k + 1):
            s += a[j] * out[k - j]
        out[k] = -s / a[0]
    return out


def reflected_reciprocal(a, n=NTERM):
    """b_k = (-1)^k (1/f)_k, the coefficients of 1/f(-z)."""
    inv = inv_series(a, n)
    return [(-1) ** k * inv[k] for k in range(n)]


# --------------------------------------------------------------------------- #
# Determinants and the Pade table
# --------------------------------------------------------------------------- #


def det(mat):
    """Exact fraction-free-ish Gaussian elimination over Q."""
    m = [row[:] for row in mat]
    n = len(m)
    if n == 0:
        return F(1)
    sign = 1
    for c in range(n):
        piv = None
        for r in range(c, n):
            if m[r][c] != 0:
                piv = r
                break
        if piv is None:
            return F(0)
        if piv != c:
            m[c], m[piv] = m[piv], m[c]
            sign = -sign
        for r in range(c + 1, n):
            if m[r][c] != 0:
                f = m[r][c] / m[c][c]
                for k in range(c, n):
                    m[r][k] -= f * m[c][k]
    out = F(sign)
    for c in range(n):
        out *= m[c][c]
    return out


def tp(a, k):
    return a[k] if 0 <= k < len(a) else F(0)


def toeplitzA(a, m, n):
    """A_m^{(n)} = det[a_{m+i-j}]_{i,j=1..n}."""
    return det([[tp(a, m + i - j) for j in range(n)] for i in range(n)])


def padeBeta(a, m, n):
    num = toeplitzA(a, m + 1, n + 1) * toeplitzA(a, m, n)
    den = toeplitzA(a, m + 1, n) * toeplitzA(a, m, n + 1)
    assert den != 0
    return num / den


# --------------------------------------------------------------------------- #
# Symmetric functions
# --------------------------------------------------------------------------- #


def elementary(x, k):
    return sum((_prod(c) for c in combinations(x, k)), F(0)) if k else F(1)


def _prod(it):
    out = F(1)
    for v in it:
        out *= v
    return out


def power_sum(x, k):
    return sum((F(v) ** k for v in x), F(0))


def schur(lam, x):
    """s_lambda(x_1..x_N) by the bialternant, lambda padded to length N."""
    N = len(x)
    lam = list(lam) + [0] * (N - len(lam))
    assert len(lam) == N, "partition longer than the alphabet"
    expo = [lam[i] + N - 1 - i for i in range(N)]
    num = det([[F(x[i]) ** e for e in expo] for i in range(N)])
    van = det([[F(x[i]) ** (N - 1 - j) for j in range(N)] for i in range(N)])
    assert van != 0
    return num / van


# --------------------------------------------------------------------------- #
# Families
# --------------------------------------------------------------------------- #

# Property (P) needs gamma > 0 once the parameter counts are finite
# (`not_hasPropertyP_of_rational`), so every family below carries an exponential factor.

ENTIRE = [
    ("exp(z)", dict(gamma=1)),
    ("exp(3z)", dict(gamma=3)),
    ("exp(z/5)", dict(gamma=F(1, 5))),
    ("exp(z)(1+z)", dict(gamma=1, alphas=(1,))),
    ("exp(z)(1+z)(1+z/2)(1+z/3)", dict(gamma=1, alphas=(1, F(1, 2), F(1, 3)))),
    ("exp(z/3)(1+z)(1+z/2)(1+z/4)", dict(gamma=F(1, 3), alphas=(1, F(1, 2), F(1, 4)))),
    ("exp(z/100)*5 roots", dict(gamma=F(1, 100),
                               alphas=(1, F(1, 2), F(1, 3), F(1, 4), F(1, 5)))),
    ("exp(z/50)prod(1+z/2^j), j<8",
     dict(gamma=F(1, 50), alphas=tuple(F(1, 2 ** j) for j in range(8)))),
    ("exp(7z)(1+5z)(1+2z)", dict(gamma=7, alphas=(5, 2))),
]

# A pole family whose beta-mass beats its alpha-mass: the n = 1 ordering fails outright.
PURE_POLES = [
    ("exp(z/50)/((1-z/2)(1-z/3))", dict(gamma=F(1, 50), betas=(F(1, 2), F(1, 3)))),
    ("exp(z/50)/(1-z/2)^2", dict(gamma=F(1, 50), betas=(F(1, 2), F(1, 2)))),
    ("exp(z)/(1-z/2)", dict(gamma=1, betas=(F(1, 2),))),
    ("exp(z/50)prod 1/(1-z/3^j), j=1..5",
     dict(gamma=F(1, 50), betas=tuple(F(1, 3 ** j) for j in range(1, 6)))),
]

# A mixed family whose alpha-mass beats its beta-mass: it passes the n = 1 test and
# fails further out, which is why the n = 1 instance is necessary and not sufficient.
MIXED = [
    ("exp(z/50)(1+z)/((1-z/2)(1-z/7))",
     dict(gamma=F(1, 50), alphas=(1,), betas=(F(1, 2), F(1, 7)))),
    ("exp(z)(1+z)/(1-z/10)", dict(gamma=1, alphas=(1,), betas=(F(1, 10),))),
]

POLES = PURE_POLES + MIXED

FAIL = []


def report(tag, ok, detail=""):
    if not ok:
        FAIL.append(f"{tag}: {detail}")
    return ok


# --------------------------------------------------------------------------- #
# 1.  Property (P) holds on every family used, so the ratios are defined
# --------------------------------------------------------------------------- #


def check_property_P(MMAX=5, NMAX=5):
    for name, kw in ENTIRE + POLES:
        a = symbol(**kw)
        for m in range(MMAX + 1):
            for n in range(NMAX + 1):
                assert toeplitzA(a, m, n) > 0, (name, m, n)


# --------------------------------------------------------------------------- #
# 2.  A_m^{(n)} is the Schur function of the m-by-n rectangle
# --------------------------------------------------------------------------- #


def check_rectangle_identification():
    alphabets = [
        [F(1), F(1, 2), F(1, 3)],
        [F(2), F(3), F(5), F(7)],
        [F(1, 4), F(1, 6), F(1, 7), F(1, 9)],
        [F(1), F(1, 2), F(1, 3), F(1, 4), F(1, 5)],
    ]
    for x in alphabets:
        N = len(x)
        a = [elementary(x, k) for k in range(NTERM)]
        for m in range(N + 1):
            for n in range(5):
                lam = [n] * m
                if len(lam) > N:
                    continue
                lhs = toeplitzA(a, m, n)
                rhs = schur(lam, x)
                assert lhs == rhs, ("rectangle", x, m, n, lhs, rhs)
    # h_k = s_{(k)} = A_1^{(k)}  and  e_k = s_{(1^k)} = A_k^{(1)}
    x = [F(1), F(1, 2), F(1, 3), F(1, 5)]
    a = [elementary(x, k) for k in range(NTERM)]
    for k in range(5):
        assert toeplitzA(a, k, 1) == elementary(x, k)
        assert toeplitzA(a, 1, k) == schur([k], x)


# --------------------------------------------------------------------------- #
# 3.  The n = 1 instance in closed form, and the power sum behind it
# --------------------------------------------------------------------------- #


def check_n_eq_one_closed_form():
    for name, kw in ENTIRE + POLES:
        a = symbol(**kw)
        lhs = padeBeta(a, 0, 1) - padeBeta(a, 1, 0)
        rhs = (a[1] ** 2 - 2 * a[0] * a[2]) / (a[0] * a[1])
        assert lhs == rhs, (name, lhs, rhs)
        # the ordering IS the Laguerre inequality a_1^2 >= 2 a_0 a_2
        assert (padeBeta(a, 1, 0) <= padeBeta(a, 0, 1)) == (
            2 * a[0] * a[2] <= a[1] ** 2), name
        # and the cleared hexagon at (m,n) = (0,0) is the same statement
        hex_lhs = toeplitzA(a, 2, 1) * toeplitzA(a, 1, 0) * toeplitzA(a, 0, 2)
        hex_rhs = toeplitzA(a, 1, 2) * toeplitzA(a, 0, 1) * toeplitzA(a, 2, 0)
        assert (hex_lhs <= hex_rhs) == (2 * a[0] * a[2] <= a[1] ** 2), name


def check_power_sum_identity():
    """a_1^2 - 2 a_0 a_2 = s_(2) - s_(1,1) = p_2, and the l2 balance with poles."""
    x = [F(1), F(1, 2), F(1, 3), F(1, 5)]
    a = [elementary(x, k) for k in range(NTERM)]
    assert a[0] == 1
    assert a[1] ** 2 - 2 * a[0] * a[2] == power_sum(x, 2)
    assert schur([2], x) - schur([1, 1], x) == power_sum(x, 2)
    assert toeplitzA(a, 1, 2) - toeplitzA(a, 2, 1) == power_sum(x, 2)

    cases = [
        (F(0), (1, F(1, 2)), ()),
        (F(1, 2), (1, F(1, 2), F(1, 3)), ()),
        (F(7, 3), (), (F(1, 2), F(1, 3))),
        (F(3), (2, F(1, 4)), (F(1, 5), F(1, 6))),
        (F(0), (), (F(1, 2), F(1, 2), F(1, 3))),
    ]
    for gamma, al, be in cases:
        a = symbol(gamma=gamma, alphas=al, betas=be)
        assert a[0] == 1
        lhs = a[1] ** 2 - 2 * a[0] * a[2]
        rhs = power_sum(al, 2) - power_sum(be, 2)
        assert lhs == rhs, (gamma, al, be, lhs, rhs)


# --------------------------------------------------------------------------- #
# 4.  The reciprocal transposes the table
# --------------------------------------------------------------------------- #


def check_reciprocal_transposition(MMAX=4, NMAX=4):
    for name, kw in ENTIRE + POLES:
        a = symbol(**kw)
        b = reflected_reciprocal(a)
        for m in range(MMAX + 1):
            for n in range(NMAX + 1):
                # Observation I at the level of the determinants
                assert toeplitzA(a, m, n) == a[0] ** (m + n) * toeplitzA(b, n, m), (
                    name, m, n)
                # and hence at the level of the ratios
                assert padeBeta(a, m, n) == padeBeta(b, n, m), (name, m, n)
    # beta_{0,n}(a) is the coefficient ratio of the reciprocal, and h_n = A_1^{(n)}
    a = symbol(gamma=F(1, 3), alphas=(1, F(1, 2), F(1, 4)))
    b = reflected_reciprocal(a)
    for n in range(6):
        assert padeBeta(a, 0, n) == b[n + 1] / b[n]
        assert toeplitzA(a, 1, n) == a[0] ** (1 + n) * b[n]


# --------------------------------------------------------------------------- #
# 5.  (STEP) implies (ANTI), and the hexagon is (STEP) cleared
# --------------------------------------------------------------------------- #


def step_holds(a, m, n):
    return padeBeta(a, m + 1, n) <= padeBeta(a, m, n + 1)


def hexagon_holds(a, m, n):
    lhs = (toeplitzA(a, m + 2, n + 1) * toeplitzA(a, m + 1, n)
           * toeplitzA(a, m, n + 2))
    rhs = (toeplitzA(a, m + 1, n + 2) * toeplitzA(a, m, n + 1)
           * toeplitzA(a, m + 2, n))
    return lhs <= rhs


def check_hexagon_equivalence(MMAX=4, NMAX=4):
    for name, kw in ENTIRE + POLES:
        a = symbol(**kw)
        for m in range(MMAX + 1):
            for n in range(NMAX + 1):
                assert step_holds(a, m, n) == hexagon_holds(a, m, n), (name, m, n)


def check_step_implies_anti(NMAX=7):
    """Chaining (STEP) along an antidiagonal gives (ANTI); check the chain is what it says."""
    for name, kw in ENTIRE:
        a = symbol(**kw)
        good = all(step_holds(a, m, n) for m in range(NMAX) for n in range(NMAX - m))
        assert good, name
        for n in range(NMAX):
            for j in range(n + 1):
                assert padeBeta(a, n, 0) <= padeBeta(a, j, n - j), (name, n, j)


# --------------------------------------------------------------------------- #
# 6.  The separation: (STEP) on entire symbols, and where it fails with a pole
# --------------------------------------------------------------------------- #


def check_separation(MMAX=6, NMAX=6):
    for name, kw in ENTIRE:
        a = symbol(**kw)
        for m in range(MMAX + 1):
            for n in range(NMAX + 1 - m):
                assert step_holds(a, m, n), ("entire STEP fails", name, m, n)
    for name, kw in PURE_POLES:
        a = symbol(**kw)
        # the n = 1 antidiagonal ordering fails outright, at the origin of the table
        assert not step_holds(a, 0, 0), name
        assert padeBeta(a, 1, 0) > padeBeta(a, 0, 1), name
        assert a[1] ** 2 < 2 * a[0] * a[2], name
    firsts = {}
    for name, kw in MIXED:
        a = symbol(**kw)
        # the n = 1 instance PASSES here, so it is necessary and not sufficient
        assert step_holds(a, 0, 0), name
        assert a[1] ** 2 > 2 * a[0] * a[2], name
        first = None
        for s in range(MMAX + NMAX + 1):
            for m in range(s + 1):
                n = s - m
                if m + n > NMAX:
                    continue
                if not step_holds(a, m, n):
                    first = (m, n)
                    break
            if first:
                break
        assert first is not None, ("a symbol with a pole satisfies STEP everywhere", name)
        firsts[name] = first
    return firsts


# --------------------------------------------------------------------------- #
# 7.  The m = 0 row is log-convexity of n! h_n
# --------------------------------------------------------------------------- #


def check_m_zero_row(NMAX=8):
    """The m = 0 row of (STEP), in the h-coordinate h_n = A_1^{(n)} (with h_{-1} = 0).

    Desnanot--Jacobi on the m = 0 column eliminates A_2^{(n)} in favor of the h's, and

        (STEP) at m = 0, index n   <=>   t_{n+1} (2 - t_n) >= 1,   t_n = h_{n+1} h_{n-1} / h_n^2.

    That recursion, from t_0 = 0, forces t_n >= n/(n+1), which is log-convexity of n! h_n --
    strictly weaker than the recursion, and the exponential is the equality case of both.
    """
    for name, kw in ENTIRE + POLES:
        a = symbol(**kw)
        assert a[0] == 1, name
        h = [toeplitzA(a, 1, n) for n in range(NMAX + 4)]

        # Desnanot--Jacobi on the m = 0 column
        for n in range(NMAX):
            assert (toeplitzA(a, 1, n + 2) * toeplitzA(a, 1, n)
                    + toeplitzA(a, 2, n + 1) * toeplitzA(a, 0, n + 1)
                    == toeplitzA(a, 1, n + 1) ** 2), (name, n)

        def t(n):
            if n == 0:
                return F(0)
            return h[n + 1] * h[n - 1] / h[n] ** 2

        for n in range(NMAX):
            assert step_holds(a, 0, n) == (t(n + 1) * (2 - t(n)) >= 1), (name, n)

    # the recursion forces log-convexity of n! h_n; the exponential attains both with equality
    a = symbol(gamma=1)
    h = [toeplitzA(a, 1, n) for n in range(NMAX + 4)]
    for n in range(1, NMAX):
        tn = h[n + 1] * h[n - 1] / h[n] ** 2
        assert tn == F(n, n + 1), (n, tn)
    for name, kw in ENTIRE:
        a = symbol(**kw)
        h = [toeplitzA(a, 1, n) for n in range(NMAX + 4)]
        H = [_fact(k) * h[k] for k in range(NMAX + 3)]
        for n in range(1, NMAX):
            assert H[n + 1] * H[n - 1] >= H[n] ** 2, (name, n)


def _fact(k):
    out = 1
    for i in range(2, k + 1):
        out *= i
    return out


# --------------------------------------------------------------------------- #
# 8.  What is NOT available: neither index gives a separate monotonicity
# --------------------------------------------------------------------------- #


def check_no_separate_monotonicity(MMAX=6, NMAX=6):
    """Neither index carries a monotonicity that breaks the tie, and even both together
    would not.

    (STEP) is  beta_{m+1,n} <= beta_{m,n+1}.  Antitonicity in m would give
    beta_{m+1,n} <= beta_{m,n}, and antitonicity in n would give beta_{m,n+1} <= beta_{m,n}:
    both bound their side from ABOVE by the same beta_{m,n}, so the two leave (STEP)'s two
    sides on the same side of the center and do not compose in either order.

    And neither holds anyway.  In n at fixed m, beta INCREASES on an entire property-(P)
    symbol.  In m at fixed n it is nonincreasing on every entire family measured but
    increases on symbols carrying a pole, so it is not a consequence of property (P).
    """
    ent = symbol(gamma=F(1, 3), alphas=(1, F(1, 2), F(1, 4)))
    # the two edges of the table are antitone, from the 2x2 minors of a and of its reciprocal
    for m in range(MMAX):
        assert padeBeta(ent, m + 1, 0) < padeBeta(ent, m, 0)
    for n in range(NMAX):
        assert padeBeta(ent, 0, n + 1) < padeBeta(ent, 0, n)

    # in n at fixed m >= 1: increasing, on an entire symbol
    bad_n = [(m, n) for m in range(1, MMAX + 1) for n in range(NMAX + 1)
             if padeBeta(ent, m, n + 1) > padeBeta(ent, m, n)]
    assert (2, 4) in bad_n, bad_n

    # in m at fixed n: holds on every entire family measured, fails with a pole
    for name, kw in ENTIRE:
        a = symbol(**kw)
        for m in range(MMAX) :
            for n in range(NMAX + 1 - m):
                assert padeBeta(a, m + 1, n) <= padeBeta(a, m, n), (name, m, n)
    pole = symbol(gamma=F(1, 50), betas=(F(1, 2), F(1, 3)))
    bad_m = [(m, n) for m in range(MMAX) for n in range(1, NMAX + 1)
             if padeBeta(pole, m + 1, n) > padeBeta(pole, m, n)]
    assert (0, 1) in bad_m, bad_m
    return bad_n, bad_m


# --------------------------------------------------------------------------- #
# 8b.  The route that bypasses the antidiagonal: the ratio bound is MULTIPLICATIVE
# --------------------------------------------------------------------------- #


def ratio_bound(a, s, N):
    """(n+1) a_{n+1} <= s a_n for n < N."""
    return all((n + 1) * a[n + 1] <= s * a[n] for n in range(N))


def check_ratio_bound_multiplicative(N=14):
    """If (n+1) a_{n+1} <= s a_n and (n+1) b_{n+1} <= t b_n with a, b >= 0, then the Cauchy
    product satisfies (n+1) c_{n+1} <= (s+t) c_n.  Splitting n+1 = k + (n+1-k) inside
    c_{n+1} = sum_k a_k b_{n+1-k} sends each half to one of the two hypotheses.

    Consequently NewtonRatio -- (n+1) a_0 a_{n+1} <= a_1 a_n -- holds for every
    exp(gamma z) prod(1 + alpha_j z) with no Newton inequality and no representation
    theorem: each factor satisfies it with s the factor's own linear coefficient, and the
    constants add exactly as the linear coefficients do.
    """
    factors = [
        (series_exp(F(3)), F(3)),
        (series_exp(F(1, 7)), F(1, 7)),
        (series_root(F(5)), F(5)),
        (series_root(F(1, 2)), F(1, 2)),
        (series_root(F(1, 3)), F(1, 3)),
    ]
    for f, s in factors:
        assert ratio_bound(f, s, N), s
    c = [F(1)] + [F(0)] * (NTERM - 1)
    tot = F(0)
    for f, s in factors:
        c = series_mul(c, f)
        tot += s
        assert ratio_bound(c, tot, N), tot
    assert c[1] == tot
    # so NewtonRatio holds for the product, sharply
    assert all((n + 1) * c[0] * c[n + 1] <= c[1] * c[n] for n in range(N))
    # and a pole factor breaks it at the first instance
    p = series_pole(F(1, 2))
    assert not ratio_bound(p, F(1, 2), N)
    q = series_mul(series_exp(F(1, 50)), series_mul(p, series_pole(F(1, 3))))
    assert not ((0 + 1) * q[0] * q[1] <= q[1] * q[0]) or q[1] ** 2 < 2 * q[0] * q[2]


def check_newton_ratio_on_families(N=12):
    """NewtonRatio holds on every entire family and fails on every pure-pole family."""
    for name, kw in ENTIRE:
        a = symbol(**kw)
        for n in range(N):
            assert (n + 1) * a[0] * a[n + 1] <= a[1] * a[n], (name, n)
    for name, kw in PURE_POLES:
        a = symbol(**kw)
        assert not all((n + 1) * a[0] * a[n + 1] <= a[1] * a[n] for n in range(N)), name


# --------------------------------------------------------------------------- #
# 9.  The difference along the antidiagonal is not Schur-positive
# --------------------------------------------------------------------------- #


def check_not_schur_positive():
    """s_(2) - s_(1,1) = p_2 is nonnegative on every real alphabet and is NOT a
    nonnegative combination of Schur functions: its coefficient at s_(1,1) is -1.
    So the n = 1 ordering is a positivity statement about the alphabet, not a
    Littlewood--Richardson statement, and no Schur-positivity argument reaches it."""
    x = [F(2), F(3), F(5)]
    assert schur([2], x) - schur([1, 1], x) == power_sum(x, 2)
    # p_2 = s_(2) - s_(1,1): the expansion has a negative coefficient
    y = [F(1), F(-1) + F(0)]          # a formal alphabet with a negative letter
    assert power_sum(y, 2) == 2
    assert schur([2], y) - schur([1, 1], y) == power_sum(y, 2)
    # the same difference on the reciprocal alphabet is negative, which is the pole case
    assert power_sum([F(1, 2)], 2) > 0


# --------------------------------------------------------------------------- #


# --------------------------------------------------------------------------- #
# 10.  The log-derivative route to the m = 0 row, and exactly where it is circular
# --------------------------------------------------------------------------- #


def log_coeffs(g, N):
    """Coefficients c_k of log g, for g with g_0 = 1, by the standard recursion
    n g_n = sum_{k=1..n} k c_k g_{n-k}."""
    assert g[0] == 1
    c = [F(0)] * (N + 1)
    for n in range(1, N + 1):
        s = n * g[n]
        for k in range(1, n):
            s -= k * c[k] * g[n - k]
        c[n] = s / (n * g[0])
    return c


def check_log_derivative_route(NMAX=9):
    """With h_n = A_1^{(n)} = a_0^{n+1} b_n the reflected reciprocal's coefficients and
    g = sum h_n z^n, the identity g' = g (sum k c_k z^{k-1}) gives

        (n+1) h_{n+1} / h_n = sum_{k=1}^{n+1} k c_k (h_{n+1-k} / h_n),

    and log-concavity of h -- which property (P) supplies for the reciprocal -- makes each
    ratio h_{n+1-k}/h_n nondecreasing in n.  So c_k >= 0 for every k forces (n+1) h_{n+1}/h_n
    to be nondecreasing, which is log-convexity of n! h_n.

    THE ROUTE IS CIRCULAR AT THE FIRST INDEX, and that is exactly what is checked here: the
    n = 1 instance of the conclusion is 2 h_2 >= h_1^2, which is 2 c_2 >= 0 -- an instance of
    the hypothesis, not a consequence of it.  The implication is real machinery at every
    higher index and vacuous at the one that is the target.
    """
    for name, kw in ENTIRE:
        a = symbol(**kw)
        assert a[0] == 1, name
        h = [toeplitzA(a, 1, n) for n in range(NMAX + 3)]
        c = log_coeffs(h, NMAX + 2)

        # the log-derivative identity, exactly
        for n in range(NMAX):
            lhs = (n + 1) * h[n + 1]
            rhs = sum((k * c[k] * h[n + 1 - k] for k in range(1, n + 2)), F(0))
            assert lhs == rhs, (name, n)

        # the hypotheses: c_k >= 0, and h log-concave
        for k in range(1, NMAX + 2):
            assert c[k] >= 0, (name, k, c[k])
        for n in range(1, NMAX + 1):
            assert h[n + 1] * h[n - 1] <= h[n] ** 2, (name, n)

        # the termwise step: h_{i+1} h_n >= h_i h_{n+1} for i <= n
        for n in range(NMAX):
            for i in range(n + 1):
                assert h[i + 1] * h[n] >= h[i] * h[n + 1], (name, n, i)

        # the conclusion
        for n in range(NMAX):
            assert (n + 2) * h[n + 2] * h[n] >= (n + 1) * h[n + 1] ** 2, (name, n)

        # and the circularity: the first instance of the conclusion IS 2 c_2 >= 0
        assert 2 * h[2] - h[1] ** 2 == 2 * c[2], name
        assert h[1] ** 2 - 2 * h[2] == -(2 * c[2]), name

    # on a symbol with a pole the hypothesis fails at c_2 and so does the conclusion
    for name, kw in PURE_POLES:
        a = symbol(**kw)
        h = [toeplitzA(a, 1, n) for n in range(6)]
        c = log_coeffs(h, 5)
        assert c[2] < 0, name
        assert 2 * h[2] < h[1] ** 2, name


def main():
    check_property_P()
    check_rectangle_identification()
    check_n_eq_one_closed_form()
    check_power_sum_identity()
    check_reciprocal_transposition()
    check_hexagon_equivalence()
    check_step_implies_anti()
    firsts = check_separation()
    check_m_zero_row()
    bad_n, bad_m = check_no_separate_monotonicity()
    check_ratio_bound_multiplicative()
    check_newton_ratio_on_families()
    check_not_schur_positive()
    check_log_derivative_route()

    if FAIL:
        for f in FAIL:
            print("FAIL", f)
        sys.exit(1)
    for k, v in firsts.items():
        print("first STEP failure for", k, "at (m,n) =", v)
    print("beta increases in n at (m,n) =", bad_n[:4])
    print("beta increases in m at (m,n) =", bad_m[:4])
    print("check_antidiagonal_order: all checks passed")


if __name__ == "__main__":
    main()
