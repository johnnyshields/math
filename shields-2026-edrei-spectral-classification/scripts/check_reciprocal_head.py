"""The reciprocal coordinate of the Laguerre head, and what it does and does not buy.

For a normalized symbol `f(z) = sum a_n z^n`, `a_0 = 1`, write

    g(z) = 1/f(-z) = sum h_n z^n,     h_n = A_1^{(n)} = det[a_{1+i-j}]_{n x n}

(Edrei's Observation I).  The head inequality `2 h_2 >= h_1^2` is one of the three
equivalent coordinates of the missing step: it is `a_1^2 >= 2 a_0 a_2` written on
the reciprocal.  This script pins the coordinate, the machinery it supports, and
the two boundaries that fix exactly how much has to be spent to cross it.

  1  Observation I and the head dictionary, exactly: `h_n = A_1^{(n)}` as a
     determinant equals `[z^n] 1/f(-z)`; `h_1 = a_1`, `h_2 = a_1^2 - a_2`, hence
     `2h_2 - h_1^2 = a_1^2 - 2a_2`.  The two coordinates are the same number.

  2  The head gap is `G''(0)` for `G = log g`, computed from the analytic
     function rather than from the coefficients, on entire and on pole symbols.

  3  `headGap(a) = a_1^2 - 2 a_2` is ADDITIVE under multiplication of symbols,
     and takes the value `t^2` on `1 + t z`, `-b^2` on `1/(1 - b z)`, and `0` on
     `exp(gamma z)`.  This is the whole of the terminal identity
     `a_1^2 - 2a_2 = sum alpha_j^2 - sum beta_j^2` and of the fact that gamma
     drops out -- no analysis, one line of coefficient algebra.

  4  Duality: `headGap(h) = -headGap(a)`.  The head inequality for `f` is the
     REVERSED head inequality for `g`.

  5  THE SECTOR CRITERION.  For a finite product `prod (1 + t_j z)` the head gap
     is `sum t_j^2`, so it is nonnegative as soon as every `t_j` lies in the
     closed double cone `|arg t| <= pi/4` -- the zeros `-1/t_j` within `pi/4` of
     the negative ray.  Sharp: a conjugate pair at angle theta gives
     `2 cos(2 theta)`, which changes sign exactly at `pi/4`.  This is strictly
     weaker than "all zeros real negative" and is what a limiting argument has to
     deliver.

  6  BOUNDARY ONE, and it refutes the cheapest reading of the reciprocal route.
     `f = (1+z)(1+z^2)` is entire (a polynomial), has nonnegative coefficients,
     and its reciprocal coefficients `h = 1,1,0,0,1,1,0,0,...` are ALL
     NONNEGATIVE -- so `g` is holomorphic, zero-free and nonnegative-coefficient
     on its disc -- yet `2h_2 = 0 < 1 = h_1^2`.  Zero-freeness of `g` plus
     nonnegativity of every `h_n` (Observation I in full) does NOT imply the head
     inequality.  Minors beyond that row must be spent.

  7  BOUNDARY TWO.  Nor is entirety plus minors of any BOUNDED size enough: with
     an exponential tail fixed, the largest first ratio the minors of size <= S
     tolerate stays strictly above the target value 1/2 and only decreases toward
     it as S grows.  So the head inequality is the limit of the finite
     certificates and is attained by none of them.

  8  The entire violators of the head inequality are killed by the reciprocal
     row: `a_n = m!/(n+m)!` has a negative `h_n`, located here.

Exact `fractions.Fraction` throughout except item 2, which is `mpmath` at 40
digits.  Assertions, not prints.
"""

from fractions import Fraction as F
from itertools import combinations
import math

from mpmath import mp, mpf, mpc, log, exp, diff, sqrt, e

mp.dps = 40


# ---------------------------------------------------------------------------
# exact linear algebra
# ---------------------------------------------------------------------------

def det_frac(M):
    """Exact determinant of a square matrix of Fractions, by fraction-free
    Gaussian elimination with partial pivoting."""
    n = len(M)
    A = [row[:] for row in M]
    sign = 1
    for c in range(n):
        piv = None
        for r in range(c, n):
            if A[r][c] != 0:
                piv = r
                break
        if piv is None:
            return F(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            sign = -sign
        for r in range(c + 1, n):
            if A[r][c] != 0:
                f = A[r][c] / A[c][c]
                for k in range(c, n):
                    A[r][k] -= f * A[c][k]
    out = F(sign)
    for i in range(n):
        out *= A[i][i]
    return out


def entry(a, k):
    """Toeplitz entry: `a_k` for `k >= 0`, `0` below."""
    return a[k] if 0 <= k < len(a) else F(0)


def toeplitzA(a, m, n):
    """`A_m^{(n)} = det[a_{m+i-j}]_{i,j=0..n-1}`."""
    if n == 0:
        return F(1)
    return det_frac([[entry(a, m + i - j) for j in range(n)] for i in range(n)])


# ---------------------------------------------------------------------------
# series algebra
# ---------------------------------------------------------------------------

def conv(a, b, N):
    """Cauchy product, truncated to `N` coefficients."""
    return [sum((entry(a, k) * entry(b, n - k) for k in range(n + 1)), F(0))
            for n in range(N)]


def inv_series(a, N):
    """Coefficients of `1/A(z)` for `a_0 != 0`."""
    assert a[0] != 0
    out = [F(1) / a[0]]
    for n in range(1, N):
        s = sum((entry(a, k) * out[n - k] for k in range(1, n + 1)), F(0))
        out.append(-s / a[0])
    return out


def reflect(a):
    """The coefficients of `A(-z)`."""
    return [(-1) ** n * a[n] for n in range(len(a))]


def recip_seq(a, N):
    """`h_n = [z^n] 1/f(-z)`."""
    return inv_series(reflect(a)[:N], N)


def head_gap(a):
    """`a_1^2 - 2 a_0 a_2` at `a_0 = 1`."""
    return a[1] ** 2 - 2 * a[0] * a[2]


def exp_series(gamma, N):
    out = [F(1)]
    for n in range(1, N):
        out.append(out[-1] * gamma / n)
    return out


def geom_series(b, N):
    """`1/(1 - b z)`."""
    return [b ** n for n in range(N)]


def root_factor(t, N):
    """`1 + t z`."""
    return [F(1), F(t)] + [F(0)] * (N - 2)


def edrei_series(gamma, alphas, betas, N):
    """`exp(gamma z) prod (1 + alpha z) / prod (1 - beta z)`."""
    out = exp_series(gamma, N)
    for al in alphas:
        out = conv(out, root_factor(al, N), N)
    for be in betas:
        out = conv(out, geom_series(be, N), N)
    return out


# ---------------------------------------------------------------------------
# 1  Observation I and the head dictionary
# ---------------------------------------------------------------------------

N = 12

FAMILIES = [
    ("entire, three roots", F(1, 3), [F(1, 2), F(1, 5), F(2, 7)], []),
    ("entire, gamma only", F(7, 4), [], []),
    ("pure pole", F(0), [], [F(1, 2), F(1, 3)]),
    ("mixed", F(1, 2), [F(1, 3)], [F(1, 5), F(1, 11)]),
    ("mixed, pole dominant", F(0), [F(1, 9)], [F(1, 2), F(2, 5)]),
]

for name, gamma, alphas, betas in FAMILIES:
    a = edrei_series(gamma, alphas, betas, N)
    assert a[0] == 1
    h = recip_seq(a, N)
    # Observation I: the reciprocal coefficients are the Toeplitz minors A_1^{(n)}
    for n in range(N - 2):
        assert h[n] == toeplitzA(a, 1, n), (name, n, h[n], toeplitzA(a, 1, n))
    # the head dictionary
    assert h[1] == a[1], name
    assert h[2] == a[1] ** 2 - a[2], name
    assert 2 * h[2] - h[1] ** 2 == head_gap(a), name
    # the terminal identity, and gamma dropping out
    assert head_gap(a) == sum((al ** 2 for al in alphas), F(0)) \
                         - sum((be ** 2 for be in betas), F(0)), name

# gamma drops out, held against a sweep at fixed roots
base = None
for gamma in [F(0), F(1, 2), F(7, 3), F(3), F(11, 2)]:
    a = edrei_series(gamma, [F(1, 2), F(1, 5)], [F(1, 7)], N)
    g = head_gap(a)
    if base is None:
        base = g
    assert g == base
assert base == F(1, 4) + F(1, 25) - F(1, 49)


# ---------------------------------------------------------------------------
# 2  the head gap is `G''(0)` for `G = log g`, from the analytic function
# ---------------------------------------------------------------------------

def to_mp(x):
    """A `Fraction` as an `mpf` at the working precision."""
    return mpf(x.numerator) / mpf(x.denominator)


def f_analytic(gamma, alphas, betas):
    def f(z):
        out = exp(gamma * z)
        for al in alphas:
            out *= (1 + al * z)
        for be in betas:
            out /= (1 - be * z)
        return out
    return f


for name, gamma, alphas, betas in FAMILIES:
    f = f_analytic(to_mp(gamma), [to_mp(x) for x in alphas], [to_mp(x) for x in betas])
    G = lambda z: log(1 / f(-z))
    a = edrei_series(gamma, alphas, betas, N)
    h = recip_seq(a, N)
    gap = 2 * h[2] - h[1] ** 2
    assert abs(diff(G, mpf(0), 2) - to_mp(gap)) < mpf(10) ** (-25), name
    # and `G'(0) = h_1`
    assert abs(diff(G, mpf(0), 1) - to_mp(h[1])) < mpf(10) ** (-25), name

# a transcendental instance, 40 digits: gamma irrational, roots irrational
al1, al2, be1 = sqrt(2) / 3, 1 / e, sqrt(3) / 5
f = lambda z: exp(sqrt(5) * z) * (1 + al1 * z) * (1 + al2 * z) / (1 - be1 * z)
G = lambda z: log(1 / f(-z))
assert abs(diff(G, mpf(0), 2) - (al1 ** 2 + al2 ** 2 - be1 ** 2)) < mpf(10) ** (-25)


# ---------------------------------------------------------------------------
# 3  additivity of the head gap, and the elementary values
# ---------------------------------------------------------------------------

PAIRS = [
    ([F(1), F(3, 5), F(2, 7), F(1, 9)], [F(1), F(-4, 3), F(5, 11), F(1)]),
    ([F(1), F(0), F(-5, 2), F(1, 3)], [F(1), F(7, 2), F(0), F(-2)]),
    ([F(1), F(1), F(1), F(1)], [F(1), F(2), F(3), F(4)]),
]
for u, v in PAIRS:
    w = conv(u, v, 4)
    assert w[0] == 1
    assert head_gap(w) == head_gap(u) + head_gap(v), (u, v)

# the three elementary symbols
for t in [F(0), F(1, 2), F(3), F(-5, 7)]:
    assert head_gap(root_factor(t, 4)) == t ** 2
    assert head_gap(geom_series(t, 4)) == -t ** 2
    assert head_gap(exp_series(t, 4)) == 0


# ---------------------------------------------------------------------------
# 4  duality: the head gap changes sign under `f -> 1/f(-z)`
# ---------------------------------------------------------------------------

for name, gamma, alphas, betas in FAMILIES:
    a = edrei_series(gamma, alphas, betas, N)
    h = recip_seq(a, N)
    assert head_gap(h) == -head_gap(a), name
    # the reciprocal is the Edrei symbol with the parameters swapped
    swapped = edrei_series(gamma, betas, alphas, N)
    for n in range(N):
        assert h[n] == swapped[n], (name, n)


# ---------------------------------------------------------------------------
# 5  the sector criterion, and its sharpness at pi/4
# ---------------------------------------------------------------------------

def head_gap_of_roots(ts):
    """Head gap of `prod (1 + t_j z)`, from the coefficients."""
    a = [F(1)] + [F(0)] * 3
    for t in ts:
        a = conv(a, root_factor(t, 4), 4)
    return head_gap(a)


for ts in [[F(1, 2), F(1, 3), F(1, 5)], [F(2), F(-3), F(1, 7), F(0)], [F(-1, 2)]]:
    assert head_gap_of_roots(ts) == sum((t ** 2 for t in ts), F(0))

# complex `t`: a conjugate pair at angle theta contributes `2 r^2 cos(2 theta)`
def head_gap_complex(ts):
    a = [mpc(1), mpc(0), mpc(0), mpc(0)]
    for t in ts:
        b = [mpc(1), t, mpc(0), mpc(0)]
        a = [sum(a[k] * b[n - k] for k in range(n + 1) if n - k < 4) for n in range(4)]
    return a[1] ** 2 - 2 * a[2]

for theta_deg in [0, 15, 30, 44, 45, 46, 60, 89]:
    th = mpf(theta_deg) * mp.pi / 180
    t = exp(mpc(0, 1) * th)
    gap = head_gap_complex([t, t.conjugate()])
    assert abs(gap.imag) < mpf(10) ** (-30)
    assert abs(gap.real - 2 * mp.cos(2 * th)) < mpf(10) ** (-30)
    # the criterion `Re(t^2) >= 0` is exactly `|arg t| <= pi/4`
    inside = theta_deg <= 45
    assert (gap.real >= -mpf(10) ** (-30)) == inside, theta_deg
    assert ((t ** 2).real >= -mpf(10) ** (-30)) == inside, theta_deg
# at exactly pi/4 the gap vanishes: the criterion is sharp, not conservative
th = mp.pi / 4
assert abs(head_gap_complex([exp(mpc(0, 1) * th), exp(-mpc(0, 1) * th)]).real) < mpf(10) ** (-30)

# a real-rooted product is inside the cone with room to spare, and a pole is outside
assert head_gap_of_roots([F(1, 2), F(1, 3)]) > 0
assert head_gap(geom_series(F(1, 2), 4)) < 0


# ---------------------------------------------------------------------------
# 6  BOUNDARY ONE: zero-freeness of `g` plus `h_n >= 0` is not enough
# ---------------------------------------------------------------------------

# `f = (1+z)(1+z^2) = 1 + z + z^2 + z^3`, entire, nonnegative coefficients.
W = [F(1), F(1), F(1), F(1)] + [F(0)] * 200
hW = recip_seq(W, 200)

# `1/f(-z) = 1/(1 - z + z^2 - z^3) = (1+z)/(1-z^4)`: period four, all nonnegative
for n in range(200):
    assert hW[n] == (F(1) if n % 4 <= 1 else F(0)), n
assert all(x >= 0 for x in hW)
# and the reciprocal coefficients are the Toeplitz minors, as in item 1
for n in range(8):
    assert hW[n] == toeplitzA(W, 1, n), n

# `g` is holomorphic and zero-free on the open unit disc: the zeros of `f(-z)` are
# `1` and `+-i`, all of modulus one.
for z in [mpc(1, 0), mpc(0, 1), mpc(0, -1)]:
    fz = 1 - z + z ** 2 - z ** 3
    assert abs(fz) < mpf(10) ** (-30)
# on the disc the series really is `1/f(-z)`, checked at an interior point
z0 = mpc(mpf(3) / 10, mpf(-1) / 5)
ser = sum(mpc(int(hW[n])) * z0 ** n for n in range(180))
assert abs(ser * (1 - z0 + z0 ** 2 - z0 ** 3) - 1) < mpf(10) ** (-30)
assert abs(ser) > 0

# yet the head inequality fails, by a whole unit
assert 2 * hW[2] - hW[1] ** 2 == F(-1)
assert head_gap(W) == F(-1)

# the minor that does reject it: the smallest size at which some Toeplitz minor of
# `W` goes negative.  (`A_1^{(n)} >= 0` for every `n`, so it is not this row.)
def first_negative_minor_size(a, window, smax):
    for k in range(2, smax + 1):
        for rows in combinations(range(window), k):
            for cols in combinations(range(window), k):
                M = [[entry(a, rows[i] - cols[j]) for j in range(k)] for i in range(k)]
                if det_frac(M) < 0:
                    return k, rows, cols
    return None

hit = first_negative_minor_size(W, 8, 4)
assert hit is not None
assert hit[0] == 3, hit
# and no minor of size 2 rejects it: the coefficient sequence is log-concave
assert first_negative_minor_size(W, 8, 2) is None


# ---------------------------------------------------------------------------
# 7  BOUNDARY TWO: entirety plus minors of bounded size is not enough either
# ---------------------------------------------------------------------------

def tail_symbol(t, N):
    """`a_0 = 1` with ratios `a_1/a_0 = 1`, `a_2/a_1 = t`, `a_{n+1}/a_n = 1/(n+1)`.

    At `t = 1/2` this is the exponential, which is a Pólya-frequency symbol; the
    tail is the exponential's for every `t`, so the symbol is entire throughout.
    The head inequality `a_1^2 >= 2 a_0 a_2` reads `t <= 1/2` exactly."""
    a = [F(1)]
    for n in range(N - 1):
        r = F(1) if n == 0 else (t if n == 1 else F(1, n + 1))
        a.append(a[-1] * r)
    return a


def minors_nonneg(a, window, smax):
    """Every Toeplitz minor of size at most `smax` inside the window is `>= 0`."""
    for k in range(2, smax + 1):
        for rows in combinations(range(window), k):
            for cols in combinations(range(window), k):
                M = [[entry(a, rows[i] - cols[j]) for j in range(k)] for i in range(k)]
                if det_frac(M) < 0:
                    return False
    return True


def max_tolerated(smax, window, steps=10):
    """Bisect for the largest second ratio the minors of size `<= smax` tolerate."""
    lo, hi = F(1, 2), F(1)          # `lo` is the exponential and passes
    assert minors_nonneg(tail_symbol(lo, window + 1), window, smax)
    for _ in range(steps):
        mid = (lo + hi) / 2
        if minors_nonneg(tail_symbol(mid, window + 1), window, smax):
            lo = mid
        else:
            hi = mid
    return lo


bounds = [max_tolerated(s, 7) for s in (2, 3, 4)]
# every one of them admits a violator: the tolerated ratio stays above 1/2
for b in bounds:
    assert b > F(1, 2), bounds
# and the certificates tighten with the minor size, toward the target value
assert bounds[0] >= bounds[1] >= bounds[2], bounds
assert bounds[2] < bounds[0], bounds
# the violator at the top of the size-4 range is entire and breaks the head
viol = tail_symbol(bounds[2], 12)
assert head_gap(viol) < 0
assert minors_nonneg(viol, 7, 4)
# its ratios are the exponential's beyond the second, so the symbol is entire
assert all(viol[n + 1] / viol[n] == F(1, n + 1) for n in range(2, 11))


# ---------------------------------------------------------------------------
# 8  the entire violators are rejected by the reciprocal row
# ---------------------------------------------------------------------------

# `a_n = m!/(n+m)!` -- entire, nonnegative coefficients, violates the head
for m in range(1, 5):
    a = [F(math.factorial(m), math.factorial(n + m)) for n in range(14)]
    assert a[0] == 1
    assert head_gap(a) < 0, m
    neg = [n for n in range(14) if recip_seq(a, 14)[n] < 0]
    assert neg, m
    assert neg[0] <= 6, (m, neg[0])
# the control `m = 0` is the exponential: head gap exactly zero, reciprocal positive
a = [F(1, math.factorial(n)) for n in range(14)]
assert head_gap(a) == 0
assert all(x >= 0 for x in recip_seq(a, 14))

print("check_reciprocal_head.py: PASS")
