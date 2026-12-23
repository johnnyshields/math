"""The cone the Laguerre head asks for: what it is worth, and what certifies it.

For `f = prod (1 + t_j z)` the head `a_1^2 - 2 a_0 a_2` is the power sum `sum t_j^2`,
so a conjugate pair at angle `theta` off the positive `t`-axis -- its zeros `-1/t` at
angle `theta` off the negative ray -- contributes `2 r^2 cos 2 theta`, nonnegative
exactly on the closed cone `|theta| <= pi/4`.  This script settles what that cone is.

  1  THE CONE IS THE `k = 2` MEMBER OF A NESTED FAMILY WHOSE INTERSECTION IS THE RAY.
     With `g = 1/f(-z)` and `L_k = k [z^k] log g`, one has `L_k = sum t_j^k` exactly
     (checked against the power sums), so the pointwise criterion at index `k` is
     `Re(t^k) >= 0`, a cone of half-angle `pi/(2k)`.  For every angle above zero some
     index rejects it, and the first rejecting index is the one the half-angle
     predicts; nothing rejects a positive real.  So the head asks for ONE member of
     the family where Aissen--Schoenberg--Whitney asks for all of them.

  2  THE CONE IS SUFFICIENT, NOT NECESSARY.  The head needs the SUM to be nonnegative,
     not each term.  `(1+z)^N (1 + bz + z^2)` has head `N + b^2 - 2` exactly, so at
     `N >= 2` a pair anywhere off the ray still leaves the head nonnegative.  A cone
     hypothesis therefore delivers strictly more than the head inequality needs.

  3  WHAT A BOUNDED MINOR ORDER CERTIFIES, MEASURED.  On a bare pair `1 + bz + z^2`
     the least `b` the Toeplitz minors of size at most `S` tolerate is
     `2 cos(pi/(S+1))` -- the pair confined to `pi/(S+1)` of the ray -- so the cone
     `pi/4` is exactly the size-three certificate, size two allows `pi/3`, and the
     certificates go on tightening past the cone toward the ray.  BUT THERE IS NO
     SECTOR LAW IN THE MINOR ORDER ALONE: adjoining two real roots the same
     measurement gives `2 pi/(S+2)`, and a symbol with every minor of size at most
     five nonnegative carries a pair at more than 51 degrees, outside the cone, with
     a positive head.  So the cone is a level crossed en route to the ray, not a
     boundary the finite certificates stop at.

  4  THE BOUNDED-ORDER BOUNDARY, SWEPT OVER THE WINDOW.  A minor test inside a window
     is a necessary condition only, so every threshold here is reported against the
     window that produced it and the window is swept.  It binds in one place -- size
     six with real roots adjoined -- and nowhere else.

Exact `fractions.Fraction` for every minor; `mpmath` at 40 digits for the angles.
Assertions, not prints.
"""

from fractions import Fraction as F
from itertools import combinations

from mpmath import mp, mpf, mpc, exp, acos, sqrt, log

mp.dps = 40


# ---------------------------------------------------------------------------
# exact minors
# ---------------------------------------------------------------------------

def det_frac(M):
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
    return a[k] if 0 <= k < len(a) else F(0)


def minors_nonneg(a, window, smax):
    """Every Toeplitz minor of size at most `smax` inside the window is `>= 0`."""
    for k in range(2, smax + 1):
        for rows in combinations(range(window), k):
            for cols in combinations(range(window), k):
                M = [[entry(a, rows[i] - cols[j]) for j in range(k)] for i in range(k)]
                if det_frac(M) < 0:
                    return False
    return True


def conv(a, b, N):
    return [sum((entry(a, k) * entry(b, n - k) for k in range(n + 1)), F(0))
            for n in range(N)]


def head_gap(a):
    return a[1] ** 2 - 2 * a[0] * a[2]


# ---------------------------------------------------------------------------
# 1  the nested family of cones, and its intersection
# ---------------------------------------------------------------------------

def log_coeffs(a, K):
    """`L_k = k [z^k] log g` for `g = 1/f(-z)`, from `g' = g * sum L_k z^{k-1}`."""
    # reciprocal coefficients of `1/f(-z)`
    ref = [(-1) ** n * a[n] for n in range(len(a))]
    h = [F(1) / ref[0]]
    for n in range(1, K + 1):
        s = sum((entry(ref, k) * h[n - k] for k in range(1, n + 1)), F(0))
        h.append(-s / ref[0])
    L = []
    for n in range(1, K + 1):
        # n h_n = sum_{k=1..n} L_k h_{n-k}
        s = sum((L[k - 1] * h[n - k] for k in range(1, n)), F(0))
        L.append((n * h[n] - s) / h[0])
    return L


def root_factor(t, N):
    return [F(1), F(t)] + [F(0)] * (N - 2)


# `L_k` is the power sum of the parameters, exactly, on real-parameter products
K = 8
for ts in [[F(1, 2), F(1, 3), F(2, 5)], [F(3), F(1, 7)], [F(1)]]:
    a = [F(1)] + [F(0)] * (K + 2)
    for t in ts:
        a = conv(a, root_factor(t, K + 3), K + 3)
    L = log_coeffs(a, K)
    for k in range(1, K + 1):
        assert L[k - 1] == sum((t ** k for t in ts), F(0)), (ts, k)
# the head is `L_2`
for ts in [[F(1, 2), F(1, 3), F(2, 5)], [F(3), F(1, 7)]]:
    a = [F(1)] + [F(0)] * (K + 2)
    for t in ts:
        a = conv(a, root_factor(t, K + 3), K + 3)
    assert log_coeffs(a, 2)[1] == head_gap(a), ts

# a pure pole contributes `-b^2` at `k = 2` and `+b^k` at odd `k`: the odd indices are
# unconditional and the even ones are not
geom = [F(1, 2) ** n for n in range(K + 3)]
Lg = log_coeffs(geom, K)
assert Lg[0] == F(1, 2) and Lg[1] == -F(1, 4) and Lg[2] == F(1, 8) and Lg[3] == -F(1, 16)

# the cones `Re(t^k) >= 0` are nested and their intersection is the positive ray:
# for every angle above zero some index rejects it
for theta_deg in [45, 30, 22.5, 10, 5, 1, 0.25]:
    th = mpf(theta_deg) * mp.pi / 180
    t = exp(mpc(0, 1) * th)
    kmin = min(k for k in range(1, 4000) if ((t ** k).real) < -mpf(10) ** (-30))
    # the first rejecting index is the one the half-angle `pi/(2k)` predicts
    assert kmin >= 2
    assert (mp.pi / (2 * kmin)) < th <= (mp.pi / (2 * (kmin - 1))), (theta_deg, kmin)
# and nothing rejects a positive real parameter
for r in [mpf(1), mpf(3), mpf(1) / 7]:
    assert all((r ** k) > 0 for k in range(1, 200))
# the cone at index 2 is exactly 45 degrees, and is sharp
assert abs((exp(mpc(0, 1) * mp.pi / 4) ** 2).real) < mpf(10) ** (-30)


# ---------------------------------------------------------------------------
# 2  the cone is sufficient, not necessary: other zeros compensate
# ---------------------------------------------------------------------------

def pair_with_real_roots(b, N, size=8):
    """`(1+z)^N (1 + b z + z^2)`, a polynomial symbol with one conjugate pair."""
    a = [F(1), F(b), F(1)] + [F(0)] * (size - 3)
    for _ in range(N):
        a = conv(a, root_factor(F(1), size), size)
    return a


for N in range(0, 5):
    for b in [F(0), F(1, 2), F(1), F(7, 5), F(2)]:
        a = pair_with_real_roots(b, N)
        assert head_gap(a) == N + b ** 2 - 2, (N, b)
# so at `N >= 2` the head is nonnegative for every `b >= 0`, pair or no pair
for N in [2, 3, 4]:
    assert all(head_gap(pair_with_real_roots(b, N)) >= 0
               for b in [F(0), F(1, 3), F(1), F(2)])
# while at `N = 0` the head is negative exactly below the cone, `b < sqrt 2`
assert head_gap(pair_with_real_roots(F(7, 5), 0)) < 0      # 1.4 < sqrt 2
assert head_gap(pair_with_real_roots(F(3, 2), 0)) > 0      # 1.5 > sqrt 2


# ---------------------------------------------------------------------------
# 3  what minor order certifies the cone
# ---------------------------------------------------------------------------

def min_tolerated_b(N, smax, window, steps=12):
    """Least `b` the minors of size `<= smax` tolerate on `(1+z)^N (1 + b z + z^2)`."""
    lo, hi = F(0), F(2)                 # `hi` is real-rooted and passes
    assert minors_nonneg(pair_with_real_roots(hi, N, window + 1), window, smax)
    for _ in range(steps):
        mid = (lo + hi) / 2
        if minors_nonneg(pair_with_real_roots(mid, N, window + 1), window, smax):
            hi = mid
        else:
            lo = mid
    return hi


def angle_deg(b):
    """The angle off the negative ray of the zeros of `1 + b z + z^2`."""
    return acos(mpf(b.numerator) / mpf(b.denominator) / 2) * 180 / mp.pi


# The sector a bounded minor order forces on a bare conjugate pair is `pi/(S+1)`:
# the least tolerated `b` is `2 cos(pi/(S+1))`, to the resolution of the bisection.
RES = F(2) ** (-10)                      # 11 bisection steps on `[0,2]`
for smax in (2, 3, 4, 5, 6):
    b = min_tolerated_b(0, smax, 9, steps=11)
    pred = 2 * mp.cos(mp.pi / (smax + 1))
    assert abs(mpf(b.numerator) / mpf(b.denominator) - pred) < mpf(2) ** (-9), (smax, float(b))
# the window does not bind on this family: the same value at width 7 and at width 9
for smax in (3, 4, 5, 6):
    assert min_tolerated_b(0, smax, 7, steps=11) == min_tolerated_b(0, smax, 9, steps=11), smax
# so the cone `pi/4` is exactly the size-three certificate for a bare pair, size two
# allows `pi/3`, and the certificates go on tightening past the cone toward the ray
b2 = min_tolerated_b(0, 2, 9, steps=11)
b3 = min_tolerated_b(0, 3, 9, steps=11)
assert b2 == 1 and angle_deg(b2) > 59 and angle_deg(b2) < 61
assert 44 < angle_deg(b3) < 46
assert head_gap(pair_with_real_roots(b2, 0)) < 0
assert min_tolerated_b(0, 6, 9, steps=11) > b3        # tighter than the cone at size six

# BUT THE CONE IS NOT WHAT A BOUNDED ORDER CERTIFIES IN GENERAL.  Adjoining two real
# roots, a symbol with every Toeplitz minor of size at most five nonnegative carries a
# conjugate pair at more than 51 degrees off the negative ray, far outside the cone --
# and its head is positive anyway, the two real roots compensating.
exhibit = pair_with_real_roots(F(5, 4), 2, 12)
assert minors_nonneg(exhibit, 9, 5)
assert angle_deg(F(5, 4)) > 51
assert head_gap(exhibit) == F(2) + F(5, 4) ** 2 - 2
assert head_gap(exhibit) > 0
# the sector this family tolerates is `2 pi/(S+2)`, not `pi/(S+1)`: there is no single
# sector law in the minor order alone, and the window binds at size six on width seven
for smax, deg in ((3, 72), (4, 60), (5, 51), (6, 45)):
    b = min_tolerated_b(2, smax, 9, steps=11)
    assert abs(angle_deg(b) - 360 / (smax + 2)) < 1, (smax, float(angle_deg(b)))
assert min_tolerated_b(2, 6, 7, steps=11) < min_tolerated_b(2, 6, 9, steps=11)

# ---------------------------------------------------------------------------
# 4  the bounded-order boundary, swept over the window
# ---------------------------------------------------------------------------

def tail_symbol(t, N):
    """Ratios `1, t, 1/3, 1/4, ...`: the exponential with its second ratio moved.
    Entire for every `t`; the head inequality reads `t <= 1/2`."""
    a = [F(1)]
    for n in range(N - 1):
        r = F(1) if n == 0 else (t if n == 1 else F(1, n + 1))
        a.append(a[-1] * r)
    return a


def max_tolerated(smax, window, steps=9):
    lo, hi = F(1, 2), F(1)
    assert minors_nonneg(tail_symbol(lo, window + 1), window, smax)
    for _ in range(steps):
        mid = (lo + hi) / 2
        if minors_nonneg(tail_symbol(mid, window + 1), window, smax):
            lo = mid
        else:
            hi = mid
    return lo


for smax in (3, 4):
    sweep = [max_tolerated(smax, w) for w in (6, 7, 8)]
    # a wider window can only reject more
    for i in range(len(sweep) - 1):
        assert sweep[i] >= sweep[i + 1], (smax, [float(x) for x in sweep])
    # and the violator survives every window tested, so the bounded order is what
    # binds, not the truncation
    assert sweep[-1] > F(1, 2), (smax, [float(x) for x in sweep])
    assert head_gap(tail_symbol(sweep[-1], 12)) < 0

print("check_cone_boundary.py: PASS")
