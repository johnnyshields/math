"""Which heads a finite Polya-frequency polynomial can have, and why three coefficients
are no cheaper than the whole inequality.

`laguerre_of_tendsto` takes the head to a coefficientwise limit from three numbers,
`a_0, a_1, a_2`, where the Newton route consumes the whole sequence.  So the minimal
form of the approximation statement is: exhibit `a_0, a_1, a_2` of an entire
Polya-frequency symbol as limits of the corresponding coefficients of finite
Polya-frequency polynomials.  This script characterizes the set those three numbers
can occupy, and the characterization settles whether the minimal form is cheaper.

A finite Polya-frequency polynomial normalized at the origin is `prod (1 + alpha_j z)`
with every `alpha_j > 0` -- the sector argument, no representation theorem -- so its
head is `(a_1, a_2) = (e_1(alpha), e_2(alpha))` and

    a_1^2 - 2 a_2 = sum alpha_j^2 =: Q.

  1  EVERY FINITE HEAD SATISFIES THE INEQUALITY STRICTLY: `a_1 > 0`, `a_2 >= 0`, and
     `2 a_2 < a_1^2`, since `Q` is a sum of squares of positive numbers.

  2  THE SUPREMUM AT FIXED DEGREE is Maclaurin's: `e_2 <= (N-1)/(2N) e_1^2`, with
     equality exactly at equal parameters.  It is Cauchy--Schwarz in the coordinates
     `(e_1, Q)`, since the bound is `N Q >= e_1^2`.

  3  EVERY INTERIOR POINT IS ATTAINED, by an explicit witness rather than by a limit:
     for `0 < C < A^2/2` put `Q = A^2 - 2C`, take `k` copies each of the two roots of
     `t^2 - (A/k) t + (A^2/k^2 - Q/k)/2`, and choose `k` in the window
     `A^2/(2Q) <= k < A^2/Q`, which always contains an integer.  Both roots are real
     and positive exactly on that window.

  4  THE BOUNDARY `2 a_2 = a_1^2` IS NOT ATTAINED BUT IS A LIMIT: `N` copies of `A/N`
     give `(A, A^2 (N-1)/(2N))` exactly.

  5  HENCE THE CLOSURE OF THE FINITE HEAD SET IS EXACTLY `{a_1 >= 0, 0 <= a_2 <=
     a_1^2/2}`, which is the target inequality region.  An entire Polya-frequency
     symbol has `a_1, a_2 >= 0` from its `1 x 1` minors alone, so "the head is a limit
     of finite heads" carries exactly the content `2 a_2 <= a_1^2` and nothing else.
     The three-coefficient form of the approximation statement is EQUIVALENT to the
     target, not weaker: there is no cheap version.

Exact `fractions.Fraction` wherever the arithmetic is rational; `mpmath` at 40 digits
for the witness of item 3, whose roots are irrational in general.  Assertions, not
prints.
"""

from fractions import Fraction as F
from math import comb, ceil

from mpmath import mp, mpf, sqrt

mp.dps = 40


def e1(alphas):
    return sum(alphas, F(0))


def e2(alphas):
    return sum((alphas[i] * alphas[j]
                for i in range(len(alphas)) for j in range(i + 1, len(alphas))), F(0))


def head(alphas):
    """`a_1^2 - 2 a_0 a_2` at `a_0 = 1`, which is the power sum `Q`."""
    return e1(alphas) ** 2 - 2 * e2(alphas)


# ---------------------------------------------------------------------------
# 1  every finite head satisfies the inequality strictly
# ---------------------------------------------------------------------------

FAMILIES = [
    [F(1)],
    [F(1, 2), F(1, 3)],
    [F(3), F(1, 7), F(5, 2)],
    [F(1, 10)] * 6,
    [F(2, 3), F(2, 3), F(1, 11), F(9, 4), F(1, 100)],
    [F(k, 13) for k in range(1, 9)],
]
for al in FAMILIES:
    assert e1(al) > 0
    assert e2(al) >= 0
    assert head(al) == sum((a ** 2 for a in al), F(0))
    assert 2 * e2(al) < e1(al) ** 2
# the head is the power sum, so it is zero only for the empty product
assert head([]) == 0 and e1([]) == 0


# ---------------------------------------------------------------------------
# 2  the supremum at fixed degree is Maclaurin's, and is Cauchy-Schwarz in (e_1, Q)
# ---------------------------------------------------------------------------

for al in FAMILIES:
    N = len(al)
    if N == 0:
        continue
    assert 2 * N * e2(al) <= (N - 1) * e1(al) ** 2
    assert N * head(al) >= e1(al) ** 2                     # the same bound, in `Q`
    equal = all(a == al[0] for a in al)
    assert (2 * N * e2(al) == (N - 1) * e1(al) ** 2) == equal, al
# equal parameters attain it
for N in range(1, 9):
    al = [F(1, N)] * N
    assert e1(al) == 1
    assert e2(al) == F(N - 1, 2 * N)
    assert head(al) == F(1, N)


# ---------------------------------------------------------------------------
# 3  every interior point is attained, by an explicit witness
# ---------------------------------------------------------------------------

def witness(A, C):
    """Positive parameters with `e_1 = A` and `e_2 = C`, for rational `0 <= C < A^2/2`.

    `k` copies each of the two roots of `t^2 - (A/k) t + (A^2/k^2 - Q/k)/2`, with
    `Q = A^2 - 2C` and `k` the least integer at or above `A^2/(2Q)`.  The window
    `A^2/(2Q) <= k < A^2/Q` is where both roots are real and positive, and it always
    contains an integer.  `k` is computed in exact rationals; only the roots are
    numerical."""
    assert A > 0 and 0 <= C < A ** 2 / 2
    if C == 0:
        return [mpf(A.numerator) / mpf(A.denominator)]
    Q = A ** 2 - 2 * C
    m = A ** 2 / (2 * Q)
    k = max(1, ceil(m))
    assert m <= k < 2 * m                                  # the window is nonempty
    Am = mpf(A.numerator) / mpf(A.denominator)
    Qm = mpf(Q.numerator) / mpf(Q.denominator)
    disc = 2 * Qm / k - Am ** 2 / k ** 2
    assert disc >= 0
    u = (Am / k + sqrt(disc)) / 2
    v = (Am / k - sqrt(disc)) / 2
    return [u] * k + [v] * k


TOL = mpf(10) ** (-28)
for A in [F(1), F(3), F(1, 5), F(7, 2)]:
    for frac in [F(0), F(1, 100), F(1, 4), F(2, 5), F(49, 100), F(499, 1000),
                 F(4999, 10000)]:
        C = frac * A ** 2
        al = witness(A, C)
        assert all(a > 0 for a in al), (A, frac)
        s1 = sum(al)
        s2 = (s1 ** 2 - sum(a ** 2 for a in al)) / 2
        Am = mpf(A.numerator) / mpf(A.denominator)
        Cm = mpf(C.numerator) / mpf(C.denominator)
        assert abs(s1 - Am) < TOL * max(1, abs(Am)), (A, frac, s1)
        assert abs(s2 - Cm) < TOL * max(1, abs(Cm)), (A, frac, s2)
# THE WITNESS IS EXACT BY VIETA, with no root extraction: if `u, v` are the roots of
# `t^2 - p t + q` then `u + v = p` and `u^2 + v^2 = p^2 - 2q`, so the two identities the
# witness needs are rational, and reality and positivity are the rational inequalities
# `p^2 >= 4q`, `p > 0`, `q > 0`.
def witness_data(A, C):
    """The exact `(k, p, q)` of the witness: `k` copies each of the roots of
    `t^2 - p t + q`."""
    Q = A ** 2 - 2 * C
    k = max(1, ceil(A ** 2 / (2 * Q)))
    p = A / k
    q = (p ** 2 - Q / k) / 2
    return k, p, q

for A in [F(1), F(3), F(1, 5), F(7, 2), F(11, 13)]:
    for frac in [F(1, 1000), F(1, 100), F(1, 4), F(2, 5), F(49, 100), F(499, 1000),
                 F(4999, 10000), F(49999, 100000)]:
        C = frac * A ** 2
        Q = A ** 2 - 2 * C
        k, pp, qq = witness_data(A, C)
        assert pp > 0 and qq > 0, (A, frac)              # both roots positive
        assert pp ** 2 - 4 * qq >= 0, (A, frac)          # both roots real
        assert k * pp == A, (A, frac)                    # e_1 is the target
        assert k * (pp ** 2 - 2 * qq) == Q, (A, frac)    # the head is the target
        # hence e_2 is the target, exactly
        assert (A ** 2 - k * (pp ** 2 - 2 * qq)) / 2 == C, (A, frac)

# the number of parameters the witness needs grows as the boundary is approached
sizes = [len(witness(F(1), f)) for f in [F(1, 4), F(2, 5), F(49, 100),
                                         F(499, 1000), F(4999, 10000)]]
assert sizes == sorted(sizes) and sizes[-1] > sizes[0], sizes
# and the witness is exact in rationals where the discriminant is a square: `C = A^2/4`
# is two equal parameters
al = [F(1, 2), F(1, 2)]
assert e1(al) == 1 and e2(al) == F(1, 4)


# ---------------------------------------------------------------------------
# 4  the boundary is not attained but is a limit
# ---------------------------------------------------------------------------

for A in [F(1), F(3), F(2, 7)]:
    approach = [e2([A / N] * N) for N in (2, 4, 8, 64, 1024)]
    for i in range(len(approach) - 1):
        assert approach[i] < approach[i + 1]
        assert approach[i + 1] < A ** 2 / 2
    assert A ** 2 / 2 - approach[-1] == A ** 2 / 2048
# no finite head sits on the boundary, at any degree
for al in FAMILIES:
    if al:
        assert 2 * e2(al) != e1(al) ** 2


# ---------------------------------------------------------------------------
# 5  the closure is the target region, so the three-coefficient form is the target
# ---------------------------------------------------------------------------

def in_closure(A, C):
    """Membership in `{a_1 >= 0, 0 <= a_2 <= a_1^2/2}`."""
    return A >= 0 and 0 <= C <= A ** 2 / 2


def attainable(A, C):
    """Membership in the finite head set itself: the open region."""
    return A > 0 and 0 <= C < A ** 2 / 2


for A in [F(0), F(1, 3), F(1), F(5)]:
    for C in [F(-1, 10), F(0), F(1, 100), A ** 2 / 4, A ** 2 / 2 - F(1, 1000),
              A ** 2 / 2, A ** 2 / 2 + F(1, 1000), A ** 2]:
        # the closure adds exactly the boundary segment to the attainable set
        assert in_closure(A, C) == (attainable(A, C) or (A >= 0 and C == A ** 2 / 2)), (A, C)
        # and membership in the closure is the target inequality, given the sign
        # constraints an `IsPF` symbol already satisfies from its `1 x 1` minors
        if A >= 0 and C >= 0:
            assert in_closure(A, C) == (2 * C <= A ** 2), (A, C)

# The consequence, stated as the assertion it is: for a normalized symbol with
# nonnegative coefficients, "the head lies in the closure of the finite heads" and
# "2 a_2 <= a_1^2" are the same condition, so producing three coefficients as limits
# of finite Polya-frequency coefficients is not a weaker demand than the target.
for A in [F(0), F(1, 7), F(1), F(9, 2)]:
    for C in [F(0), F(1, 50), A ** 2 / 3, A ** 2 / 2, A ** 2 / 2 + F(1, 97), A ** 2]:
        assert in_closure(A, C) == (2 * C <= A ** 2)

print("check_finite_head_set.py: PASS")
