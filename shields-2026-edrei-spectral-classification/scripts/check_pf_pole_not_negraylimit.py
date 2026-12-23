"""Why `IsPF d` alone cannot give `IsNegRayLimit` of the generating function.

`EdreiClass/SchoenbergGrowth.lean` defines `IsNegRayLimit f` as a locally uniform limit
of polynomials whose roots lie on the closed negative ray, and proves every member
entire (`IsNegRayLimit.differentiable`).  A locally uniform limit of polynomials on all
of the plane is entire, so membership forces entirety.

A Polya-frequency sequence need not have an entire generating function.  The pure-pole
symbol d_n = b^n is totally positive to every order and generates 1/(1 - b z), which has
a pole at z = 1/b.  So the implication

    IsPF d  ->  IsNegRayLimit (z |-> sum_n d_n z^n)

is FALSE, and the finite-to-infinite passage needs an entirety hypothesis (or must be
stated in a coordinate where the poles have become zeros).

Total positivity of the pure-pole symbol is checked two ways with different failure
modes: every Toeplitz minor evaluated exactly, and the rank-one scaling identity that
explains why they all vanish or stay positive.
"""

from fractions import Fraction
from itertools import combinations


def toeplitz_lower(d, n):
    """The matrix of `Shields.toeplitzLower`: entry (i,j) is d_{i-j} for j <= i, else 0."""
    return [[d(i - j) if j <= i else Fraction(0) for j in range(n)] for i in range(n)]


def det(mat):
    """Exact fraction-free-enough determinant by Gaussian elimination over Fraction."""
    m = [row[:] for row in mat]
    n = len(m)
    sign = 1
    for c in range(n):
        piv = next((r for r in range(c, n) if m[r][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            m[c], m[piv] = m[piv], m[c]
            sign = -sign
        for r in range(c + 1, n):
            if m[r][c] != 0:
                f = m[r][c] / m[c][c]
                for k in range(c, n):
                    m[r][k] -= f * m[c][k]
    out = Fraction(sign)
    for c in range(n):
        out *= m[c][c]
    return out


def all_minors_nonneg(mat, max_size):
    """Every minor of every size up to max_size, exactly.  Returns (count, worst)."""
    n = len(mat)
    count = 0
    worst = None
    for r in range(1, min(max_size, n) + 1):
        for rows in combinations(range(n), r):
            for cols in combinations(range(n), r):
                v = det([[mat[i][j] for j in cols] for i in rows])
                count += 1
                if worst is None or v < worst:
                    worst = v
                assert v >= 0, f"negative minor size {r} rows {rows} cols {cols}: {v}"
    return count, worst


print("the pure-pole symbol d_n = b^n is totally positive")
N = 8
total = 0
for b in [Fraction(1, 2), Fraction(1, 3), Fraction(2), Fraction(7, 5)]:
    d = lambda k, b=b: b ** k
    M = toeplitz_lower(d, N)
    cnt, worst = all_minors_nonneg(M, N)
    total += cnt
    # Angle two, a different failure mode: the nonzero pattern is a rank-one scaling of
    # the all-ones lower-triangular matrix, whose minors are 0 or 1, so every minor of M
    # is a nonnegative power of b times 0 or 1.
    L = [[Fraction(1) if j <= i else Fraction(0) for j in range(N)] for i in range(N)]
    for r in range(1, N + 1):
        for rows in combinations(range(N), r):
            for cols in combinations(range(N), r):
                dl = det([[L[i][j] for j in cols] for i in rows])
                assert dl in (Fraction(0), Fraction(1)), (rows, cols, dl)
                scale = b ** (sum(rows) - sum(cols))
                dm = det([[M[i][j] for j in cols] for i in rows])
                assert dm == scale * dl, (b, rows, cols, dm, scale * dl)
    print(f"  b = {b}: {cnt} minors up to size {N}, all >= 0, min {worst};"
          f" rank-one scaling identity agrees on every one")
print(f"  {total} exact minors, no negative")

print("its generating function has a pole, so it is not entire")
for b in [Fraction(1, 2), Fraction(1, 3), Fraction(2), Fraction(7, 5)]:
    # partial sums equal the closed form inside the disc, exactly
    for z in [Fraction(0), Fraction(1, 7), -Fraction(1, 3), Fraction(1, 9)]:
        if abs(z * b) >= 1:
            continue
        closed = Fraction(1) / (1 - b * z)
        s = sum((b ** k) * (z ** k) for k in range(400))
        assert abs(s - closed) < Fraction(1, 10 ** 40), (b, z, s, closed)
    # and it blows up at the pole 1/b
    pole = Fraction(1) / b
    vals = [abs(Fraction(1) / (1 - b * (pole * (1 - Fraction(1, 10 ** e)))))
            for e in range(1, 7)]
    assert all(vals[i] < vals[i + 1] for i in range(len(vals) - 1)), vals
    assert vals[-1] > 10 ** 5, vals
    print(f"  b = {b}: sum_k b^k z^k = 1/(1 - b z) exactly on the disc;"
          f" |f| -> oo at z = {pole} (reaches {float(vals[-1]):.3g})")

print("a mixed symbol with both a zero and a pole is PF and still not entire")
# (1 + a z)/(1 - b z) has coefficients d_0 = 1, d_n = b^{n-1}(a + b) for n >= 1
for a, b in [(Fraction(1, 2), Fraction(1, 3)), (Fraction(3), Fraction(1, 5))]:
    def d(k, a=a, b=b):
        return Fraction(1) if k == 0 else (b ** (k - 1)) * (a + b)
    M = toeplitz_lower(d, 7)
    cnt, worst = all_minors_nonneg(M, 7)
    assert worst >= 0
    print(f"  a = {a}, b = {b}: {cnt} minors, all >= 0, min {worst}; pole at z = {1/b}")


print("and the truncation route to finite approximants fails on the friendliest symbol")
# e^z is entire and Polya-frequency, so the pole obstruction above does not apply to it.
# Its truncations are nevertheless not Polya-frequency at any degree tested, so they are
# not the finite PF polynomials `isNegRayLimit_of_isFinitePFPoly` asks for.
import math

def first_negative_minor(d, N):
    M = toeplitz_lower(d, N)
    for r in range(1, N + 1):
        for rows in combinations(range(N), r):
            for cols in combinations(range(N), r):
                v = det([[M[i][j] for j in cols] for i in rows])
                if v < 0:
                    return r, rows, cols, v
    return None

for n in [2, 3, 4, 5]:
    def d(k, n=n):
        return Fraction(1, math.factorial(k)) if k <= n else Fraction(0)
    bad = first_negative_minor(d, 2 * n + 3)
    assert bad is not None, f"truncation of e^z at degree {n} showed no negative minor"
    r, rows, cols, v = bad
    print(f"  sum_(k<={n}) z^k/k! : negative minor of size {r} at rows {rows} cols {cols},"
          f" value {v}")
print("  so truncating a Polya-frequency symbol does not produce finite PF approximants,")
print("  and the finite-to-infinite passage cannot be built from truncations.")

print("conclusion")
print("  IsPF d does NOT imply IsNegRayLimit of the generating function:")
print("  membership forces entirety (IsNegRayLimit.differentiable) and a PF symbol")
print("  may carry poles.  The finite-to-infinite passage needs entirety as a")
print("  hypothesis, or a coordinate in which the poles are zeros.  Truncation does not")
print("  supply the approximants either, so the surviving gap is Edrei's own")
print("  convergence theorem and not a normal-families exercise.")
print("ALL PASS")
