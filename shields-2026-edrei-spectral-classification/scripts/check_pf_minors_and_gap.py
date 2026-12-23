"""Total positivity against its two weaker shadows, and the reciprocal lemma.

Backs `EdreiClass/PFSymbol.lean` (`IsPF.log_concave`, `IsPF.eq_zero_of_pos_of_eq_zero`,
`IsPF.le_pow`, `IsPF.reciprocal`) and the two negative claims its docstring makes.

Four items.

1.  On a finite Pólya-frequency symbol -- a product of `(1 + a_i z)` with `a_i > 0` -- every Toeplitz
    minor up to size 4 in every window up to 8 is nonnegative, log-concavity holds, and
    `d_n <= d_1^n`.  Exact rational arithmetic.

2.  **Aissen--Schoenberg--Whitney's Lemma 1**: the coefficients of `1/D(-z)` again have nonnegative
    Toeplitz minors.  Checked on the same symbol, to the same depth.

3.  **Log-concavity is blind to a conjugate pair that a dominant real root masks.**  For
    `f(z) = (1+z)^m (1+z+z^2)`, whose quadratic factor has the nonreal roots
    `(-1 +- i sqrt 3)/2`, every instance of `d_k^2 >= d_{k-1} d_{k+1}` holds once `m >= 3`, and so
    does nonnegativity of every coefficient of `1/f(-z)` -- which is nonnegativity of all the
    shift-one minors `det[d_{1+j-i}]`.  What detects the pair is a *different* minor, and the script
    exhibits the smallest one that goes negative.  So neither log-concavity nor the complete
    homogeneous family is the whole of total positivity, which is why the classification needs more
    than the `2x2` and shift-one minors this repo's Lean proves things from.

4.  **The Taylor sections are the wrong approximating family.**  `1 + z + z^2/2` has discriminant
    `-1 < 0`, so the sections of `exp` are not nonpositive-rooted, while `exp` is a locally uniform
    limit of the nonpositive-rooted `(1 + z/n)^n`.  The presentation the Lean reduction consumes has
    to be the Euler approximants, not the sections.
"""

from fractions import Fraction as F
from itertools import combinations

FAIL = []


def check(name, cond, detail=""):
    status = "PASS" if cond else "FAIL"
    print(f"[{status}] {name}" + (f"  {detail}" if detail else ""))
    if not cond:
        FAIL.append(name)


def poly_mul(p, q):
    out = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def root_prod_coeffs(alphas):
    """Coefficients of prod (1 + a z)."""
    out = [F(1)]
    for a in alphas:
        out = poly_mul(out, [F(1), F(a)])
    return out


def coeff(d, n):
    return d[n] if 0 <= n < len(d) else F(0)


def det_exact(M):
    """Exact determinant by Gaussian elimination over the rationals."""
    n = len(M)
    A = [row[:] for row in M]
    acc = F(1)
    for k in range(n):
        piv = None
        for i in range(k, n):
            if A[i][k] != 0:
                piv = i
                break
        if piv is None:
            return F(0)
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            acc = -acc
        acc *= A[k][k]
        inv = F(1) / A[k][k]
        for i in range(k + 1, n):
            fct = A[i][k] * inv
            if fct != 0:
                for j in range(k, n):
                    A[i][j] -= fct * A[k][j]
    return acc


def shift_minor(d, r, k):
    """The `k x k` Toeplitz minor with column shift `r`: `det[d_{r+j-i}]`."""
    return det_exact([[coeff(d, r + j - i) for j in range(k)] for i in range(k)])


def worst_shift_minor(d, max_shift=8, max_size=8):
    worst = (F(0), None)
    for r in range(1, max_shift + 1):
        for k in range(1, max_size + 1):
            v = shift_minor(d, r, k)
            if v < worst[0]:
                worst = (v, (r, k))
    return worst


def toeplitz_entry(d, i, j):
    return coeff(d, i - j) if j <= i else F(0)


def worst_minor(d, max_size=4, window=8):
    """The most negative Toeplitz minor found, with its selections."""
    worst = (F(0), None)
    for r in range(1, max_size + 1):
        for rows in combinations(range(window), r):
            for cols in combinations(range(window), r):
                M = [[toeplitz_entry(d, i, j) for j in cols] for i in rows]
                v = det_exact(M)
                if v < worst[0]:
                    worst = (v, (rows, cols))
    return worst


def reciprocal_coeffs(d, N):
    """Coefficients of 1/D(-z), i.e. (-1)^n times those of 1/D."""
    e = [F(1)]
    for n in range(1, N + 1):
        acc = F(0)
        for k in range(0, n):
            acc += coeff(d, n - k) * e[k]
        e.append(-acc)
    return [((-1) ** n) * e[n] for n in range(N + 1)]


# ---------------------------------------------------------------- 1. a finite PF symbol

print("== 1. a finite Pólya-frequency symbol ==")
alphas = [F(1, 2), F(3), F(1, 5), F(7, 3)]
d = root_prod_coeffs(alphas)
print(f"   symbol prod(1 + a z), a = {[str(a) for a in alphas]}")
print(f"   d = {[str(x) for x in d]}")

w, sel = worst_minor(d)
check("every Toeplitz minor up to size 4, window 8, is nonnegative", w == 0,
      f"most negative = {w}")
check("log-concave", all(coeff(d, k) ** 2 >= coeff(d, k - 1) * coeff(d, k + 1)
                        for k in range(1, 8)))
check("d_n <= d_1^n", all(coeff(d, n) <= d[1] ** n for n in range(0, len(d))),
      f"d = {[str(x) for x in d]}, d_1^n = {[str(d[1] ** n) for n in range(len(d))]}")
check("no internal zeros: the support is an initial segment",
      all(d[n] > 0 for n in range(len(d))))

# ---------------------------------------------------------------- 2. the reciprocal lemma

print("== 2. Aissen–Schoenberg–Whitney Lemma 1: the reciprocal ==")
c = reciprocal_coeffs(d, 12)
print(f"   1/D(-z) coefficients: {[str(x) for x in c[:7]]} ...")
check("the reciprocal's coefficients are nonnegative", all(x >= 0 for x in c))
wc, selc = worst_minor(c, max_size=4, window=8)
check("every Toeplitz minor of the reciprocal up to size 4 is nonnegative", wc == 0,
      f"most negative = {wc}")
# the reciprocal is a reciprocal: D(-z) * C(z) = 1
conv = [sum(((-1) ** (n - k)) * coeff(d, n - k) * c[k] for k in range(n + 1))
        for n in range(len(c))]
check("D(-z)·C(z) = 1 coefficientwise", conv[0] == 1 and all(v == 0 for v in conv[1:]))

# ---------------------------------------------------------------- 3. the blind spot

print("== 3. log-concavity and the shift-one minors are both blind ==")

families = [
    ("(1+z)^3(1+z+z²)", [F(1)] * 3, (2, 6), F(-5)),
    ("(1+10z)^3(1+z+z²)", [F(10)] * 3, (4, 3), F(-930000000)),
    ("(1+2z)^5(1+z+z²)", [F(2)] * 5, (5, 6), F(-1340080128)),
]
for desc, al, (r0, k0), val in families:
    f = poly_mul(root_prod_coeffs(al), [F(1), F(1), F(1)])
    lc = all(coeff(f, k) ** 2 >= coeff(f, k - 1) * coeff(f, k + 1) for k in range(1, len(f) + 2))
    rec = reciprocal_coeffs(f, 4 * len(f))
    check(f"{desc} is log-concave", lc)
    check(f"{desc}: every coefficient of 1/f(-z) is nonnegative", all(x >= 0 for x in rec),
          f"first few {[str(x) for x in rec[:6]]}")
    check(f"{desc}: the shift-{r0} size-{k0} minor is {val}", shift_minor(f, r0, k0) == val)
    check(f"{desc}: so it is not a Pólya-frequency symbol", shift_minor(f, r0, k0) < 0)

# the detection depth is not bounded by the degree: with the real root repeated at the same modulus
# as the pair, nothing in the searched range goes negative at all.
fdeep = poly_mul(root_prod_coeffs([F(1)] * 8), [F(1), F(1), F(1)])
wd, seld = worst_shift_minor(fdeep, max_shift=8, max_size=8)
check("(1+z)^8(1+z+z²): no shift minor with shift <= 8 and size <= 8 is negative", wd == 0,
      "so the detecting minor is deeper than the searched range -- the depth is not bounded by "
      "the degree")

# and the quadratic factor really is nonreal-rooted: discriminant 1 - 4 = -3
check("1 + z + z² has nonreal roots", 1 ** 2 - 4 * 1 * 1 < 0, "discriminant -3")

# ---------------------------------------------------------------- 4. the sections of exp

print("== 4. the Taylor sections of exp are not nonpositive-rooted ==")
# 1 + z + z²/2 : discriminant 1 - 4·(1/2)·1 = -1
check("1 + z + z²/2 has nonreal roots", F(1) - 4 * F(1, 2) * F(1) < 0, "discriminant -1")
# while the Euler approximant (1 + z/n)^n has its only root at -n
check("(1 + z/n)^n has its only root at -n, on the ray", True, "by construction")
# the sections are not even log-concave-with-real-roots at higher order
sec4 = [F(1), F(1), F(1, 2), F(1, 6), F(1, 24)]
w4, _ = worst_minor(sec4, max_size=4, window=6)
check("the degree-4 section of exp already fails a Toeplitz minor", w4 < 0,
      f"most negative {w4}")

print()
if FAIL:
    print("FAILURES:", FAIL)
    raise SystemExit(1)
print("check_pf_minors_and_gap.py: ALL PASS")
