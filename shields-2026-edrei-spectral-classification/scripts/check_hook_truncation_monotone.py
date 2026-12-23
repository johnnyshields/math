r"""Paper section 3 (Rectangular hook classification) -- thm:hook.

One question, on the last step of the proof.

For finite a and b with gamma = 0, the supertableau expansion settles the
criterion.  The infinite case is closed by truncating to finitely many
parameters, and the step that carries positivity back from the truncation to
the full symbol is a MONOTONICITY: the truncation is the specialization
sending the omitted parameters to zero, and

    Delta_{n,k} = s_{(k^n)}(rho_D)

is a polynomial in the alpha_i and beta_j with nonnegative coefficients, so it
cannot decrease when a parameter is switched on.

Q1  The finite hook criterion itself: for gamma = 0, Delta_{n,k} > 0 exactly
    when k <= a or n <= b, and Delta_{n,k} = 0 otherwise.
Q2  Monotonicity: switching a parameter from 0 to a positive value never
    decreases Delta_{n,k}, in either family.
Q3  The truncation step as the proof uses it: with a = oo (modeled by taking
    more numerator parameters than k), a truncation retaining N >= max(n,k)
    parameters is already positive, and the full value dominates it.

All arithmetic exact (sympy Rational).
"""

from sympy import Rational, Matrix, symbols, Poly, prod, simplify

def coeffs(alphas, betas, N):
    """Taylor coefficients d_0..d_N of prod(1+a z)/prod(1-b z), gamma = 0."""
    z = symbols("z")
    num = prod([1 + a * z for a in alphas]) if alphas else 1
    series = num
    for b in betas:
        # 1/(1-b z) truncated at degree N
        series = series * sum((b * z) ** m for m in range(N + 1))
    p = Poly(series, z)
    return [p.coeff_monomial(z ** m) if m > 0 else p.coeff_monomial(1)
            for m in range(N + 1)]

def Delta(alphas, betas, n, k):
    """det[d_{k+j-i}]_{i,j=0}^{n-1}, with d_m = 0 for m < 0."""
    d = coeffs(alphas, betas, k + n + 2)
    def dm(m):
        return Rational(0) if m < 0 else d[m]
    return Matrix(n, n, lambda i, j: dm(k + j - i)).det()

def report(tag, ok):
    print("  %-4s %s" % ("PASS" if ok else "FAIL", tag))
    assert ok, tag

print("Q1  finite hook criterion, gamma = 0")
A = [Rational(1, 2), Rational(1, 3), Rational(1, 5)]     # a = 3
B = [Rational(1, 7), Rational(1, 11)]                    # b = 2
for n in range(1, 6):
    for k in range(1, 6):
        v = Delta(A[:], B[:], n, k)
        expect_pos = (k <= len(A)) or (n <= len(B))
        report("n=%d k=%d  Delta=%s  criterion says %s"
               % (n, k, v, "positive" if expect_pos else "zero"),
               (v > 0) if expect_pos else (v == 0))

print("Q2  monotone in each parameter (0 -> positive never decreases)")
base_A, base_B = [Rational(1, 2)], [Rational(1, 7)]
for n in range(1, 5):
    for k in range(1, 5):
        v0 = Delta(base_A[:], base_B[:], n, k)
        vA = Delta(base_A + [Rational(1, 3)], base_B[:], n, k)
        vB = Delta(base_A[:], base_B + [Rational(1, 11)], n, k)
        report("n=%d k=%d  add alpha: %s >= %s" % (n, k, vA, v0), vA >= v0)
        report("n=%d k=%d  add beta:  %s >= %s" % (n, k, vB, v0), vB >= v0)

print("Q3  the truncation step of the proof")
# a = oo modeled by a long numerator family; truncation keeps the first N.
full_A = [Rational(1, m) for m in range(2, 12)]          # ten parameters
full_B = [Rational(1, 13)]                               # b = 1
n, k = 4, 3
for N in range(1, len(full_A) + 1):
    trunc = Delta(full_A[:N], full_B[:], n, k)
    full = Delta(full_A[:], full_B[:], n, k)
    if N >= max(n, k):
        report("N=%d >= max(n,k)=%d: truncation positive" % (N, max(n, k)), trunc > 0)
    report("N=%d: full >= truncation" % N, full >= trunc)
report("full symbol positive at n=%d k=%d" % (n, k), Delta(full_A, full_B, n, k) > 0)

print("\nALL CHECKS PASSED")
