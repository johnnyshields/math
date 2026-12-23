r"""Paper \S3 (`thm:mobius-rigidity`) -- the alphabet the three Schur functions are read in.

In the remaining case of the rigidity proof the symbol has one numerator factor, at least two
denominator factors, and no Plancherel part:

    D(z) = (1 + alpha z) / prod_{j=1}^{b} (1 - beta_j z),      b >= 2,  gamma = 0,

and the proof evaluates the second staircase's leading coefficient as

    d_n^2 - d_{n-1} d_{n+1} = s_{(n,n)} + alpha s_{(n,n-1)} + alpha^2 s_{(n-1,n-1)} > 0.

Two sentences earlier the ambient specialization is \(\rho_D\).  This script checks which
alphabet makes the identity true:

  (1) at \(\rho_\beta\) -- the beta variables alone -- it is an identity, for every b >= 2 and
      every n;
  (2) at \(\rho_D\) -- the full specialization, which also carries alpha as an odd variable --
      it is false;
  (3) each of the three terms is strictly positive at \(\rho_\beta\) once b >= 2, since each
      partition has at most two rows, so the sum is positive as the proof concludes;
  (4) at b = 1 the first two terms vanish, which is why the case split needs "at least two
      denominator factors".

Exact rational arithmetic throughout.
"""
from fractions import Fraction
from itertools import combinations_with_replacement


def complete_h(beta, upto):
    """h_m(beta_1..beta_b) for m = 0..upto, by the generating function 1/prod(1-beta_j z)."""
    h = [Fraction(0)] * (upto + 1)
    h[0] = Fraction(1)
    for b in beta:
        acc = Fraction(0)
        out = [Fraction(0)] * (upto + 1)
        for m in range(upto + 1):
            acc = h[m] + b * acc
            out[m] = acc
        h = out
    return h


def moments_full(alpha, beta, upto):
    """d_m for D(z) = (1 + alpha z) / prod (1 - beta_j z)."""
    h = complete_h(beta, upto)
    return [h[m] + (alpha * h[m - 1] if m else Fraction(0)) for m in range(upto + 1)]


def schur_two_row(lam, x):
    """s_{(l1,l2)}(x) by Jacobi-Trudi:  h_{l1} h_{l2} - h_{l1+1} h_{l2-1}."""
    l1, l2 = lam
    h = complete_h(x, l1 + 2)

    def H(m):
        return h[m] if 0 <= m <= l1 + 1 else Fraction(0)
    return H(l1) * H(l2) - H(l1 + 1) * H(l2 - 1)


def schur_two_row_super(lam, beta, alpha_odd):
    """s_{(l1,l2)}(beta | alpha) by the supersymmetric branching formula, i.e. Jacobi-Trudi in
       the complete functions of the full specialization rho_D."""
    l1, l2 = lam
    d = moments_full(alpha_odd, beta, l1 + 2)

    def H(m):
        return d[m] if 0 <= m <= l1 + 1 else Fraction(0)
    return H(l1) * H(l2) - H(l1 + 1) * H(l2 - 1)


ALPHA = Fraction(3, 7)
CASES = [
    [Fraction(1, 2), Fraction(1, 5)],
    [Fraction(1, 3), Fraction(1, 4), Fraction(1, 11)],
    [Fraction(2, 3), Fraction(1, 9), Fraction(1, 13), Fraction(1, 17)],
]

print("(1) the identity holds with the three Schur functions read at rho_beta")
checked = 0
for beta in CASES:
    d = moments_full(ALPHA, beta, 40)
    for n in range(2, 16):
        lhs = d[n] ** 2 - d[n - 1] * d[n + 1]
        rhs = (schur_two_row((n, n), beta)
               + ALPHA * schur_two_row((n, n - 1), beta)
               + ALPHA ** 2 * schur_two_row((n - 1, n - 1), beta))
        assert lhs == rhs, (len(beta), n, lhs, rhs)
        checked += 1
print("    %d (b, n) pairs, b in {2,3,4}, n = 2..15: exact equality" % checked)

print("\n(2) the same three Schur functions read at rho_D do NOT satisfy it")
bad = []
for beta in CASES:
    d = moments_full(ALPHA, beta, 40)
    for n in range(2, 8):
        lhs = d[n] ** 2 - d[n - 1] * d[n + 1]
        rhs = (schur_two_row_super((n, n), beta, ALPHA)
               + ALPHA * schur_two_row_super((n, n - 1), beta, ALPHA)
               + ALPHA ** 2 * schur_two_row_super((n - 1, n - 1), beta, ALPHA))
        if lhs != rhs:
            bad.append((len(beta), n))
assert bad, "expected the rho_D reading to fail"
print("    fails at (b, n) = %s ... (%d of the 18 pairs tested)" % (bad[:5], len(bad)))
print("    e.g. b=2, n=2: lhs = %s, rhs = %s"
      % (moments_full(ALPHA, CASES[0], 6)[2] ** 2
         - moments_full(ALPHA, CASES[0], 6)[1] * moments_full(ALPHA, CASES[0], 6)[3],
         schur_two_row_super((2, 2), CASES[0], ALPHA)
         + ALPHA * schur_two_row_super((2, 1), CASES[0], ALPHA)
         + ALPHA ** 2 * schur_two_row_super((1, 1), CASES[0], ALPHA)))

print("\n(3) at rho_beta with b >= 2 each of the three terms is strictly positive")
for beta in CASES:
    for n in range(2, 10):
        for lam in [(n, n), (n, n - 1), (n - 1, n - 1)]:
            v = schur_two_row(lam, beta)
            assert v > 0, (len(beta), lam, v)
print("    all three partitions have at most two rows, so b >= 2 suffices: positive throughout")

print("\n(4) at b = 1 the two-row Schur functions vanish, so the case split is needed")
one = [Fraction(1, 2)]
for n in range(2, 8):
    assert schur_two_row((n, n), one) == 0, n
    assert schur_two_row((n, n - 1), one) == 0, n
print("    s_{(n,n)}(beta_1) = s_{(n,n-1)}(beta_1) = 0 for n = 2..7")

print("\nALL PASS")
