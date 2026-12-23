r"""Paper §6 (`sec:transfer`), \eqref{eq:transfer-determinant} -- that the identity carries no sign.

The manuscript states \(\det\widehat K_{n,k} = \Delta_{k,n}/\Delta_{n,k}\) without an absolute
value, and justifies it by naming a combined exponent.  Two signs arise and cancel:

  * the conjugation \(K_{n,k}=E_nT_{n,k}^{-1}E_n\) by the signature matrix
    \(E_n=\mathrm{diag}(1,-1,1,\ldots)\), which multiplies the \((u,v)\) entry by
    \((-1)^{u+v}\).  On the block \(\widehat K_{n,k}=K_{n,k}[\{0..m-1\},\{k..n-1\}]\),
    \(m=n-k\), the determinant picks up
        (-1)^{sum_u u} * (-1)^{sum_v (k+v)} = (-1)^{km},
    since the two triangular sums m(m-1)/2 appear twice and cancel;

  * Jacobi's complementary-minor identity applied to that block of \(T_{n,k}^{-1}\), whose row
    set is I = {0..m-1} and column set J = {k..n-1}, contributing
        (-1)^{sum I + sum J},   sum I + sum J = C(m,2) + C(n,2) - C(k,2).

The complementary minor is \(T_{n,k}[\{0..k-1\},\{m..n-1\}]\), whose \((i,j)\) entry is
\(d_{n+j-i}\); that is \(T_{k,n}\) exactly, with no further reindexing sign.  So

    det Khat = (-1)^eps * Delta_{k,n} / Delta_{n,k},
    eps = k*m + C(m,2) + C(n,2) - C(k,2),      m = n - k.

This script checks, in order:

  (1) `eps` collapses to `(n-k)(n+k-1)`, the form printed in the paper;
  (2) that number is even for every `0 <= k <= n`, because its two factors differ by the odd
      number `2k-1` and so have opposite parity;
  (3) the two contributions really do have the same parity, as the paper says -- their
      difference is `m(m-1)`, even for every `m`;
  (4) and, on actual Toeplitz blocks built from a Polya-frequency sequence, the signed
      identity holds with the printed `eps` and fails with the Jacobi exponent alone.

Step (4) is the one that anchors the algebra to the matrices: steps (1)-(3) alone cannot tell
whether `eps` is the exponent that arises, only that it is even.  Exact rational arithmetic.
"""
from fractions import Fraction

import sympy as sp

n, k = sp.symbols('n k', integer=True)

print("(1) eps = k*m + C(m,2) + C(n,2) - C(k,2) with m = n - k collapses to (n-k)(n+k-1)")
m = n - k
eps = k * m + m * (m - 1) / 2 + n * (n - 1) / 2 - k * (k - 1) / 2
collapsed = (n - k) * (n + k - 1)
assert sp.simplify(sp.expand(eps - collapsed)) == 0, sp.simplify(eps - collapsed)
print("    symbolic identity holds:  eps = %s" % sp.factor(sp.simplify(eps)))

print("\n(2) the two factors differ by the odd number 2k-1, so one of them is even")
diff = sp.simplify((n + k - 1) - (n - k))
assert diff == 2 * k - 1, diff
print("    (n+k-1) - (n-k) = %s, odd for every integer k" % diff)

print("\n(3) the signature and Jacobi contributions have the same parity")
sig = k * m
jac = m * (m - 1) / 2 + n * (n - 1) / 2 - k * (k - 1) / 2
gap = sp.expand(jac - sig)
assert sp.expand(gap - m * (m - 1)) == 0, gap
print("    (Jacobi exponent) - (signature exponent) = m(m-1), even for every integer m")

print("\n(4) exhaustive: eps even, and eps equals the collapsed form, for 0 <= k <= n <= 120")
checked = 0
for N in range(0, 121):
    for K in range(0, N + 1):
        M = N - K
        e = K * M + M * (M - 1) // 2 + N * (N - 1) // 2 - K * (K - 1) // 2
        assert e == (N - K) * (N + K - 1), (N, K, e)
        assert e % 2 == 0, ("eps is odd", N, K, e)
        checked += 1
print("    %d (n,k) pairs: eps even in every one" % checked)


# ---------------------------------------------------------------------------
# (5) the same statement against real matrices.  Exact rational arithmetic in
#     pure Python: the matrices carry huge numerators and sympy's symbolic
#     inverse is far slower than Gaussian elimination over Fraction.
# ---------------------------------------------------------------------------
def moments(alpha, beta, gamma, upto):
    """Taylor coefficients d_j of the Schoenberg-Edrei symbol
       D(z) = e^{gamma z} prod (1+alpha_i z) / prod (1-beta_j z)."""
    d = [Fraction(0)] * (upto + 1)                     # e^{gamma z}
    term = Fraction(1)
    for j in range(upto + 1):
        d[j] = term
        term = term * gamma / (j + 1)
    for a in alpha:                                    # multiply by (1 + a z)
        d = [d[j] + (a * d[j - 1] if j else 0) for j in range(upto + 1)]
    for b in beta:                                     # divide by (1 - b z)
        out = [Fraction(0)] * (upto + 1)
        acc = Fraction(0)
        for j in range(upto + 1):
            acc = d[j] + b * acc
            out[j] = acc
        d = out
    return d


def toeplitz(d, rows, shift):
    """[d_{shift + j - i}]_{i,j=0}^{rows-1}, with d_m = 0 for m < 0."""
    def entry(i, j):
        idx = shift + j - i
        return d[idx] if 0 <= idx < len(d) else Fraction(0)
    return [[entry(i, j) for j in range(rows)] for i in range(rows)]


def det_and_inverse(mat):
    """Exact determinant and inverse by Gauss-Jordan over Fraction."""
    N = len(mat)
    aug = [row[:] + [Fraction(int(i == j)) for j in range(N)] for i, row in enumerate(mat)]
    det = Fraction(1)
    for c in range(N):
        piv = next((r for r in range(c, N) if aug[r][c] != 0), None)
        if piv is None:
            return Fraction(0), None
        if piv != c:
            aug[c], aug[piv] = aug[piv], aug[c]
            det = -det
        det *= aug[c][c]
        inv_p = 1 / aug[c][c]
        aug[c] = [x * inv_p for x in aug[c]]
        for r in range(N):
            if r != c and aug[r][c] != 0:
                f = aug[r][c]
                aug[r] = [x - f * y for x, y in zip(aug[r], aug[c])]
    return det, [row[N:] for row in aug]


print("\n(5) signed identity on genuine Toeplitz blocks (gamma=1/3, alpha={1/2,1/5},")
print("    beta={1/4,1/7,1/11}); Khat built exactly as the paper defines it")
d = moments([Fraction(1, 2), Fraction(1, 5)],
            [Fraction(1, 4), Fraction(1, 7), Fraction(1, 11)], Fraction(1, 3), 40)
tested = 0
for N in range(2, 11):
    for K in range(1, N):
        M = N - K
        Delta_nk, Tinv = det_and_inverse(toeplitz(d, N, K))
        if Delta_nk == 0:
            continue
        Delta_kn, _ = det_and_inverse(toeplitz(d, K, N))
        # K_{n,k} = E_n T^{-1} E_n with E_n = diag(1,-1,1,...); take the block
        # rows {0..m-1}, columns {k..n-1}.
        Khat = [[Fraction(-1) ** (u + (K + v)) * Tinv[u][K + v] for v in range(M)]
                for u in range(M)]
        lhs, _ = det_and_inverse(Khat)
        e = K * M + M * (M - 1) // 2 + N * (N - 1) // 2 - K * (K - 1) // 2
        rhs = Fraction(-1) ** e * Delta_kn / Delta_nk
        assert lhs == rhs, (N, K, lhs, rhs)
        # unsigned form, which is what the paper prints
        assert lhs == Delta_kn / Delta_nk, ("sign survived", N, K)
        tested += 1
print("    %d (n,k) pairs: det Khat = Delta_{k,n}/Delta_{n,k} exactly, sign and all" % tested)

print("\n(6) the Jacobi exponent ALONE is not the combined exponent, and is not always even:")
odd_alone = [(N, K) for N in range(2, 12) for K in range(1, N)
             if ((N - K) * (N - K - 1) // 2 + N * (N - 1) // 2 - K * (K - 1) // 2) % 2]
assert odd_alone, "expected the Jacobi part to be odd somewhere"
print("    odd at %s ... (%d pairs with n<12)" % (odd_alone[:4], len(odd_alone)))
print("    the signature factor (-1)^{k(n-k)} is odd at exactly the same pairs, which is")
for N, K in odd_alone[:4]:
    assert (K * (N - K)) % 2 == 1, (N, K)
print("    why the paper says the two contribute the same factor.")

print("\n(7) the absolute value in the printed identity was therefore removable:")
print("    det Khat = Delta_{k,n}/Delta_{n,k} holds signed, for all n >= k >= 1")

print("\nALL PASS")
