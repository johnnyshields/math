r"""Paper appendix B (Rational endpoint-order combinatorics) -- app:rational-combinatorics.

Sharp hypothesis for the identical vanishing of the staircase determinant.

thm:classification(3) and the phase table currently assert

    D is rational, R = max(a,b)  ==>  cD_{n,k} == 0  for k > R,

with no hypothesis on n.  prop:app-cutoff proves it under the extra "n >= k".
The claim is FALSE without a hypothesis on n, and the sharp condition is

    cD_{n,k} == 0   <==>   k > R  AND  n > b .

Reason: cD_{n,k}(p) = s_{(n^k)}(X_p | beta_1,...,beta_b), a supersymmetric
Schur function in R even and b odd variables, which by the Berele-Regev hook
criterion is nonzero exactly when lambda_{R+1} <= b.  For lambda = (n^k),
lambda_{R+1} = n if k >= R+1 and 0 otherwise, so nonvanishing <==> k <= R or
n <= b.  Note n >= k > R >= b already forces n > b, so the paper's "n >= k"
is sound but not sharp; and for n < k the unqualified claim fails.

This script checks the equivalence directly from the definition
cD_{n,k}(p) = det[c_{k+j-i}(p)]_{i,j=0}^{n-1},  c_0 = 1, c_m = p d_m,
over a range of rational symbols and of (n,k) INCLUDING n < k.
Exact rational/symbolic arithmetic throughout.
"""
import sympy as sp

p, z = sp.symbols('p z')


def dcoeffs(alphas, betas, N):
    """Taylor coefficients d_0..d_N of D(z) = prod(1+a z)/prod(1-b z)."""
    D = sp.prod([(1 + a * z) for a in alphas]) / sp.prod([(1 - b * z) for b in betas])
    ser = sp.series(D, z, 0, N + 1).removeO()
    P = sp.Poly(sp.expand(ser), z)
    return [sp.nsimplify(P.coeff_monomial(z ** i)) for i in range(N + 1)]


def cD(alphas, betas, n, k):
    """cD_{n,k}(p) = det[c_{k+j-i}]_{i,j=0}^{n-1}, an n x n determinant."""
    d = dcoeffs(alphas, betas, n + k + 2)

    def c(m):
        if m < 0:
            return sp.Integer(0)
        if m == 0:
            return sp.Integer(1)
        return p * d[m]

    M = sp.Matrix(n, n, lambda i, j: c(k + j - i))
    return sp.expand(M.det())


CASES = [
    ([1], [2]),                 # a=1 b=1  R=1
    ([1, 2], [3]),              # a=2 b=1  R=2
    ([1], [2, 3]),              # a=1 b=2  R=2
    ([1, 2], [3, 5]),           # a=2 b=2  R=2
    ([1, 2, 3], [5, 7]),        # a=3 b=2  R=3
    ([2], []),                  # a=1 b=0  R=1   (polynomial symbol)
    ([2, 3], []),               # a=2 b=0  R=2
    ([], [2, 3]),               # a=0 b=2  R=2
]

NMAX, KMAX = 6, 6
bad_paper, bad_sharp, witnesses = [], [], []

for alphas, betas in CASES:
    a, b = len(alphas), len(betas)
    R = max(a, b)
    for n in range(1, NMAX + 1):
        for k in range(1, KMAX + 1):
            vanishes = sp.simplify(cD(alphas, betas, n, k)) == 0
            paper = (k > R)                      # as written at thm:classification(3)
            sharp = (k > R and n > b)            # proposed replacement
            if vanishes != paper:
                bad_paper.append((a, b, R, n, k, vanishes, paper))
                if n < k and not vanishes:
                    witnesses.append((a, b, R, n, k))
            if vanishes != sharp:
                bad_sharp.append((a, b, R, n, k, vanishes, sharp))

print(f"tested {len(CASES)} symbols, 1 <= n <= {NMAX}, 1 <= k <= {KMAX}")
print()
print(f"claim as written  (k > R):            {len(bad_paper)} mismatches")
for row in bad_paper[:12]:
    a, b, R, n, k, v, c_ = row
    print(f"   a={a} b={b} R={R} n={n} k={k}: vanishes={v}, claim says {c_}")
print()
print(f"proposed sharp    (k > R and n > b):  {len(bad_sharp)} mismatches")
for row in bad_sharp[:12]:
    print("   ", row)

print()
print("explicit counterexample to the unqualified claim:")
al, be = [1], [2, 3]
a, b, R = 1, 2, 2
n, k = 2, 5
val = sp.factor(cD(al, be, n, k))
print(f"   a={a}, b={b}, R={R}; n={n} < k={k}, k > R but n = b, so n > b FAILS")
print(f"   cD_{{{n},{k}}}(p) = {val}   (not identically zero)")
assert val != 0

assert not bad_sharp, "the sharp criterion failed somewhere"
assert bad_paper, "expected the unqualified claim to fail somewhere"
print()
print("VERDICT: cD_{n,k} == 0  <==>  k > R and n > b.")
print("The unqualified 'k > R' is false whenever n <= b (necessarily n < k there).")
print("Under the standing convention n >= k the paper's claim is sound, since")
print("n >= k > R >= b forces n > b -- but the phase table states no such")
print("convention, and 'n > b' is both sharp and matches thm:hook's own form.")
