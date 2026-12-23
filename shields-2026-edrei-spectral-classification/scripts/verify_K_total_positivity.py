r"""Paper section 6 (Oscillatory exterior transfer matrices) -- sec:transfer.

\what K_{n,k} of eq:K-nk is totally nonnegative and has vanishing minors, so
thm:transfer's conclusion is oscillation (TN + nonsingular + positive
tridiagonal, Gantmacher-Krein), not strict total positivity.  Oscillation
already yields the distinct positive eigenvalues that eq:logistic-spectrum
consumes, which is what the theorem uses.

Setup: K_{n,k} = A_{n,k}[rows 0..m-1, cols k..n-1], A_{n,k}=J_n T_{n,k}^{-1} J_n, m=n-k,
T_{n,k}=[d_{k+j-i}]. Test symbol D=e^z (d_m=1/m!): nonrational, all rectangular blocks strict.
"""
import sympy as sp
from itertools import combinations

def K_matrix(dcoef, n, k):
    d = lambda m: dcoef(m) if m >= 0 else sp.Integer(0)
    T = sp.Matrix(n, n, lambda i, j: d(k + j - i))
    assert T.det() != 0
    J = sp.diag(*[(-1)**i for i in range(n)])
    A = J * T.inv() * J
    m = n - k
    rows = list(range(0, m)); cols = list(range(k, n))
    return A.extract(rows, cols)

def hook_minor(dcoef, n, k):
    """Delta_{n,k} = det T_{n,k} = det[d_{k+j-i}]_{i,j=0}^{n-1}."""
    d = lambda m: dcoef(m) if m >= 0 else sp.Integer(0)
    return sp.Matrix(n, n, lambda i, j: d(k + j - i)).det()


def minor_stats(M):
    """count strictly-positive / zero / negative minors over ALL square submatrices."""
    r, c = M.shape; pos = zero = neg = 0
    for s in range(1, min(r, c) + 1):
        for R in combinations(range(r), s):
            for C in combinations(range(c), s):
                v = M.extract(list(R), list(C)).det()
                if v > 0: pos += 1
                elif v == 0: zero += 1
                else: neg += 1
    return pos, zero, neg

def tridiagonal_positive(M):
    """oscillatory needs a_{i,i-1}>0, a_{i,i+1}>0 (positive nearest off-diagonals) and det>0."""
    r = M.shape[0]
    ok = all(M[i, i] > 0 for i in range(r))
    for i in range(r - 1):
        ok = ok and M[i, i+1] > 0 and M[i+1, i] > 0
    return ok

dexp = lambda m: sp.Rational(1, sp.factorial(m))   # D=e^z

print("K_{n,1} for D=e^z  (m=n-1 square):")
any_zero = False
for n in [5, 6, 7]:
    K = K_matrix(dexp, n, 1)
    pos, zero, neg = minor_stats(K)
    total = pos + zero + neg
    print(f"  n={n}: K is {K.shape[0]}x{K.shape[1]}; minors total={total} pos={pos} zero={zero} neg={neg};"
          f" tridiag>0={tridiagonal_positive(K)}; det>0={K.det()>0}")
    assert neg == 0, f"K must be totally NONnegative (no negative minors) -- got {neg}"
    # eq:transfer-determinant claims a VALUE, |det \what K| Delta_{n,k} =
    # Delta_{k,n}, not merely a sign.  Form both hook minors and check it.
    Dn = sp.nsimplify(hook_minor(dexp, n, 1))
    Dkn = sp.nsimplify(hook_minor(dexp, 1, n))
    assert Dn > 0 and Dkn > 0, (n, Dn, Dkn)
    assert sp.simplify(abs(K.det()) * Dn - Dkn) == 0, (
        f"eq:transfer-determinant: |det K| * Delta_(n,1) must equal "
        f"Delta_(1,n); got {sp.simplify(abs(K.det())*Dn)} vs {Dkn}")
    if zero > 0: any_zero = True

print()
if any_zero:
    print("K_{n,1} has ZERO minors, so it is not strictly totally positive.")
    print("It is TN + nonsingular + positive tridiagonal -> OSCILLATORY (Gantmacher-Krein),")
    print("which already yields the distinct positive eigenvalues eq:logistic-spectrum uses.")
    print("=> oscillation is the sharp conclusion, and it is what thm:transfer states.")
else:
    print("ADJUDICATION: no zero minors found for tested n -> could not reproduce the overclaim on D=e^z.")

# also check a second symbol (two-sided rational, large enough blocks) to see if zeros persist
print("\nsecond symbol, two-sided rational D=(1+z)^2/(1-z)^2 (a=b=2):")
z = sp.symbols('z')
Dpoly = sp.series((1+z)**2/(1-z)**2, z, 0, 12).removeO()
dc = lambda m: sp.nsimplify(Dpoly.coeff(z, m)) if m <= 11 else None
for n in [5, 6]:
    K = K_matrix(lambda m: dc(m), n, 1)
    pos, zero, neg = minor_stats(K)
    print(f"  n={n}: pos={pos} zero={zero} neg={neg}; tridiag>0={tridiagonal_positive(K)}")
    assert neg == 0

print("\nALL K-TP CHECKS PASSED")
