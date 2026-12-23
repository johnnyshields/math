r"""Paper App. B, `prop:app-residual-degree`: \(\deg\cD_{n,k}=n\) without the perturbation limit.

The printed proof of the first clause deforms \(D\) by \(e^{\eps z}\), takes \(\eps\downarrow0\),
and argues that a coefficientwise limit of polynomials with bounded roots cannot lose its
leading degree.  At odd \(k\) that is not needed: the degree is visible in
\eqref{eq:app-Laplace} itself, read at the top coefficient instead of the bottom.

Clearing \(q=p/(1-p)\) and \(m_C=n-|C|\) in \eqref{eq:app-Laplace},

    D_{n,k}(p) = sum_C (-1)^{k|C|} p^{m_C} (1-p)^{|C|} Delta_C.

Each summand has degree \(m_C+|C|=n\), and the coefficient of \(p^n\) in
\(p^{m_C}(1-p)^{|C|}\) is \((-1)^{|C|}\).  So the summand contributes
\((-1)^{k|C|}(-1)^{|C|}\Delta_C=(-1)^{(k+1)|C|}\Delta_C\), and for ODD \(k\) the exponent
\(k+1\) is even and every sign is \(+1\):

    [p^n] D_{n,k} = sum_C Delta_C.

`lem:app-Laplace` already gives \(\Delta_C\ge0\), so the sum vanishes only when every
\(\Delta_C\) does, which by \eqref{eq:app-Laplace} makes \(\cD_{n,k}\equiv0\) —
excluded by `prop:app-endpoint-orders`.  Hence the degree is exactly \(n\).

Checked here in exact arithmetic:
  (1) the cleared form of \eqref{eq:app-Laplace} reproduces D_{n,k} as a polynomial;
  (2) every Delta_C >= 0 on positive parameters;
  (3) [p^n] D_{n,k} = sum_C Delta_C at ODD k, and deg = n whenever the minor is nonzero;
  (4) at EVEN k the signs do NOT cancel, so the argument is genuinely odd-k only --
      the proposition's own hypothesis.
"""
import itertools
import sympy as sp

p, z = sp.symbols('p z')


def coeffs_of(alphas, betas, N):
    """d_m of D(z) = prod(1+alpha z)/prod(1-beta z)."""
    D = sp.prod([(1 + a * z) for a in alphas]) / sp.prod([(1 - b * z) for b in betas])
    ser = sp.series(D, z, 0, N + 1).removeO()
    return [sp.expand(ser.coeff(z, m)) for m in range(N + 1)]


def dcoef(d, m):
    return sp.Integer(0) if m < 0 else d[m]


def candMinor(n, k, d):
    """\\eqref{eq:candD}: det[c_{k+j-i}(p)], c_0 = 1, c_m = p d_m."""
    M = sp.zeros(n, n)
    for i in range(n):
        for j in range(n):
            m = k + j - i
            M[i, j] = sp.Integer(0) if m < 0 else (sp.Integer(1) if m == 0 else p * d[m])
    return sp.expand(M.det())


def minorDelta(n, k, d, C):
    """\\eqref{eq:app-DeltaC}: det[d_{k+j-i}] on rows I_C = [n]\\(C+k), cols J_C = [n]\\C."""
    I = [x for x in range(n) if x not in {c + k for c in C}]
    J = [x for x in range(n) if x not in C]
    assert len(I) == len(J)
    if not I:
        return sp.Integer(1)
    M = sp.Matrix(len(I), len(J), lambda u, v: dcoef(d, k + J[v] - I[u]))
    return sp.expand(M.det())


CASES = [([1, 2], [], 1), ([1, 2, 3], [sp.Rational(1, 2)], 1),
         ([1, 2, 3], [sp.Rational(1, 2)], 3), ([1, 2], [1, 2], 1),
         ([], [1, 2], 1), ([1], [1, 2, 3], 1)]

print("(1)-(3) odd k: the top coefficient is the plain sum of the Laplace amplitudes")
print("%-22s %-4s %-4s %-10s %-12s %s" % ("(a,b)", "k", "n", "deg", "[p^n]D", "sum Delta_C"))
print("-" * 78)
for alphas, betas, k in CASES:
    a, b = len(alphas), len(betas)
    if k % 2 == 0:
        continue
    d = coeffs_of(alphas, betas, 16)
    for n in range(max(k, 1), k + 5):
        D = candMinor(n, k, d)
        subsets = [C for r in range(0, n - k + 1)
                   for C in itertools.combinations(range(n - k), r)] if n > k else [()]
        # (1) cleared eq:app-Laplace reproduces D_{n,k}
        rebuilt = sp.expand(sum((-1) ** (k * len(C)) * p ** (n - len(C))
                                * (1 - p) ** len(C) * minorDelta(n, k, d, C) for C in subsets))
        assert sp.simplify(sp.expand(rebuilt - D)) == 0, ("eq:app-Laplace mismatch", a, b, k, n)
        # (2) nonnegativity
        deltas = [sp.nsimplify(minorDelta(n, k, d, C)) for C in subsets]
        assert all(dd >= 0 for dd in deltas), ("negative Delta_C", a, b, k, n)
        # (3) top coefficient
        top = sp.Poly(D, p).coeff_monomial(p ** n) if D != 0 else sp.Integer(0)
        assert sp.simplify(top - sum(deltas)) == 0, ("top coefficient", a, b, k, n, top)
        deg = sp.Poly(D, p).degree() if D != 0 else None
        if sum(deltas) != 0:
            assert deg == n, ("degree not n", a, b, k, n, deg)
        print("%-22s %-4d %-4d %-10s %-12s %s"
              % ("(%d,%d)" % (a, b), k, n, str(deg), sp.nsimplify(top), sp.nsimplify(sum(deltas))))

print("\n(4) even k: the signs do NOT cancel, so the argument is odd-k only")
alphas, betas, k = [1, 2, 3], [sp.Rational(1, 2)], 2
d = coeffs_of(alphas, betas, 16)
n = 4
D = candMinor(n, k, d)
subsets = [C for r in range(0, n - k + 1) for C in itertools.combinations(range(n - k), r)]
top = sp.Poly(D, p).coeff_monomial(p ** n)
plain = sum(sp.nsimplify(minorDelta(n, k, d, C)) for C in subsets)
signed = sum((-1) ** ((k + 1) * len(C)) * sp.nsimplify(minorDelta(n, k, d, C)) for C in subsets)
print("    a=3 b=1 k=2 n=4:  [p^n]D = %s" % sp.nsimplify(top))
print("      plain sum of Delta_C            = %s   (differs)" % plain)
print("      signed sum (-1)^{(k+1)|C|}      = %s   (matches)" % signed)
assert sp.simplify(top - signed) == 0
assert sp.simplify(top - plain) != 0
print("    so at even k the top coefficient is an alternating sum, and the")
print("    cancellation-free reading is unavailable -- matching the proposition's odd-k scope.")

print("\nALL PASS")
