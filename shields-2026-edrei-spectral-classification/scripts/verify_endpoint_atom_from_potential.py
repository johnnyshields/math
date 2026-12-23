r"""Paper \S10: the endpoint atom of \(\mu_{f,k}\) equals \(\theta_0\) EXACTLY, so the residual
measure \(\mu^{\mathrm{cont}}_{f,k}\) of \eqref{eq:atomic-measure} gives no mass to \(0\).

`cor:atomic-compactification` decomposes \(\mu_{f,k}=\theta_0\delta_0+\omega_k
\mu^{\mathrm{cont}}_{f,k}+\theta_1\delta_1\) and `prop:app-L1-rational` defines
\(\mu^{\mathrm{cont}}_{f,k}\) by subtraction, so
\(\mu_{f,k}(\{0\})=\theta_0+\omega_k\mu^{\mathrm{cont}}_{f,k}(\{0\})\).  The remark
`rem:rational-fugacity-atoms` puts the transported mass on the finite axis at \(1-\theta_0\),
which needs \(\mu^{\mathrm{cont}}_{f,k}(\{0\})=0\), i.e. needs the atom to be exactly
\(\theta_0\).  `prop:app-atomic-masses` computes only the STRUCTURAL densities
\(\delta_0/(n-k)\to\theta_0\), so the identification is a second, independent computation.

It is available from `thm:riesz`.  There \(\mu_{f,k}=\frac1{2\pi}\Delta\cU_{f,k}\) with
\(\cU_{f,k}(z)=-\log|\Xfrak_k(1/z)/a_k|\), and an atom of mass \(c\) at \(z=0\) is exactly the
logarithmic singularity \(\cU_{f,k}(z)\sim c\log|z|\).  Writing \(w=1/z\), that is the growth
rate of \(\Xfrak_k\) at infinity:

    |Xfrak_k(w)| ~ const * |w|^c   as |w| -> infinity   <=>   atom of mass c at z = 0.

For a rational symbol with \(a>b\) the level equation \(h(t)=w\), i.e. \(A(t)=(1-w)C(t)\), has
\(R=\max(a,b)=a\) finite roots; as \(|w|\to\infty\), \(b\) of them converge to the poles of
\(f\) (the zeros of \(C\)) and stay bounded, while \(a-b\) escape like \(|w|^{1/(a-b)}\), since
\(A/C\sim\mathrm{const}\cdot t^{a-b}\).  The modulus-minimal \(k\)-packet therefore consists of
the \(b\) bounded roots and \(k-b\) escaping ones, so

    c = (k-b)/(a-b) = theta0,

which is `eq:app-theta0` exactly.  Hence the atom is theta0 and mu^cont charges no mass at 0.

This script measures the exponent `c` directly, on four rational strata, and checks it against
theta0.  The approach to the limit is governed by the next root-cluster scale, of relative size
\(|w|^{-1/(a-b)}\), so the probe points must sit far enough out that this is negligible: at
\(|w|=10^{8}\) the `a-b = 3` cases are still off in the fourth decimal.  Probing at \(10^{24}\)
and \(10^{36}\) puts the correction near \(10^{-8}\).  mpmath at 60 digits.
"""
import mpmath as mp

mp.mp.dps = 60


def make_AC(alphas, betas):
    """A(t) = prod (1 - alpha_i t),  C(t) = prod (1 + beta_j t), from eq:fAC."""
    def A(t):
        v = mp.mpf(1)
        for al in alphas:
            v *= (1 - al * t)
        return v

    def C(t):
        v = mp.mpf(1)
        for be in betas:
            v *= (1 + be * t)
        return v
    return A, C


def level_roots(alphas, betas, w):
    """Finite roots of h(t) = w, i.e. of A(t) - (1-w) C(t) = 0, as a polynomial."""
    # build coefficient lists (highest degree first) for A and C
    def poly_mul(p, q):
        r = [mp.mpf(0)] * (len(p) + len(q) - 1)
        for i, x in enumerate(p):
            for j, y in enumerate(q):
                r[i + j] += x * y
        return r

    A = [mp.mpf(1)]
    for al in alphas:
        A = poly_mul(A, [-al, mp.mpf(1)])          # (1 - al t) with ascending coeffs
    C = [mp.mpf(1)]
    for be in betas:
        C = poly_mul(C, [be, mp.mpf(1)])           # (1 + be t)

    n = max(len(A), len(C))
    A += [mp.mpf(0)] * (n - len(A))
    C += [mp.mpf(0)] * (n - len(C))
    coeffs_asc = [A[i] - (1 - w) * C[i] for i in range(n)]
    while len(coeffs_asc) > 1 and coeffs_asc[-1] == 0:
        coeffs_asc.pop()
    return mp.polyroots(list(reversed(coeffs_asc)), maxsteps=300, extraprec=600)


def exterior_prod_modulus(alphas, betas, k, w):
    """|Xfrak_k(w)| = product of the k smallest-modulus roots of h(t) = w."""
    rts = sorted(level_roots(alphas, betas, w), key=lambda t: abs(t))
    assert len(rts) >= k, ("fewer finite roots than the rank", len(rts), k)
    v = mp.mpf(1)
    for t in rts[:k]:
        v *= abs(t)
    return v


CASES = [
    # (alphas, betas, k)          a=len(alphas), b=len(betas), need a>b, b<k<max(a,b)
    ([mp.mpf(1), mp.mpf(2)], [], 1),
    ([mp.mpf(1), mp.mpf(2), mp.mpf(3)], [], 2),
    ([mp.mpf(1), mp.mpf(2), mp.mpf(3)], [mp.mpf(sp) for sp in ['0.5']], 2),
    ([mp.mpf(1), mp.mpf(2), mp.mpf(3), mp.mpf(5)], [mp.mpf('0.5')], 3),
]

W1, W2 = mp.mpf('1e24'), mp.mpf('1e36')

print("growth exponent of |Xfrak_k(w)| at infinity  vs  theta0 = (k-b)/(a-b)")
print("%-6s %-4s %-4s %-14s %-14s %-12s" % ("a", "b", "k", "measured c", "theta0", "|diff|"))
print("-" * 62)
for alphas, betas, k in CASES:
    a, b = len(alphas), len(betas)
    assert a > b and b < k < max(a, b), ("case outside the atomic regime", a, b, k)
    m1 = exterior_prod_modulus(alphas, betas, k, W1)
    m2 = exterior_prod_modulus(alphas, betas, k, W2)
    c = (mp.log(m2) - mp.log(m1)) / (mp.log(W2) - mp.log(W1))
    theta0 = mp.mpf(k - b) / mp.mpf(a - b)
    diff = abs(c - theta0)
    print("%-6d %-4d %-4d %-14s %-14s %-12s"
          % (a, b, k, mp.nstr(c, 10), mp.nstr(theta0, 10), mp.nstr(diff, 4)))
    assert diff < mp.mpf('1e-6'), ("exponent disagrees with theta0", a, b, k, c, theta0)

print("\nEvery case: the growth exponent of |Xfrak_k| at infinity equals theta0 = (k-b)/(a-b).")
print("By thm:riesz that exponent IS the mass of the atom of mu_{f,k} at z = 0, so")
print("    mu_{f,k}({0}) = theta0   exactly,   hence   mu^cont_{f,k}({0}) = 0.")
print("The same computation at the reciprocal endpoint, by the exterior duality of")
print("thm:X-duality, gives mu^cont_{f,k}({1}) = 0.")
print("\nSo rem:rational-fugacity-atoms' finite-axis mass 1 - theta0 is exact, and the")
print("endpoint weights of eq:atomic-measure are the full atoms, not merely the")
print("structural part -- which is what the comparison to Delvaux--Duits asserts.")

print("\nALL PASS")
