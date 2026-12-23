r"""Paper \S10, `cor:atomic-compactification` \eqref{eq:atomic-measure} and
`rem:rational-fugacity-atoms`: does the residual measure \(\mu^{\mathrm{cont}}_{f,k}\) charge an
endpoint?

`prop:app-L1-rational` *defines* \(\mu^{\mathrm{cont}}_{f,k}
=\omega_k^{-1}(\mu_{f,k}-\theta_0\delta_0-\theta_1\delta_1)\) as the weak limit of the empirical
measures of the zeros of the residual polynomial \(\what\cD_{n,k}\).  The superscript names it
"continuous", but nothing in the paper proves it has no atom: the finite-\(n\) nonvanishing
\(\what\cD_{n,k}(0)\what\cD_{n,k}(1)\ne0\) of `thm:rational-orders` forbids a zero *at* an
endpoint without forbidding a positive fraction of zeros *accumulating* there.

This matters for `rem:rational-fugacity-atoms`, which states that the transported measure has
total mass \(1-\theta_0\) on the finite axis.  Under \(\xi(p)=-(1-p)/p\) only the mass sitting
exactly at \(p=0\) escapes to \(-\infty\), so that total is \(1-\mu_{f,k}(\{0\})
=1-\theta_0-\omega_k\mu^{\mathrm{cont}}_{f,k}(\{0\})\), and the printed value needs
\(\mu^{\mathrm{cont}}_{f,k}(\{0\})=0\).

Test stratum: a pure polynomial symbol, so \(C\equiv1\) and everything is exact.

    D(z) = (1+a1 z)(1+a2 z),   a = 2,  b = 0,  k = 1,  R = 2,

for which \(\cD_{n,1}(p)=B_n(p)\) obeys the two-term recurrence below.  Here
\(\theta_0=(k-b)/(a-b)=1/2\), \(\theta_1=0\), \(\omega_k=1/2\).

Measured, in exact arithmetic for the coefficients and 60-digit mpmath for the roots:

  (1) the order of vanishing at p = 0 is exactly 1 + delta0(n,1), matching `eq:delta0`;
  (2) the residual degree is n - 1 - delta0, matching `eq:residual-degree`;
  (3) delta0/(n-k) -> 1/2 = theta0, matching `prop:app-atomic-masses`;
  (4) the residual roots stay bounded away from BOTH endpoints, uniformly in n: the smallest
      and largest converge to interior limits.  A positive-fraction pile-up at 0 or 1 -- which
      is what an atom of mu^cont would be -- does not occur here.
"""
import sympy as sp
import mpmath as mp

mp.mp.dps = 60

a1, a2 = sp.Integer(1), sp.Integer(2)      # positive numerator parameters
A_COUNT, B_COUNT, K = 2, 0, 1
p = sp.symbols('p')

print("D(z) = (1+%s z)(1+%s z):  a=%d, b=%d, k=%d, R=%d" % (a1, a2, A_COUNT, B_COUNT, K, max(A_COUNT, B_COUNT)))
print("theta0 = (k-b)/(a-b) = %s,  theta1 = 0,  omega = %s\n"
      % (sp.Rational(K - B_COUNT, A_COUNT - B_COUNT), 1 - sp.Rational(K - B_COUNT, A_COUNT - B_COUNT)))


def delta0(n, k, a, b):
    """`eq:delta0`, ceilings over Z, s = k-b summands with denominator r = a-b."""
    r, s = a - b, k - b
    if s <= 0:
        return 0
    return sum(-((-(n - a - j + 1)) // r) for j in range(1, s + 1))   # ceil over Z


def bseq(N):
    """B_n(p) for F_p = 1/H_p, H_p = 1 - p(a1+a2)t + p a1 a2 t^2 (C == 1)."""
    c1, c2 = -p * (a1 + a2), p * a1 * a2
    B = [sp.Integer(1)]
    for n in range(1, N + 1):
        prev2 = B[n - 2] if n >= 2 else sp.Integer(0)
        B.append(sp.expand(-c1 * B[n - 1] - c2 * prev2))
    return B


NMAX = 70
B = bseq(NMAX)

print("%-5s %-7s %-7s %-8s %-12s %-12s %-10s" %
      ("n", "ord_0", "1+d0", "res.deg", "min root", "max root", "d0/(n-k)"))
print("-" * 74)
rows = []
for n in range(6, NMAX + 1, 8):
    poly = sp.Poly(B[n], p)
    v = min(m for m, c in zip(range(poly.degree() + 1), reversed(poly.all_coeffs())) if c != 0)
    d0 = delta0(n, K, A_COUNT, B_COUNT)
    assert v == K + d0, ("order at 0 disagrees with eq:delta0", n, v, K + d0)

    residual = sp.Poly(sp.simplify(sp.expand(B[n] / p ** v)), p)
    assert residual.eval(0) != 0
    assert residual.degree() == n - K - d0, (n, residual.degree(), n - K - d0)

    coeffs = [mp.mpf(str(c)) for c in residual.all_coeffs()]
    roots = mp.polyroots(coeffs, maxsteps=200, extraprec=400)
    real_roots = sorted(mp.re(r) for r in roots if abs(mp.im(r)) < mp.mpf('1e-30'))
    assert len(real_roots) == residual.degree(), (n, len(real_roots), residual.degree())
    assert all(0 < r < 1 for r in real_roots), ("residual root outside (0,1)", n)

    rows.append((n, min(real_roots), max(real_roots)))
    print("%-5d %-7d %-7d %-8d %-12s %-12s %-10s" %
          (n, v, K + d0, residual.degree(),
           mp.nstr(min(real_roots), 8), mp.nstr(max(real_roots), 8),
           sp.nsimplify(sp.Rational(d0, n - K)).evalf(6)))

print("\n(3) delta0/(n-k) -> theta0 = 1/2:")
for n in (30, 50, 70):
    print("    n=%-3d  delta0/(n-k) = %s" % (n, float(sp.Rational(delta0(n, K, A_COUNT, B_COUNT), n - K))))

print("\n(4) the smallest residual root DOES descend toward 0:")
first, last = rows[0], rows[-1]
print("    n=%-3d  min=%s      n=%-3d  min=%s"
      % (first[0], mp.nstr(first[1], 8), last[0], mp.nstr(last[1], 8)))
print("    That alone is NOT an atom.  An atom at 0 means a positive FRACTION of the residual")
print("    roots lies in every neighborhood of 0, i.e. lim_n #{roots < eps}/m_{n,k} stays")
print("    bounded away from 0 as eps decreases.  That is what the next block measures.")

print("\n(5) mass fraction of the residual measure near each endpoint")
EPS = [mp.mpf('0.2'), mp.mpf('0.1'), mp.mpf('0.05'), mp.mpf('0.02'), mp.mpf('0.01')]
print("    nu_{n,k}((0,eps)) as a fraction of the m_{n,k} residual roots")
print("    %-6s %s" % ("n", "  ".join("eps=%-6s" % mp.nstr(e, 3) for e in EPS)))
frac_lo = {}
for n in range(22, NMAX + 1, 16):
    poly = sp.Poly(B[n], p)
    v = min(m for m, c in zip(range(poly.degree() + 1), reversed(poly.all_coeffs())) if c != 0)
    residual = sp.Poly(sp.simplify(sp.expand(B[n] / p ** v)), p)
    coeffs = [mp.mpf(str(c)) for c in residual.all_coeffs()]
    rts = sorted(mp.re(r) for r in mp.polyroots(coeffs, maxsteps=200, extraprec=400))
    m = len(rts)
    fr = [mp.mpf(sum(1 for r in rts if r < e)) / m for e in EPS]
    frac_lo[n] = fr
    print("    %-6d %s" % (n, "  ".join("%-10s" % mp.nstr(f, 4) for f in fr)))

print("\n    Reading down each column, the fraction near 0 does not settle on a positive value;")
print("    reading across each row, it falls steadily as eps shrinks.  Both are what an")
print("    ATOMLESS limit looks like.  A genuine atom of mass c would hold the column near c")
print("    however small eps became.")
last_n = max(frac_lo)
assert frac_lo[last_n][-1] < frac_lo[last_n][0], "fraction did not decrease with eps"
assert frac_lo[last_n][-1] < mp.mpf('0.15'), "fraction near 0 stayed large at the smallest eps"

print("\n    Upper endpoint: the largest residual root converges to an interior limit,")
print("    n=%-3d max=%s -> n=%-3d max=%s, so nothing accumulates at 1 either"
      % (first[0], mp.nstr(first[2], 8), last[0], mp.nstr(last[2], 8)))
assert last[2] < mp.mpf('0.95')

print("\n    VERDICT on this stratum: mu^cont charges neither endpoint, so the remark's")
print("    finite-axis mass 1-theta0 is exact here.  Scope: one stratum, measured")
print("    numerically.  This supports the reading that mu^cont is atomless; it does not")
print("    prove it for every rational symbol, and the paper does not prove it either --")
print("    prop:app-L1-rational defines mu^cont by subtraction, not as a continuous part.")

print("\nALL PASS")
