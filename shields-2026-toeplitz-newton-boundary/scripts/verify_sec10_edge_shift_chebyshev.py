r"""Paper section 4 (Möbius collapse and universal point-to-band opening) -- sec:mobius-opening.

Two checks on the crossed Möbius (Chebyshev) family eq:crossed-unfolding, where
the unfolding is known exactly.

(1) The edge shift beta_{1,+} vanishes on that family, and the edge constant is
    C_{1,+} = pi^2 eta_eps/2.  From thm:chebyshev-unfolding, rho_{n,j} = m_eps +
    eta_eps cos(j pi/n), so

        p_+ - rho_{n,j} = eta_eps (1 - cos(j pi/n)) = (pi^2 eta_eps/2) j^2/n^2 - ...

    and cor:Cheb-sinc gives C_{1,+} = pi^2 eta_eps/2.  Matching against
        p_+ - rho = C j^2/(n + beta)^2 + O(n^-4)
    forces beta_{1,+} = 0 exactly here.  The general formula (k = 1, empty inner
    cluster, Phi(t) = t^{-1}) reads

        beta_{1,+} = k + tau f'''(tau)/(3 f''(tau)) - 2 tau sum_{nu<k} 1/(tau-t_nu)
                   = 1 + tau f'''(tau)/(3 f''(tau)),

    and is evaluated symbolically below.

(2) The eps -> 0 endpoint of thm:chebyshev-unfolding.  eq:crossed-unfolding
    admits eps >= 0, and at eps = 0 one has eta_eps = 0, so the argument
    (p - m_eps)/eta_eps of eq:Cheb-Q is 0/0 while m_0 = p_* of eq:mobius-Q.  The
    product (eta_eps/2)^{n-1} U_{n-1}((p - m_eps)/eta_eps) nevertheless has the
    finite limit (p - p_*)^{n-1}, which is eq:mobius-Q, and the convergence is
    O(eps); the zeros eq:Cheb-roots collapse to p_* at the same time.  So the
    theorem's closing sentence describes a removable singularity of eq:Cheb-Q at
    eps = 0, not a value the displayed formula takes there.
"""

import mpmath as mp
import sympy as sp

mp.mp.dps = 40

t, al, be, ep = sp.symbols('t alpha beta epsilon', positive=True)
f = (1-al*t)*(1-ep*be*t)/((1+be*t)*(1+ep*al*t))       # f(t)=D_eps(-t), eq:crossed-unfolding
tau = 1/sp.sqrt(ep*al*be)                              # double root of H_p at p_+

f2 = sp.diff(f, t, 2); f3 = sp.diff(f, t, 3)
beta_1 = sp.simplify(1 + tau*f3.subs(t, tau)/(3*f2.subs(t, tau)))
print("(1) beta_{1,+} symbolic  =", sp.simplify(sp.radsimp(beta_1)))
for A, B, E in [(1, 1, sp.Rational(1,4)), (2, 3, sp.Rational(1,7)),
                (sp.Rational(5,2), 1, sp.Rational(9,10)), (1, 7, sp.Rational(1,100))]:
    v = sp.nsimplify(beta_1.subs({al: A, be: B, ep: E}))
    print(f"  alpha={A} beta={B} eps={E}:  beta_1 = {sp.simplify(v)}")
    assert sp.simplify(v) == 0, "beta_{1,+} != 0 on the Chebyshev family"

# cross-check the edge constant:  C_{1,+} = pi^2/2 * p_+^2 f''(tau) tau^2  should equal pi^2 eta/2
p_plus = 1/(1-f.subs(t, tau))
eta_eps = 2*sp.sqrt(ep*al*be)/((al+be)*(1+ep))
lhs = sp.simplify(p_plus**2*f2.subs(t, tau)*tau**2)
print("  p_+^2 f''(tau) tau^2 =", sp.simplify(sp.radsimp(lhs)))
print("  eta_eps                =", sp.simplify(eta_eps))
print("  difference           =", sp.simplify(sp.radsimp(lhs - eta_eps)))
assert sp.simplify(sp.radsimp(lhs - eta_eps)) == 0, "edge constant mismatch"
print("  => beta_{1,+}=0 and C_{1,+}=pi^2 eta_eps/2 on the exact Chebyshev family")


# ---------------------------------------------- (2) the eps -> 0 endpoint
print("\n(2) thm:chebyshev-unfolding at eps = 0")
A0, B0, n = mp.mpf(1), mp.mpf(1), 6


def m_eta(e):
    """m_eps, eta_eps of eq:mh-eps at alpha = beta = 1."""
    return ((B0 + e * A0) / ((A0 + B0) * (1 + e)),
            2 * mp.sqrt(e * A0 * B0) / ((A0 + B0) * (1 + e)))


m0, eta0 = m_eta(mp.mpf(0))
p_star = B0 / (A0 + B0)                    # eq:mobius-Q
assert eta0 == 0, f"eta_0 should vanish, got {eta0}"
assert abs(m0 - p_star) < mp.mpf(10) ** -30, (m0, p_star)
print(f"  eta_0 = {mp.nstr(eta0,4)} exactly, so (p - m_eps)/eta_eps is 0/0 at eps = 0;")
print(f"  m_0 = {mp.nstr(m0,6)} = p_* of eq:mobius-Q")

# the PRODUCT in eq:Cheb-Q still has the finite limit (p - p_*)^{n-1}, at rate O(eps).
# Compared COEFFICIENTWISE, not at one p, since the theorem asserts convergence of the
# polynomial Q_{n,eps} to Q_n and a single sample point would not see a coefficient
# that fails to converge.
def cheb_Q_coeffs(e):
    """Coefficients of (eta/2)^(n-1) U_(n-1)((p - m_eps)/eta_eps) in p, low to high."""
    m, eta = m_eta(e)
    # U_{n-1}(x) = sum_k c_k x^k ; substitute x = (p - m)/eta and fold in (eta/2)^(n-1)
    u = mp.taylor(lambda x: mp.chebyu(n - 1, x), 0, n - 1)
    out = [mp.mpf(0)] * n
    for k, ck in enumerate(u):
        # ((p-m)/eta)^k expanded binomially
        for i in range(k + 1):
            out[i] += (ck * mp.binomial(k, i) * (-m) ** (k - i) / eta ** k)
    return [(eta / 2) ** (n - 1) * c for c in out]


mobius_Q = [mp.binomial(n - 1, i) * (-p_star) ** (n - 1 - i) for i in range(n)]
prev = None
for e in (mp.mpf("1e-3"), mp.mpf("1e-5"), mp.mpf("1e-7"), mp.mpf("1e-9")):
    cs = cheb_Q_coeffs(e)
    err = max(abs(a - b) for a, b in zip(cs, mobius_Q))
    print(f"  eps={mp.nstr(e,2):8s} max coeff err = {mp.nstr(err,4):10s}"
          f" err/eps = {mp.nstr(err/e,4)}")
    assert err < 30 * e, f"eq:Cheb-Q coefficients not O(eps) from eq:mobius-Q at eps={e}"
    if prev is not None:
        assert err < prev, "the error must decrease along the ladder"
    prev = err
print("  => Q_(n,eps) -> Q_n = (p-p_*)^(n-1) of eq:mobius-Q coefficientwise, O(eps)")

# eq:eps-band and eq:Cheb-roots collapse to p_*.  mu_eps is supported on the band, so
# the band entering any fixed neighborhood of p_* IS weak convergence to the unit mass
# there -- eq:arcsine is a probability measure for every eps > 0.
DELTA = mp.mpf("0.01")
for e in (mp.mpf("1e-4"), mp.mpf("1e-8")):
    m, eta = m_eta(e)
    lo, hi = m - eta, m + eta                                  # eq:eps-band
    roots = [m + eta * mp.cos(mp.pi * j / n) for j in range(1, n)]   # eq:Cheb-roots
    assert lo <= min(roots) and max(roots) <= hi, "a zero lies outside the band"
    assert max(abs(lo - p_star), abs(hi - p_star)) < DELTA, \
        f"the band is not inside |p - p_*| < {DELTA} at eps={e}"
    print(f"  eps={mp.nstr(e,2):8s} band = [{mp.nstr(lo,8)}, {mp.nstr(hi,8)}]"
          f", all {n-1} zeros inside, band radius {mp.nstr(eta,4)}")
print(f"  => band and arrays collapse to p_*; mu_eps is carried inside |p-p_*|<{DELTA},")
print("     hence converges weakly to the unit mass at p_*")

print("\nall assertions passed")
