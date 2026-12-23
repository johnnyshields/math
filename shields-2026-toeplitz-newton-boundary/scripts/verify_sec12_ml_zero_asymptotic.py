r"""Paper section 3, the canonical Mittag-Leffler stratum -- subsec:Newton-ML.

eq:ML-zero-asymptotic: the exponentially accurate zero law for Phi_m.

Phi_m(lam) = Gamma(m) E_{m,m}(-lam) = Gamma(m) E_{1/m}(-lam; m), i.e. rho = 1/m
and mu = m in Popov-Sedletskii's E_rho(z; mu) = sum z^n / Gamma(mu + n/rho).

Citation status (checked against refs/PopovSedletskii2013Distribution.pdf, the version of
record).  Their Theorem 3.1.1 gives negativity and simplicity of all zeros for
0 < rho <= 1/2, 0 < mu <= 2/rho - 1; with rho = 1/m, mu = m the bound reads
m <= 2m - 1, true for every m >= 1, so reality and simplicity ARE citable.
Their Theorem 3.1.3 -- the one carrying an exponentially small correction
alpha_n -- is stated for the zeros of E_{1/N}(z; N+1), i.e. mu = N+1, NOT
mu = N.  So the O(exp(-c_m j)) remainder claimed in eq:ML-zero-asymptotic is
NOT available from that theorem and must be derived in the paper.

The derivation, from eq:root-unity-ML:

    Phi_m(s^m) = -(Gamma(m)/m) s^{1-m} sum_{nu=0}^{m-1} om_nu exp(s om_nu),
    om_nu = exp((2nu+1) pi i / m).

For real s > 0 the two roots of maximal real part are om = exp(+- i pi/m), with
Re = cos(pi/m); the next pair has Re = cos(3 pi/m).  Their contribution is

    2 exp(s cos(pi/m)) cos(s sin(pi/m) + pi/m),

whose zeros are exactly s = pi (j + 1/2 - 1/m) / sin(pi/m) -- the constant
asserted in eq:ML-zero-asymptotic.  The remaining m-2 exponentials are smaller
by exp(-c_m s) with

    c_m = cos(pi/m) - cos(3 pi/m) > 0,

so Rouche transfers one simple zero to within O(exp(-c_m s)) of each predicted
point.  With s = w_{m,j}^{1/m} that is the stated law.

This script checks, in exact/high-precision arithmetic:
  (A) c_m > 0 for every m >= 3;
  (B) the two-term zeros are exactly pi(j + 1/2 - 1/m)/sin(pi/m);
  (C) the true zeros of Phi_m obey the law, with the residual decaying
      exponentially in j at rate c_m (not merely o(1)).
"""
import mpmath as mp

mp.mp.dps = 60


def Phi(m, lam):
    """Gamma(m) E_{m,m}(-lam), summed as an entire series."""
    return mp.gamma(m) * mp.nsum(
        lambda j: (-lam) ** int(j) / mp.gamma(m * int(j) + m), [0, mp.inf])


def Phi_via_roots_of_unity(m, s):
    """eq:root-unity-ML, as an independent evaluation route at lam = s^m."""
    tot = mp.mpc(0)
    for nu in range(m):
        om = mp.expjpi(mp.mpf(2 * nu + 1) / m)
        tot += om * mp.e ** (s * om)
    return -mp.gamma(m) / m * s ** (1 - m) * tot


print("(A) c_m = cos(pi/m) - cos(3 pi/m)")
for m in range(3, 13):
    c = mp.cos(mp.pi / m) - mp.cos(3 * mp.pi / m)
    print(f"    m={m:3d}   c_m = {mp.nstr(c, 12)}")
    assert c > 0, f"c_m <= 0 at m={m}"

print()
print("(B) two-term zeros vs pi(j+1/2-1/m)/sin(pi/m)")
for m in (3, 4, 6, 7):
    sm = mp.sin(mp.pi / m)
    for j in (1, 2, 5):
        pred = mp.pi * (j + mp.mpf(1) / 2 - mp.mpf(1) / m) / sm
        val = mp.cos(pred * sm + mp.pi / m)
        assert abs(val) < mp.mpf('1e-45'), f"two-term zero wrong at m={m}, j={j}"
    print(f"    m={m}: exact for j=1,2,5")

print()
print("(C) true zeros of Phi_m against the law, residual vs exp(-c_m s)")
for m in (3, 4, 5, 6):
    sm = mp.sin(mp.pi / m)
    c = mp.cos(mp.pi / m) - mp.cos(3 * mp.pi / m)
    print(f"  m={m}  (c_m={mp.nstr(c,8)})")
    prev = None
    for j in range(1, 7):
        s_pred = mp.pi * (j + mp.mpf(1) / 2 - mp.mpf(1) / m) / sm
        # solve Phi_m(s^m) = 0 in s near s_pred
        s = mp.findroot(lambda ss: Phi(m, ss ** m), s_pred,
                        solver='secant', tol=mp.mpf('1e-40'))
        # cross-check the two evaluation routes agree at the located zero
        assert abs(Phi_via_roots_of_unity(m, s)) < mp.mpf('1e-25'), \
            "eq:root-unity-ML disagrees with the series at the zero"
        err = abs(s - s_pred)
        bound = mp.e ** (-c * s)
        ratio = err / bound
        print(f"    j={j}  s={mp.nstr(s,14)}  |s-pred|={mp.nstr(err,8)}"
              f"   exp(-c_m s)={mp.nstr(bound,8)}   ratio={mp.nstr(ratio,6)}")
        assert err < 50 * bound, \
            f"residual not O(exp(-c_m s)) at m={m}, j={j}"
        if prev is not None:
            assert err < prev, f"residual not decreasing at m={m}, j={j}"
        prev = err

print()
print("VERDICT")
print("  reality + simplicity : citable, Popov-Sedletskii Thm 3.1.1 (rho=1/m, mu=m")
print("                         satisfies mu <= 2/rho - 1 for every m >= 1).")
print("  exponential remainder: NOT citable from their Thm 3.1.3, which is stated")
print("                         for mu = N+1.  Derived above from eq:root-unity-ML")
print("                         with c_m = cos(pi/m) - cos(3 pi/m) > 0, and the")
print("                         constant j + 1/2 - 1/m is confirmed exactly.")
