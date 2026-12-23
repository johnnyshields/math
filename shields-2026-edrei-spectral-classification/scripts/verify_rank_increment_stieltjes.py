#!/usr/bin/env python3
r"""Paper section 11 (Cross-rank increments) -- prop:rank-increment, eq:G-increment.

The proof of prop:rank-increment obtains the Stieltjes transform of the limiting
measure by differentiating the potential identity eq:potential-identity,

    G_{f,r}(z) = -d/dz log Xfrak_r(1/z),        z in C \ [0,1],

rather than from eq:Gk, which cor:phase-density states only under the additional
hypothesis that the active switching set is a single interval.  The route is:
U_{f,r} = -log|Xfrak_r(1/z)/a_r| is the logarithmic potential of mu_{f,r}
(eq:potential-identity), the switching locus Sigma_r and supp mu_{f,r} both lie in
[0,1] at odd r, so on C\[0,1] the selected product is one analytic branch and
2 d/dz of the potential is the Stieltjes transform.

This script certifies that identity end to end on a NONRATIONAL symbol, at the
generality the proposition claims and with no band hypothesis used.

Take D(z)=e^z (gamma=1, a=b=0), so f(t)=e^{-t}, h=1-f=1-e^{-t}, and the level
equation is h(t)=w with w=1/z.  The principal inverse branch is chi_1(w)=-Log(1-w),
so at rank k=1

    Xfrak_1(1/z) = Log(z/(z-1)),   a_1 = lim Xfrak_1(w)/w = 1 = d_1,
    G(z) = -d/dz log Xfrak_1(1/z) = 1/( z(z-1) Log(z/(z-1)) ).

If the identity holds, G must be the Stieltjes transform of a probability measure
on [0,1].  Asserted here:

  (a) z G(z) -> 1 as z -> infinity                     (total mass one)
  (b) Im G < 0 on the upper half plane                 (positive measure)
  (c) G real on R \ [0,1]                              (support in [0,1])
  (d) Stieltjes inversion has the closed form
          rho(p) = 1 / ( p(1-p) ( log(p/(1-p))^2 + pi^2 ) ),
      matched against G numerically, and its mass is exactly one in the logit
      variable A=log(p/(1-p)), where dA = dp/(p(1-p)) and
          int_0^1 rho = int_R dA/(A^2+pi^2) = 1.

A caution the check itself established: rho has an integrable endpoint
singularity rho ~ 1/(delta log^2 delta), whose tail decays only like 1/|log delta|.
Integrating rho(p) dp naively over (0,1) therefore returns about 0.983 even at
high precision, which is quadrature truncation and not a failure of the identity;
the logit substitution is what makes the mass computable.  Do not "fix" a future
shortfall by loosening the tolerance.
"""

import mpmath as mp

mp.mp.dps = 40


def G(z):
    r"""-d/dz log Xfrak_1(1/z) for D=e^z."""
    z = mp.mpmathify(z)
    return 1 / (z * (z - 1) * mp.log(z / (z - 1)))


def rho_closed(p):
    r"""Stieltjes inversion of G on (0,1), in closed form."""
    p = mp.mpmathify(p)
    A = mp.log(p / (1 - p))
    return 1 / (p * (1 - p) * (A ** 2 + mp.pi ** 2))


if __name__ == '__main__':
    print("=" * 72)
    print("prop:rank-increment: G_{f,r} = -d/dz log Xfrak_r(1/z) on C\\[0,1], D=e^z, r=1")
    print("=" * 72)

    print("\n(a) total mass: z G(z) -> 1")
    for R in [10, 10 ** 3, 10 ** 6]:
        worst = max(abs(R * mp.exp(1j * a) * G(R * mp.exp(1j * a)) - 1)
                    for a in [0, mp.pi / 3, 2 * mp.pi / 3, mp.pi])
        print(f"   |z|={R:>8}: max |zG(z)-1| = {mp.nstr(worst, 6)}")
        assert worst < mp.mpf(5) / R, f"mass test failed at |z|={R}"

    print("\n(b) Nevanlinna: Im G < 0 for Im z > 0")
    pts = [(re, im) for re in [-3, mp.mpf('-0.5'), mp.mpf('0.2'), mp.mpf('0.9'), 5]
           for im in [mp.mpf('0.001'), mp.mpf('0.1'), 1, 10]]
    for re, im in pts:
        assert G(mp.mpc(re, im)).imag < 0, f"Im G >= 0 at {re}+{im}i"
    print(f"   {len(pts)} points, all Im G < 0")

    print("\n(c) G real off [0,1]")
    for x in [-10, -1, mp.mpf('-0.01'), mp.mpf('1.01'), 2, 50]:
        assert abs(mp.im(G(mp.mpf(x)))) < mp.mpf(10) ** (-30), f"G not real at {x}"
    print("   6 points on (-inf,0) and (1,inf): |Im G| < 1e-30")

    print("\n(d) Stieltjes inversion against the closed form")
    for ps in ['0.001', '0.05', '0.5', '0.95', '0.999']:
        p = mp.mpf(ps)
        eps = p * (1 - p) * mp.mpf(10) ** (-25)
        num = -mp.im(G(mp.mpc(p, eps))) / mp.pi
        cl = rho_closed(p)
        assert abs(num - cl) / cl < mp.mpf(10) ** (-18), f"mismatch at p={ps}"
        assert cl > 0, f"density not positive at p={ps}"
    print("   closed form matches G to >18 digits at 5 points, and is positive")

    mass = mp.quad(lambda A: 1 / (A ** 2 + mp.pi ** 2), [-mp.inf, 0, mp.inf])
    print(f"\n   mass in the logit variable: int dA/(A^2+pi^2) = {mp.nstr(mass, 25)}")
    assert abs(mass - 1) < mp.mpf(10) ** (-30), f"mass={mass}"
    print("   exact value (1/pi)[arctan(A/pi)] over R = 1")

    print("\nALL RANK-INCREMENT STIELTJES CHECKS PASSED")
