#!/usr/bin/env python3
r"""Exponent check for eq:Newton-scalar at nonzero numerator weight.

thm:Newton-face states c_n(u_n) = tau^{-n} n^{r-nu-1} (J_1(lambda) + O(n^{-delta})).
The existing check verify_sec12_newton.py D3(c) instantiates it at nu = 0, where
the -nu term is invisible.  This script uses a family with nu = 1, so a wrong
sign or a missing -nu changes the predicted power of n by one and the test fails.

Family:  F(t,u) = s/(s^2+u),  s = t/tau - 1,  scaling u = lambda/n^2 (mu = 2).
  denominator face   P_lambda(z) = z^2 + lambda      (r = 2)
  numerator face     H_lambda(z) = -z                (nu = 1, from b_{1,0} = -1)
  predicted power    n^{r-nu-1} = n^0
  predicted profile  J_1(lambda) = (1/2pi i) int e^z (-z)/(z^2+lambda) dz
                                 = -cos(sqrt lambda)
"""

import sys
from mpmath import mp, mpf, mpc, sqrt, cos, fabs

mp.dps = 40
tau = mpf('1.5')
failures = []


def check(name, cond, detail=""):
    print(f"  [{'ok' if cond else 'FAIL'}] {name}" + (f"  {detail}" if detail else ""))
    if not cond:
        failures.append(name)


def c_n_exact(n, u):
    """[t^n] (t/tau-1)/((t/tau-1)^2+u), exact via partial fractions."""
    a = mpc(0, 1) * sqrt(u)
    # F = (1/2)[ tau/(t - tau(1+a)) + tau/(t - tau(1-a)) ];  [t^n] 1/(t-c) = -c^{-n-1}
    return -(tau / 2) * ((tau * (1 + a)) ** (-n - 1) + (tau * (1 - a)) ** (-n - 1))


for lam in [mpf('1.0'), mpf('4.0'), mpf('9.0')]:
    target = -cos(sqrt(lam))          # J_1(lambda)
    errs = []
    ns = [200, 400, 800, 1600]
    for n in ns:
        scaled = mp.re(c_n_exact(n, lam / mpf(n) ** 2) * tau ** n)   # / n^{r-nu-1} = n^0
        errs.append(fabs(scaled - target))
    check(f"lam={lam}: c_n tau^n n^{{-(r-nu-1)}} -> J_1 = {float(target):+.6f}",
          errs[-1] < mpf('1e-2'), f"n=1600 err={float(errs[-1]):.2e}")
    check(f"lam={lam}: O(1/n) rate (err ratio ~2 as n doubles)",
          mpf('1.7') < errs[-2] / errs[-1] < mpf('2.3'),
          f"err(800)/err(1600)={float(errs[-2] / errs[-1]):.3f}")
    # A wrong exponent (off by one either way) must diverge or vanish.
    for wrong, name in ((1, "n^{r-nu}"), (-1, "n^{r-nu-2}")):
        bad = fabs(mp.re(c_n_exact(1600, lam / mpf(1600) ** 2) * tau ** 1600)
                   * mpf(1600) ** wrong - target)
        check(f"lam={lam}: exponent {name} is refuted", bad > mpf('0.1'),
              f"|err|={float(bad):.3e}")

print("\nALL PASS" if not failures else f"\nFAILURES: {failures}")
sys.exit(1 if failures else 0)
