#!/usr/bin/env python3
r"""Paper section 5 (The quadratic-collision model), Remark 20 (`rem:scalar-fails`).

The remark asserts that within the class `eq:product-intro`, at `r >= 2` the
*conclusion* of `thm:double-pole` at `tauhat_r` fails and not merely its hypothesis:
the radius of convergence of `sum_n B_n(p_r) t^n` is at most the smallest modulus
among the `2r-2` inner solutions of `f(t) = m_r`, hence

    limsup_n |B_n(p_r)|^{1/n} > tauhat_r^{-1},

whereas `eq:critical-asymptotic` would force `|B_n(p_r)|^{1/n} -> tauhat_r^{-1}`.
The two are incompatible, which is the content of the remark.

Test bed: the neutral symbol `f(t) = cos(2 sqrt t)` of `sec:0f1`.  Every negative
critical value equals `-1`, so `m_r = -1` and `p_r = 1/(1-m_r) = 1/2` at every rank,
and the critical points are `tau_m = m^2 pi^2/4` for odd `m`.  At `r = 2` (so
`k = 2r-1 = 3`) the collision sits at `tauhat_2 = tau_3 = 9 pi^2/4`, while the one
inner packet is the double solution `sigma = tau_1 = pi^2/4` of `f(t) = -1`.  This is
the sharpest case available: the inner solution is a genuine double root, exactly the
`2r-2 = 2` inner solutions the remark counts.

At `p_r = 1/2` the generating function collapses,

    F_{1/2}(t) = 1/(1/2 + (1/2) cos(2 sqrt t)) = 2/(1 + cos(2 sqrt t)) = sec^2(sqrt t),

whose nearest singularity is the double pole at `sqrt t = pi/2`, i.e. `t = sigma`.  So
the radius of convergence is `sigma`, not `tauhat_2`, and the gap is a factor of 9.

Two independent routes to the coefficients, both in exact rationals with no float
arithmetic: the reciprocal series of `1 - p + p f` read straight off `eq:GF-intro`,
and the geometric sum `B_n = sum_l p^l [t^n] h(t)^l` with `h = 1 - f`.
"""

from fractions import Fraction

import mpmath as mp
import sympy as sp

mp.mp.dps = 60

R = 2                        # exterior rank index r; k = 2r-1 = 3
NMAX = 220                   # coefficient depth for the limsup ladder
p_r = Fraction(1, 2)         # p_r = 1/(1 - m_r) with m_r = -1

pi2 = sp.pi ** 2
sigma_s = pi2 / 4            # inner double solution of f(t) = -1
tauhat_s = 9 * pi2 / 4       # the collision tau_3


def f_coeffs(n):
    """f(t) = cos(2 sqrt t) = sum_m (-4)^m t^m / (2m)!, exactly."""
    import math
    return [Fraction((-4) ** m, math.factorial(2 * m)) for m in range(n + 1)]


# ---------------------------------------------------------------------------
# Route 1: F_p = 1/(1 - p + p f) inverted as a power series (eq:GF-intro).
# ---------------------------------------------------------------------------
fc = f_coeffs(NMAX)
den = [p_r * c for c in fc]
den[0] += 1 - p_r                                  # 1 - p + p f
assert den[0] == 1, den[0]                         # p_r = 1/2, f(0) = 1
B = [Fraction(0)] * (NMAX + 1)
B[0] = Fraction(1)
for n in range(1, NMAX + 1):
    B[n] = -sum(den[j] * B[n - j] for j in range(1, n + 1))

# ---------------------------------------------------------------------------
# Route 2: the geometric sum B_n = sum_{l=1}^{n} p^l [t^n] h(t)^l, h = 1 - f.
# ---------------------------------------------------------------------------
NCHK = 60
h = [-c for c in fc[: NCHK + 1]]
h[0] += 1                                          # h = 1 - f, h[0] = 0
Bgeo = [Fraction(0)] * (NCHK + 1)
Bgeo[0] = Fraction(1)
hl = [Fraction(0)] * (NCHK + 1)
hl[0] = Fraction(1)                                # h^0
for l in range(1, NCHK + 1):
    hl = [sum(hl[j] * h[n - j] for j in range(n + 1)) for n in range(NCHK + 1)]
    for n in range(l, NCHK + 1):
        Bgeo[n] += p_r ** l * hl[n]
for n in range(NCHK + 1):
    assert Bgeo[n] == B[n], ("two routes disagree at n", n, Bgeo[n], B[n])
print(f"PASS: eq:GF-intro  reciprocal series == geometric sum sum_l p^l [t^n] h^l, "
      f"exact rationals, n <= {NCHK}")

# ---------------------------------------------------------------------------
# The remark's inequality.  |B_n|^{1/n} -> 1/sigma, which strictly exceeds
# 1/tauhat_2; eq:critical-asymptotic would instead force the limit 1/tauhat_2.
# ---------------------------------------------------------------------------
inv_sigma = 4 / mp.pi ** 2                 # 1/sigma  = limsup, the true value
inv_tauhat = 4 / (9 * mp.pi ** 2)          # 1/tauhat_2 = what thm:double-pole would give
assert inv_sigma > inv_tauhat, "test bed is degenerate"

def absB(n):
    return abs(mp.mpf(B[n].numerator) / mp.mpf(B[n].denominator))


rates = []
for n in (50, 100, 150, 200):
    rate = mp.power(absB(n), mp.mpf(1) / n)
    rates.append((n, rate))
    # sigma is a DOUBLE pole of F_{1/2}, so B_n ~ C n sigma^{-n} and the n-th root
    # descends to 1/sigma from above; either way it is far above 1/tauhat_2.
    assert rate > inv_sigma, (n, rate, inv_sigma)
    assert rate > mp.mpf(5) * inv_tauhat, (n, rate, inv_tauhat)
for n, rate in rates:
    print(f"       n={n:<4d} |B_n(p_r)|^(1/n) = {mp.nstr(rate, 12)}   "
          f"(1/sigma = {mp.nstr(inv_sigma, 12)}, 1/tauhat_2 = {mp.nstr(inv_tauhat, 12)})")

# monotone descent to 1/sigma, and convergence there rather than to 1/tauhat_2
for (n0, r0), (n1, r1) in zip(rates, rates[1:]):
    assert r1 < r0, ("n-th root not descending", n0, r0, n1, r1)
last = rates[-1][1]
assert abs(last - inv_sigma) < mp.mpf("0.05") * inv_sigma, (last, inv_sigma)
assert last > mp.mpf(8) * inv_tauhat, (last, inv_tauhat)
print("PASS: rem:scalar-fails  limsup |B_n(p_r)|^{1/n} -> 1/sigma > 1/tauhat_2 "
      f"(ratio tauhat_2/sigma = 9), so eq:critical-asymptotic fails at r={R}")

# The double-pole signature that fixes the radius at sigma: |B_n| sigma^n / n -> const.
sigma_num = mp.pi ** 2 / 4
consts = [absB(n) * mp.power(sigma_num, n) / n for n in (100, 150, 200)]
for c0, c1 in zip(consts, consts[1:]):
    assert abs(c1 - c0) < mp.mpf("0.01") * abs(c0), ("no n sigma^{-n} scaling", c0, c1)
print(f"PASS: rem:scalar-fails  |B_n(p_r)| sigma^n / n -> {mp.nstr(consts[-1], 10)} "
      "(double pole at sigma), so the radius of convergence is exactly sigma")

# The mechanism the remark names: the radius of convergence is set by the INNER
# solution, so it is at most the smallest inner modulus -- strictly below tauhat_r.
assert sp.simplify(tauhat_s / sigma_s - 9) == 0, "neutral geometry moved"
print("PASS: rem:scalar-fails  radius of convergence = sigma = smallest inner "
      "solution modulus of f(t) = m_r, strictly below tauhat_2")

print("\nALL PASS")
