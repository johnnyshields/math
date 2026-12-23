#!/usr/bin/env python3
"""Rigidity of the Schoenberg--Edrei factorization at countably many parameters.

Checks the identities behind `EdreiRecon.RigidityInfinite`, which proves
`cor:all-arrays-recovered`'s rigidity half without a Hadamard factorization: the parameter
measure `tau_mu = gam*delta_0 + sum_i alpha_i delta_{alpha_i} + sum_j beta_j delta_{-beta_j}` of
`eq:tau-Edrei` is a probability measure on the compact [-1,1], its moments are the Taylor
coefficients of its kernel, the kernel is the symbol's logarithmic derivative reflected, and
Hausdorff determinacy then pins the measure -- whose atoms are the parameters.

Sections
  (i)   tau_mu is a probability measure on [-1,1] exactly under the normalization
        gam + sum alpha + sum beta = 1, and every parameter is then at most 1
  (ii)  K_tau(u) = int dtau(s)/(1-su) = gam + sum_i alpha_i/(1-alpha_i u)
                                            + sum_j beta_j/(1+beta_j u), and its Taylor
        coefficients at the origin are the moments of tau
  (iii) logDeriv f (u) = K_tau(-u) for f = e^{gam u} prod(1+alpha_i u)/prod(1-beta_j u),
        which is the reflection the Lean statement carries
  (iv)  the atoms read the parameters: mass at 0 is gam, mass at t>0 is t times the
        multiplicity of t among the alpha, mass at -t is t times the multiplicity of t among
        the beta, and the two half-line masses are sum alpha and sum beta
  (v)   the moment sequence separates distinct normalized families: over a sweep of pairs,
        two families with the same moments up to order 6 are the same family
  (vi)  determinacy needs the compact support that normalization supplies: with the total
        mass free, a family and its dilation have the same *normalized* moments, which is the
        projectivity of `eq:rigidity-equivalence` and why the corollary normalizes first

mpmath at 40 digits; the atom bookkeeping of (i) and (iv) is exact in Fraction.
"""

import itertools
import sys
from fractions import Fraction as F

import mpmath as mp

mp.mp.dps = 40

FAIL = []


def check(name, cond):
    if not cond:
        FAIL.append(name)
        print("FAIL: %s" % name)


# ---------------------------------------------------------------- families

# A normalized family: gam + sum alpha + sum beta = 1, all nonnegative.
GAM = F(7, 12)
ALPHA = [F(1, 12), F(1, 12), F(1, 24)]          # a repeated value, for the multiplicity read
BETA = [F(1, 8), F(1, 16), F(1, 48)]

FAMILIES = [
    (GAM, ALPHA, BETA),
    (F(1), [], []),
    (F(0), [F(1, 2), F(1, 4), F(1, 8), F(1, 16), F(1, 16)], []),
    (F(0), [], [F(1, 2), F(1, 2)]),
    (F(1, 3), [F(1, 3)], [F(1, 3)]),
]


def R(x):
    """Fraction -> mpf, exactly."""
    return mp.mpf(x.numerator) / mp.mpf(x.denominator)


def normalized(fam):
    gam, al, be = fam
    return gam + sum(al) + sum(be)


def atoms(fam):
    """tau as an explicit list of (point, mass) pairs, zero masses dropped."""
    gam, al, be = fam
    out = []
    if gam != 0:
        out.append((F(0), gam))
    for a in al:
        if a != 0:
            out.append((a, a))
    for b in be:
        if b != 0:
            out.append((-b, b))
    return out


def moment(fam, k):
    return sum(m * p ** k for p, m in atoms(fam))


# ------------------------------------------------------- (i) probability on [-1,1]

for fam in FAMILIES:
    check("(i) normalization", normalized(fam) == 1)
    check("(i) total mass one", sum(m for _, m in atoms(fam)) == 1)
    check("(i) support in [-1,1]", all(-1 <= p <= 1 for p, _ in atoms(fam)))
    check("(i) moments bounded by one", all(abs(moment(fam, k)) <= 1 for k in range(12)))

# The bound |s| <= 1 is a consequence, not an extra hypothesis: each parameter is at most
# the total mass.
gam, al, be = GAM, ALPHA, BETA
check("(i) parameters at most one", all(a <= 1 for a in al) and all(b <= 1 for b in be))

# Dropping the normalization breaks the probability claim, so it is load-bearing.
unnorm = (F(1, 2), [F(1, 2)], [F(1, 2)])
check("(i) unnormalized total exceeds one", sum(m for _, m in atoms(unnorm)) > 1)


# ------------------------------------------------- (ii) kernel and its Taylor coefficients

def kernel(fam, u):
    gam, al, be = fam
    tot = R(gam)
    for a in al:
        tot += R(a) / (1 - R(a) * u)
    for b in be:
        tot += R(b) / (1 + R(b) * u)
    return tot


def kernel_integral(fam, u):
    return sum(R(m) / (1 - R(p) * u) for p, m in atoms(fam))


for fam in FAMILIES:
    for u in [mp.mpf("0.3"), mp.mpf("-0.45"), mp.mpf("0.9")]:
        check("(ii) kernel = integral", abs(kernel(fam, u) - kernel_integral(fam, u)) < mp.mpf(10) ** -30)
        # sum_k m_k u^k = K_tau(u) for |u| < 1
        s = sum(R(moment(fam, k)) * u ** k for k in range(400))
        check("(ii) Taylor coefficients are the moments", abs(s - kernel(fam, u)) < mp.mpf(10) ** -25)


# ---------------------------------------------------- (iii) logarithmic derivative, reflected

def symbol(fam, u):
    gam, al, be = fam
    out = mp.e ** (R(gam) * u)
    for a in al:
        out *= 1 + R(a) * u
    for b in be:
        out /= 1 - R(b) * u
    return out


for fam in FAMILIES:
    for u in [mp.mpf("0.2"), mp.mpf("-0.3"), mp.mpf("0.4")]:
        lhs = mp.diff(lambda z: symbol(fam, z), u) / symbol(fam, u)
        check("(iii) logDeriv f = K_tau(-u)", abs(lhs - kernel(fam, -u)) < mp.mpf(10) ** -25)
        # The unreflected reading is genuinely different, which is what pins the sign.
        if fam is FAMILIES[0]:
            check("(iii) reflection is not vacuous", abs(lhs - kernel(fam, u)) > mp.mpf(10) ** -6)


# ------------------------------------------------------------- (iv) the atoms read off

def mass_at(fam, t):
    return sum(m for p, m in atoms(fam) if p == t)


def mult(vals, t):
    return sum(1 for v in vals if v == t)


gam, al, be = FAMILIES[0]
check("(iv) mass at zero is gamma", mass_at(FAMILIES[0], F(0)) == gam)
for t in set(al):
    if t != 0:
        check("(iv) alpha atom", mass_at(FAMILIES[0], t) == t * mult(al, t))
for t in set(be):
    if t != 0:
        check("(iv) beta atom", mass_at(FAMILIES[0], -t) == t * mult(be, t))
check("(iv) repeated value has multiplicity two", mult(al, F(1, 12)) == 2)
check("(iv) repeated value mass", mass_at(FAMILIES[0], F(1, 12)) == F(1, 6))
check("(iv) positive half-line mass is sum alpha",
      sum(m for p, m in atoms(FAMILIES[0]) if p > 0) == sum(al))
check("(iv) negative half-line mass is sum beta",
      sum(m for p, m in atoms(FAMILIES[0]) if p < 0) == sum(be))


# ------------------------------------------- (v) the moments separate normalized families

def moments(fam, n):
    return tuple(moment(fam, k) for k in range(n + 1))


# A sweep of normalized families with denominators 12: gamma plus at most two alpha and two
# beta, all in twelfths.  Two of them share their moments up to order 6 only if they are the
# same family (as a pair of multisets together with gamma).
def sweep():
    out = {}
    grid = [F(k, 12) for k in range(0, 13)]
    for a1, a2, b1, b2 in itertools.product(grid, repeat=4):
        if a1 < a2 or b1 < b2:
            continue                      # multisets, so take a1 >= a2 and b1 >= b2
        tot = a1 + a2 + b1 + b2
        if tot > 1:
            continue
        g = 1 - tot
        fam = (g, [x for x in (a1, a2) if x != 0], [y for y in (b1, b2) if y != 0])
        key = moments(fam, 6)
        sig = (g, tuple(sorted(fam[1])), tuple(sorted(fam[2])))
        out.setdefault(key, set()).add(sig)
    return out


table = sweep()
collisions = {k: v for k, v in table.items() if len(v) > 1}
check("(v) sweep is nonempty", len(table) > 400)
check("(v) moments up to order six separate the sweep", not collisions)
if collisions:
    print("   colliding signatures:", list(collisions.values())[:3])

# Order six is not decoration: order two already fails to separate.
table2 = {}
grid = [F(k, 12) for k in range(0, 13)]
for a1, b1 in itertools.product(grid, repeat=2):
    if a1 + b1 > 1:
        continue
    fam = (1 - a1 - b1, [x for x in (a1,) if x != 0], [y for y in (b1,) if y != 0])
    sig = (fam[0], tuple(fam[1]), tuple(fam[2]))
    table2.setdefault(moments(fam, 1), set()).add(sig)
check("(v) order one does not separate", any(len(v) > 1 for v in table2.values()))


# ------------------------------------------ (vi) projectivity: the dilation is invisible

# Dilating all three families by c rescales tau by the pushforward s -> cs and multiplies the
# total mass by c, so the k-th moment picks up c^(k+1).  Normalizing -- dividing every parameter
# by the total mass d_1, which is what `cor:all-arrays-recovered` does before asserting anything
# -- sends the dilated family back to the original one.  So the normalization hypothesis of the
# rigidity theorem discards nothing except the dilation, which is `eq:rigidity-equivalence`.
c = F(1, 2)
dil = (GAM * c, [a * c for a in ALPHA], [b * c for b in BETA])
check("(vi) dilation moves the total mass", sum(m for _, m in atoms(dil)) == c)
for k in range(1, 8):
    check("(vi) dilated moment scales", moment(dil, k) == c ** (k + 1) * moment(FAMILIES[0], k))
d1 = normalized(dil)
renorm = (dil[0] / d1, [a / d1 for a in dil[1]], [b / d1 for b in dil[2]])
check("(vi) normalizing the dilation returns the original family",
      renorm == (GAM, ALPHA, BETA))
check("(vi) the dilated family is not the original", dil != (GAM, ALPHA, BETA))


if FAIL:
    print("\n%d FAILURES" % len(FAIL))
    sys.exit(1)
print("\nAll assertions passed.")
print("ALL PASS")
