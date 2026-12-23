#!/usr/bin/env python3
"""Second route to the contour deformation past a packet, Section 6.

The proof of thm:exterior-cluster (iii) moves each variable's contour from
|t| = rho out to |t| = R past the selected cluster, picking up one residue per
pole.  At a collision that step has no meaning termwise: the two residues
diverge with opposite signs.  What survives is their sum, and the collision-safe
form of the deformation is

    oint_rho W(z)/((z-a)(z-b)) dz
        = oint_R W(z)/((z-a)(z-b)) dz  -  2 pi i * [a,b]W,                    (1)

where [a,b]W is the first divided difference, equal to (W(b)-W(a))/(b-a) when
the nodes are distinct and to W'(a) when they coincide.  Nothing in (1)
separates the two poles, so it holds on both sides of the collision.

The mechanism is the two-node Newton form

    W(z) = W(a) + (z-a)[a,b]W + (z-a)(z-b) [a,b,z]W,                          (2)

which divides by no difference of nodes: the first two terms are the Hermite
interpolant, whose contour integrals are computed exactly, and the remainder is
holomorphic across both nodes, so Cauchy-Goursat moves it between the circles
for free.

Four blocks:

  1. (2) as an identity, at distinct nodes and at coincident ones.
  2. (1) by direct numerical quadrature on both circles, at distinct nodes.
  3. (1) through the collision: b -> a along a sequence, the residual in (1)
     staying at quadrature precision throughout, including at b = a exactly.
  4. Why the termwise split fails and this one does not: the two individual
     residues grow without bound as b -> a while their sum, the divided
     difference, converges to W'(a).

Arbitrary precision throughout (mpmath), since the collision block subtracts
quantities that individually diverge.
"""

import sys

import mpmath as mp

mp.mp.dps = 40

FAILURES = []
TOL = mp.mpf(10) ** (-25)


def check(name, cond, detail=""):
    print(f"  {'PASS' if cond else 'FAIL'}  {name}{('  ' + detail) if detail else ''}")
    if not cond:
        FAILURES.append(name)


# A holomorphic test numerator, defined and regular on the whole annulus used
# below, with an honest essential dependence on z (not a polynomial).
def W(z):
    return mp.exp(z / 3) / (z + 4) + mp.cos(z / 2)


def dW(z):
    return mp.diff(W, z)


def divdiff(a, b):
    """[a,b]W, with the coincident case filled in -- Mathlib's `dslope`."""
    if b == a:
        return dW(a)
    return (W(b) - W(a)) / (b - a)


def contour(radius, f):
    """oint_{|z| = radius} f(z) dz."""
    return mp.quad(lambda th: f(radius * mp.expj(th)) * mp.mpc(0, 1) * radius * mp.expj(th),
                   [0, 2 * mp.pi])


RHO = mp.mpf(1) / 2
RAD = mp.mpf(2)
TWO_PI_I = 2 * mp.pi * mp.mpc(0, 1)

print("Block 1: the two-node Newton form")
for (a, b) in [(mp.mpc("0.9", "0.3"), mp.mpc("1.1", "-0.4")),
               (mp.mpc("1.0", "0.0"), mp.mpc("1.0", "0.0")),
               (mp.mpc("-1.2", "0.7"), mp.mpc("-1.2", "0.7"))]:
    worst = mp.mpf(0)
    for z in [mp.mpc("0.7", "0.2"), mp.mpc("-1.5", "0.9"), mp.mpc("0.1", "-1.8")]:
        # [a,b,z]W, the second divided difference, as dslope of dslope.
        if z == b:
            second = mp.diff(lambda t: divdiff(a, t), b)
        else:
            second = (divdiff(a, z) - divdiff(a, b)) / (z - b)
        rhs = W(a) + (z - a) * divdiff(a, b) + (z - a) * (z - b) * second
        worst = max(worst, abs(W(z) - rhs))
    check(f"Newton form at a={mp.nstr(a, 4)}, b={mp.nstr(b, 4)}", worst < TOL,
          f"max |W(z) - RHS| = {mp.nstr(worst, 3)}")

print("Block 2: the deformation at distinct nodes")
for (a, b) in [(mp.mpc("0.9", "0.3"), mp.mpc("1.1", "-0.4")),
               (mp.mpc("-1.3", "0.2"), mp.mpc("0.8", "1.1"))]:
    assert RHO < abs(a) < RAD and RHO < abs(b) < RAD
    def integrand(z, a=a, b=b):
        return W(z) / ((z - a) * (z - b))
    inner = contour(RHO, integrand)
    outer = contour(RAD, integrand)
    resid = inner - (outer - TWO_PI_I * divdiff(a, b))
    check(f"deformation at a={mp.nstr(a, 4)}, b={mp.nstr(b, 4)}", abs(resid) < mp.mpf(10) ** -20,
          f"|residual| = {mp.nstr(abs(resid), 3)}")

print("Block 3: the deformation through the collision")
a = mp.mpc("1.05", "0.35")
for eps in [mp.mpf(10) ** -1, mp.mpf(10) ** -3, mp.mpf(10) ** -6, mp.mpf(10) ** -10, mp.mpf(0)]:
    b = a + eps
    def integrand(z, a=a, b=b):
        return W(z) / ((z - a) * (z - b))
    inner = contour(RHO, integrand)
    outer = contour(RAD, integrand)
    resid = inner - (outer - TWO_PI_I * divdiff(a, b))
    label = "b = a exactly" if eps == 0 else f"b - a = {mp.nstr(eps, 2)}"
    check(f"deformation, {label}", abs(resid) < mp.mpf(10) ** -20,
          f"|residual| = {mp.nstr(abs(resid), 3)}")

# At the collision the cost is W'(a), the derivative -- not a limit taken by hand.
check("at b = a the cost is W'(a)", abs(divdiff(a, a) - dW(a)) < TOL)

print("Block 4: the termwise split diverges where the sum does not")
prev_max_term = None
for eps in [mp.mpf(10) ** -2, mp.mpf(10) ** -4, mp.mpf(10) ** -6, mp.mpf(10) ** -8]:
    b = a + eps
    # The two individual residues of W(z)/((z-a)(z-b)).
    r_a = W(a) / (a - b)
    r_b = W(b) / (b - a)
    total = r_a + r_b
    max_term = max(abs(r_a), abs(r_b))
    check(f"residues sum to the divided difference at eps = {mp.nstr(eps, 2)}",
          abs(total - divdiff(a, b)) < mp.mpf(10) ** -20)
    if prev_max_term is not None:
        check(f"the larger residue has grown, eps = {mp.nstr(eps, 2)}",
              max_term > 50 * prev_max_term,
              f"max|residue| = {mp.nstr(max_term, 3)}, sum = {mp.nstr(abs(total), 4)}")
    prev_max_term = max_term

# The sum stays bounded by a fixed constant across the same sweep.
sums = []
for eps in [mp.mpf(10) ** -2, mp.mpf(10) ** -4, mp.mpf(10) ** -6, mp.mpf(10) ** -8, mp.mpf(0)]:
    sums.append(abs(divdiff(a, a + eps)))
check("the divided difference stays bounded across the collision",
      max(sums) < 2 * min(sums) + 1, f"range {mp.nstr(min(sums), 4)}..{mp.nstr(max(sums), 4)}")

if FAILURES:
    print(f"\nFAILED: {len(FAILURES)}")
    for f in FAILURES:
        print(f"  {f}")
    sys.exit(1)
print("\nOK")
