#!/usr/bin/env python3
"""Second route to the residue--Vandermonde identity of Section 6.

The paper's amplitude carries the factor

    Delta(a)^2 / prod_i F'(a_i),

where F = prod_i (z - a_i) * u(z) on a disk on which the cofactor u does not
vanish.  Both the numerator and the denominator vanish when two nodes of the
cluster collide, and lem:packet-regularization asserts that the quotient
nevertheless extends holomorphically through the collision.  What makes that
true is the identity

    prod_i F'(a_i) = (-1)^(k(k-1)/2) * Delta(a)^2 * prod_i u(a_i),                (1)

which names the quotient, away from the collision, as

    Delta(a)^2 / prod_i F'(a_i) = (-1)^(k(k-1)/2) / prod_i u(a_i),               (2)

an expression in which no difference of nodes appears at all.

Delta is the Vandermonde product in the ascending convention

    Delta(a) = prod_{i < j} (a_j - a_i),

which is the one the Lean development and the Andreief expansion both use; the
sign in (1) is convention-dependent, so it is checked rather than recalled.

Four blocks:

  1. The per-node derivative F'(a_i) = u(a_i) * prod_{j != i} (a_i - a_j), with
     the cofactor left as an undetermined function, so that the cancellation of
     its own derivative is exhibited rather than assumed.
  2. The sign: prod_i prod_{j != i} (a_i - a_j) = (-1)^(k(k-1)/2) Delta^2,
     symbolically for small k and at exact rational nodes up to k = 9.
  3. (2) at distinct nodes, and what happens at a collision -- the quotient is
     literally 0/0 there, so the extension is the right-hand side and not an
     evaluation of the left.  The claim that it *is* the extension is checked as
     a limit.
  4. The k = 2 case against eq:packet-discriminant as the paper writes it.
"""

import random
import sys
from fractions import Fraction

import sympy as sp

FAILURES = []


def check(name, cond):
    print(f"  {'PASS' if cond else 'FAIL'}  {name}")
    if not cond:
        FAILURES.append(name)


def vandermonde(nodes, one=sp.Integer(1)):
    """Delta(a) = prod_{i < j} (a_j - a_i)."""
    out = one
    for i in range(len(nodes)):
        for j in range(i + 1, len(nodes)):
            out *= nodes[j] - nodes[i]
    return out


def off_diagonal(nodes, one=sp.Integer(1)):
    """prod_i prod_{j != i} (a_i - a_j), one factor per ordered pair."""
    out = one
    for i in range(len(nodes)):
        for j in range(len(nodes)):
            if i != j:
                out *= nodes[i] - nodes[j]
    return out


def sign(k):
    return (-1) ** (k * (k - 1) // 2)


print("Block 1: the derivative at a node, with an undetermined cofactor")
z = sp.Symbol("z")
u = sp.Function("u")
for k in range(1, 7):
    a = sp.symbols(f"a0:{k}")
    F = sp.prod([z - a[i] for i in range(k)]) * u(z)
    dF = sp.diff(F, z)
    ok = True
    for i in range(k):
        lhs = sp.simplify(dF.subs(z, a[i]))
        rhs = u(a[i]) * sp.prod([a[i] - a[j] for j in range(k) if j != i])
        if sp.simplify(sp.expand(lhs - rhs)) != 0:
            ok = False
    check(f"k={k}: F'(a_i) = u(a_i) prod_{{j!=i}} (a_i - a_j) at every node", ok)
    # The cofactor's own derivative appears multiplied by prod_j (a_i - a_j),
    # which carries the vanishing factor (a_i - a_i).
    coeff = sp.prod([a[0] - a[j] for j in range(k)])
    check(f"k={k}: the coefficient of u'(a_0) vanishes", sp.simplify(coeff) == 0)

print("Block 2: the sign, counted rather than recalled")
for k in range(1, 6):
    a = sp.symbols(f"b0:{k}")
    check(f"k={k}: prod_i prod_{{j!=i}} (a_i-a_j) = (-1)^{k * (k - 1) // 2} Delta^2 (symbolic)",
          sp.simplify(sp.expand(off_diagonal(a) - sign(k) * vandermonde(a) ** 2)) == 0)

random.seed(20260816)
for k in range(2, 10):
    ok = True
    for _ in range(4):
        vals = [Fraction(random.randint(-40, 40), random.randint(1, 12)) for _ in range(k)]
        if len(set(vals)) != k:
            continue
        lhs = off_diagonal(vals, one=Fraction(1))
        rhs = sign(k) * vandermonde(vals, one=Fraction(1)) ** 2
        if lhs != rhs:
            ok = False
    check(f"k={k}: same identity at exact rational nodes", ok)

print("Block 3: the quotient, and what happens at a collision")
k = 3
a = sp.symbols(f"c0:{k}")
ucon = 1 + z + z**2
F = sp.prod([z - a[i] for i in range(k)]) * ucon
dF = sp.diff(F, z)
den = sp.prod([dF.subs(z, a[i]) for i in range(k)])
ext = sign(k) / sp.prod([ucon.subs(z, a[i]) for i in range(k)])
check("k=3: quotient equals the extension at distinct nodes",
      sp.simplify(vandermonde(a) ** 2 / den - ext) == 0)

eps = sp.Symbol("eps", positive=True)
coll = {a[1]: a[0] + eps}
num_c = sp.expand((vandermonde(a) ** 2).subs(coll))
den_c = sp.expand(den.subs(coll))
check("k=3: numerator vanishes as the collision closes", num_c.subs(eps, 0) == 0)
check("k=3: denominator vanishes as the collision closes", sp.simplify(den_c.subs(eps, 0)) == 0)
lim = sp.limit(sp.cancel(num_c / den_c), eps, 0)
check("k=3: the limit of the quotient is the extension",
      sp.simplify(lim - sp.limit(ext.subs(coll), eps, 0)) == 0)

print("Block 4: the two-solution packet, as the paper writes it")
# eq:packet-discriminant:
#     (xi_+ - xi_-)^2 / (F'(xi_+) F'(xi_-)) = -1 / (u(xi_+) u(xi_-)).
x0, x1, u0, u1 = sp.symbols("x0 x1 u0 u1")
d0 = u0 * (x0 - x1)
d1 = u1 * (x1 - x0)
check("k=2 agrees with eq:packet-discriminant",
      sp.simplify((x0 - x1) ** 2 / (d0 * d1) + 1 / (u0 * u1)) == 0)
check("k=2: the sign (-1)^(k(k-1)/2) is -1", sign(2) == -1)

if FAILURES:
    print(f"\nFAILED: {len(FAILURES)}")
    for f in FAILURES:
        print(f"  {f}")
    sys.exit(1)
print("\nOK")
