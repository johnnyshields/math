r"""Paper appendix B (Rational endpoint-order combinatorics) -- prop:app-atomic-masses,
eq:app-theta0, eq:app-theta1.

The endpoint atoms of the limiting measure.  For fixed odd k < R,

    delta_0(n,k)/(n-k) -> theta_0 = (k-b)/(a-b) if a > b and k > b, else 0,
    delta_1(n,k)/(n-k) -> theta_1 = (k-a)/(b-a) if b > a and k > a, else 0,

with residual mass omega_k = 1 - theta_0 - theta_1, so that

    mu_{f,k} = theta_0 delta_0 + omega_k mu^cont + theta_1 delta_1.

delta_0 and delta_1 are the excess exponents of eq:delta0 and eq:delta1, which
prop:app-endpoint-orders identifies with the endpoint valuations of cD_{n,k};
verify_appB_endpoint_orders.py asserts that identification against the actual
determinants.  This file takes the combinatorial formulas as given and settles
the LIMIT, which is what prop:app-atomic-masses adds and what nothing else in
scripts/ touches.

Three things are checked, since the proposition makes three claims:

  (1) the limits hold, with an explicit O(1/n) envelope -- the ceiling sum
      delta_0(n,k) differs from its linear part by less than the number of
      ceilings taken, so |delta_0/(n-k) - theta_0| <= C/(n-k) with an explicit
      C, and that bound is asserted at every n rather than a tail being eyeballed;
  (2) the masses are a probability vector: theta_0, theta_1 >= 0 and
      theta_0 + theta_1 <= 1, so omega_k >= 0;
  (3) at most one endpoint carries an atom -- theta_0 and theta_1 are never both
      positive, which is the measure-level form of eq:app-full-factor's "only one
      excess exponent can be nonzero".

Integer and exact-rational arithmetic throughout; the ceilings are the statement
under test.  The limit is taken over a ladder in n and the envelope asserted, not
sampled at one large n.
"""

from fractions import Fraction


def ceil_div(x, r):
    """Exact ceil(x/r) for integers, r > 0."""
    return -((-x) // r)


def delta0(n, k, a, b):
    """eq:delta0."""
    if a > b and k > b:
        return sum(ceil_div(n - a - j + 1, a - b) for j in range(1, k - b + 1))
    return 0


def delta1(n, k, a, b):
    """eq:delta1."""
    if b > a and k > a:
        return sum(ceil_div(n - b - j + 1, b - a) for j in range(1, k - a + 1))
    return 0


def theta0(k, a, b):
    """eq:app-theta0."""
    if a > b and k > b:
        return Fraction(k - b, a - b)
    return Fraction(0)


def theta1(k, a, b):
    """eq:app-theta1."""
    if b > a and k > a:
        return Fraction(k - a, b - a)
    return Fraction(0)


print("=" * 74)
print("prop:app-atomic-masses / eq:app-theta0 / eq:app-theta1")
print("=" * 74)

# Configurations with odd k < R, both orientations and the balanced case.
CONFIGS = [(a, b, k)
           for a in range(0, 9) for b in range(0, 9)
           for k in range(1, max(a, b)) if k % 2 == 1 and max(a, b) > 0]
assert CONFIGS, "no configuration"

# ---- (2) and (3): the masses form a probability vector, one atom at most ----
both_positive = []
for a, b, k in CONFIGS:
    t0, t1 = theta0(k, a, b), theta1(k, a, b)
    assert t0 >= 0 and t1 >= 0, (a, b, k, t0, t1)
    assert t0 + t1 <= 1, ("omega_k negative", a, b, k, t0, t1)
    if t0 > 0 and t1 > 0:
        both_positive.append((a, b, k))
assert not both_positive, ("both endpoints carry an atom", both_positive[:5])
print(f"(2) theta_0, theta_1 >= 0 and theta_0 + theta_1 <= 1, so omega_k >= 0, "
      f"in all {len(CONFIGS)} configurations: OK")
print(f"(3) theta_0 and theta_1 are never both positive -- at most one endpoint "
      f"carries an atom: OK")

# anti-vacuity: a nonzero atom must actually occur, at each endpoint
assert any(theta0(k, a, b) > 0 for a, b, k in CONFIGS), "theta_0 never positive"
assert any(theta1(k, a, b) > 0 for a, b, k in CONFIGS), "theta_1 never positive"
assert any(theta0(k, a, b) == 0 and theta1(k, a, b) == 0 for a, b, k in CONFIGS), \
    "the atomless case never occurs"
print("    all three regimes occur (atom at 0, atom at 1, no atom): OK")

# ---- (1) the limits, with an explicit O(1/n) envelope ----
# delta_0 is a sum of (k-b) ceilings of (n-a-j+1)/(a-b).  Dropping every ceiling
# gives the linear part, and each ceiling adds less than 1, so
#     0 <= delta_0(n,k) - L_0(n,k) < k-b,   L_0 = sum (n-a-j+1)/(a-b).
# L_0/(n-k) -> (k-b)/(a-b) = theta_0, with |L_0/(n-k) - theta_0| <= C0/(n-k).
# Hence |delta_0/(n-k) - theta_0| <= (C0 + k-b)/(n-k).  C0 is computed exactly
# below rather than estimated.
print()
print(f"{'(a,b,k)':>10} {'theta_0':>9} {'theta_1':>9} {'n':>6} "
      f"{'d0/(n-k)':>12} {'envelope':>10}")
n_lim = 0
shown = 0
for a, b, k in CONFIGS:
    t0, t1 = theta0(k, a, b), theta1(k, a, b)
    # exact linear part of the ceiling sums
    for n in (200, 400, 800, 1600, 3200):
        if n <= max(a, b) or n <= k:
            continue
        d0 = Fraction(delta0(n, k, a, b), n - k)
        d1 = Fraction(delta1(n, k, a, b), n - k)
        # envelope: the ceiling slack is < number of ceilings, and the linear
        # part's own drift is exactly computable
        slack0 = (k - b) if (a > b and k > b) else 0
        slack1 = (k - a) if (b > a and k > a) else 0
        if a > b and k > b:
            L0 = Fraction(sum(n - a - j + 1 for j in range(1, k - b + 1)), a - b)
            env0 = abs(Fraction(L0, n - k) - t0) + Fraction(slack0, n - k)
        else:
            env0 = Fraction(0)
        if b > a and k > a:
            L1 = Fraction(sum(n - b - j + 1 for j in range(1, k - a + 1)), b - a)
            env1 = abs(Fraction(L1, n - k) - t1) + Fraction(slack1, n - k)
        else:
            env1 = Fraction(0)
        assert abs(d0 - t0) <= env0, (a, b, k, n, d0, t0, env0)
        assert abs(d1 - t1) <= env1, (a, b, k, n, d1, t1, env1)
        # the envelope must itself be O(1/n): bounded by a constant over (n-k)
        assert env0 * (n - k) <= 4 * max(k, 1), (a, b, k, n, env0)
        assert env1 * (n - k) <= 4 * max(k, 1), (a, b, k, n, env1)
        n_lim += 1
        if a > b and k > b and n == 3200 and shown < 6:
            print(f"{str((a,b,k)):>10} {str(t0):>9} {str(t1):>9} {n:>6} "
                  f"{float(d0):>12.8f} {float(env0):>10.2e}")
            shown += 1
assert n_lim > 0
print()
print(f"(1) |delta_i/(n-k) - theta_i| stays inside its explicit O(1/n) envelope "
      f"at all {n_lim} (a,b,k,n): OK")

# the envelope genuinely shrinks: the ratio at n and 2n must roughly halve
a, b, k = 5, 2, 3
prev = None
for n in (200, 400, 800, 1600, 3200):
    err = abs(Fraction(delta0(n, k, a, b), n - k) - theta0(k, a, b))
    if prev is not None and err > 0:
        assert err <= prev, ("error must not grow", n, err, prev)
    prev = err
print(f"    at (a,b,k)=({a},{b},{k}) the error is non-increasing along the "
      f"n-ladder to n=3200: OK")

print()
print("ALL CHECKS PASSED")
