#!/usr/bin/env python3
"""The endpoint multiplicities of eq:Pnk are the closed forms eq:delta0, eq:delta1.

The paper normalizes the staircase determinant of eq:candD by its structural factor,

    P_{n,k}(p) = D_{n,k}(p) / p^k                                     (eq:Pnk)

and records delta_0(n,k), delta_1(n,k) for the multiplicities of p = 0 and p = 1 as
zeros of P_{n,k}.  The closed forms are quoted from the companion classification, where
they read

    delta_0(n,k) = sum_{j=1}^{k-b} ceil((n - a - j + 1)/(a - b))   if a > b and k > b,
                 = 0                                              otherwise,
    delta_1(n,k) = sum_{j=1}^{k-a} ceil((n - b - j + 1)/(b - a))   if b > a and k > a,
                 = 0                                              otherwise,

the ceilings taken over Z, so a negative numerator is allowed.  Equivalently, on the
staircase domain n >= k the valuation of the unnormalized determinant is

    ord_{p=0} D_{n,k} = k + delta_0(n,k)                           (eq:app-order-delta)
                      = b + sum_{j=1}^{k-b} ceil((n - b - j + 1)/(a - b))
                                                                  (eq:app-order-raw)

for b < k <= a, and k for k <= b.

`lean/EdreiRecon/Terminal.lean` takes the sum of k - b ceilings as given and computes its
density; what this script tests is the step before that, the identification of the sum with
the multiplicity, which is the statement `lean/EdreiRecon/EndpointOrder.lean` proves.

Sections.

  1.  The valuation at p = 0 against eq:app-order-delta and eq:app-order-raw, over a
      sweep of (a, b, k, n) with explicit positive rational roots.  D_{n,k} is built as
      an exact sympy determinant in p from the symbol coefficients, and its order of
      vanishing is read off the Poly representation.  Includes the k <= b stratum, where
      the closed form gives 0, and the a <= b stratum, where it gives 0 for a different
      reason.

  2.  The valuation at p = 1, the mirror statement eq:app-order-one.

  3.  Independence of the root values.  The multiplicity is a function of (a, b, k, n)
      alone, so a second unrelated choice of roots at the same shape must give the same
      order.  This is the clause that would fail if the closed form were only generically
      correct.

  4.  The two closed forms of eq:app-packing-bound: the ceiling sum equals
      s*floor(L/r) + min(s, L mod r) with r = a - b, s = k - b, L = n - b, and the
      periodic set eq:app-periodic-set attains it while meeting every window constraint.

  5.  The Z-valued reading of the ceilings.  At a negative numerator the eq:delta0
      convention and the clamped reading that replaces a negative numerator by 0 agree
      on the staircase domain n >= k, which is what lets the Lean carry ceilDivInt over Z
      with no sign hypothesis.

Exact rational arithmetic throughout, via sympy over QQ.
"""

from fractions import Fraction as F
import itertools
import math

import sympy


# ---------------------------------------------------------------------------
# The symbol and the staircase determinant of eq:candD.
# ---------------------------------------------------------------------------

def symbol_coeffs(alphas, betas, m_max):
    """Coefficients d_0, ..., d_{m_max} of D(z) = prod(1 + a_i z) / prod(1 - b_j z).

    Exact rationals.  The numerator is a finite product, the denominator a geometric
    convolution truncated at m_max.
    """
    d = [F(0)] * (m_max + 1)
    d[0] = F(1)
    for a in alphas:
        out = [F(0)] * (m_max + 1)
        for m in range(m_max + 1):
            out[m] = d[m] + (F(a) * d[m - 1] if m else F(0))
        d = out
    for b in betas:
        out = [F(0)] * (m_max + 1)
        for m in range(m_max + 1):
            out[m] = d[m] + (F(b) * out[m - 1] if m else F(0))
        d = out
    return d


def staircase_poly(alphas, betas, k, n):
    """D_{n,k}(p) of eq:candD as an exact sympy polynomial in p."""
    p = sympy.Symbol("p")
    d = symbol_coeffs(alphas, betas, k + n + 2)
    rows = []
    for i in range(n):
        row = []
        for j in range(n):
            m = k + j - i
            if m < 0:
                row.append(sympy.Integer(0))
            elif m == 0:
                row.append(sympy.Integer(1))
            else:
                row.append(p * sympy.Rational(d[m].numerator, d[m].denominator))
        rows.append(row)
    return sympy.Poly(sympy.Matrix(rows).det(method="berkowitz"), p)


def ord_at(poly, point):
    """Order of vanishing of an exact polynomial at `point`."""
    p = poly.gen
    q = sympy.Poly(poly.as_expr().subs(p, p + point), p)
    if q.is_zero:
        return None
    coeffs = q.all_coeffs()[::-1]
    for m, c in enumerate(coeffs):
        if sympy.simplify(c) != 0:
            return m
    return None


# ---------------------------------------------------------------------------
# The closed forms eq:delta0, eq:delta1 and eq:app-order-raw.
# ---------------------------------------------------------------------------

def ceil_div(x, r):
    """ceil(x/r) over Z for r > 0.  Negative x is allowed, as eq:delta0 requires."""
    return -((-x) // r)


def delta0(n, k, a, b):
    if a > b and k > b:
        return sum(ceil_div(n - a - j + 1, a - b) for j in range(1, k - b + 1))
    return 0


def delta1(n, k, a, b):
    return delta0(n, k, b, a)


def raw_order(n, k, a, b):
    """eq:app-order-raw, for b < k <= a."""
    return b + sum(ceil_div(n - b - j + 1, a - b) for j in range(1, k - b + 1))


def predicted_ord_zero(n, k, a, b):
    """k + delta_0(n,k), the prediction of eq:app-order-delta."""
    return k + delta0(n, k, a, b)


# ---------------------------------------------------------------------------
# 1.  The valuation at p = 0.
# ---------------------------------------------------------------------------

ROOTS_A = [F(1), F(2), F(1, 3), F(5, 2), F(3)]
ROOTS_B = [F(1, 2), F(3, 4), F(2, 5), F(1)]

ROOTS_A2 = [F(7, 3), F(1, 5), F(4), F(9, 7), F(2, 9)]
ROOTS_B2 = [F(5, 3), F(1, 7), F(8, 5), F(3, 2)]


def sweep(a_max=3, b_max=2, n_max=7, roots_a=ROOTS_A, roots_b=ROOTS_B):
    """(a, b, k, n) with n >= k, k <= max(a,b), and the corresponding determinant."""
    for a in range(0, a_max + 1):
        for b in range(0, b_max + 1):
            R = max(a, b)
            if R == 0:
                continue
            for k in range(1, R + 1):
                for n in range(k, n_max + 1):
                    yield a, b, k, n, roots_a[:a], roots_b[:b]


checked_zero = 0
for a, b, k, n, al, be in sweep():
    poly = staircase_poly(al, be, k, n)
    assert not poly.is_zero, f"D_{{{n},{k}}} vanishes identically at a={a}, b={b}"
    got = ord_at(poly, 0)
    want = predicted_ord_zero(n, k, a, b)
    assert got == want, (
        f"ord_{{p=0}} D_{{{n},{k}}} = {got}, closed form k + delta_0 = {want} "
        f"at a={a}, b={b}"
    )
    if b < k <= a:
        assert got == raw_order(n, k, a, b), (
            f"eq:app-order-raw disagrees with eq:app-order-delta at "
            f"(a,b,k,n)=({a},{b},{k},{n}): {raw_order(n,k,a,b)} vs {got}"
        )
    if k <= b:
        assert got == k, f"eq:app-order-small-k fails at (a,b,k,n)=({a},{b},{k},{n})"
    checked_zero += 1

assert checked_zero >= 60, f"section 1 covered only {checked_zero} shapes"


# ---------------------------------------------------------------------------
# 2.  The valuation at p = 1.
# ---------------------------------------------------------------------------

checked_one = 0
for a, b, k, n, al, be in sweep():
    poly = staircase_poly(al, be, k, n)
    got = ord_at(poly, 1)
    want = delta1(n, k, a, b)
    assert got == want, (
        f"ord_{{p=1}} D_{{{n},{k}}} = {got}, closed form delta_1 = {want} "
        f"at a={a}, b={b}"
    )
    checked_one += 1

assert checked_one == checked_zero


# ---------------------------------------------------------------------------
# 3.  Independence of the root values.
# ---------------------------------------------------------------------------

checked_indep = 0
for a, b, k, n, _al, _be in sweep(a_max=3, b_max=2, n_max=6):
    p1 = staircase_poly(ROOTS_A[:a], ROOTS_B[:b], k, n)
    p2 = staircase_poly(ROOTS_A2[:a], ROOTS_B2[:b], k, n)
    assert ord_at(p1, 0) == ord_at(p2, 0), (
        f"ord at p=0 depends on the root values at (a,b,k,n)=({a},{b},{k},{n})"
    )
    assert ord_at(p1, 1) == ord_at(p2, 1), (
        f"ord at p=1 depends on the root values at (a,b,k,n)=({a},{b},{k},{n})"
    )
    checked_indep += 1

assert checked_indep >= 40


# ---------------------------------------------------------------------------
# 4.  The two closed forms of eq:app-packing-bound, and the periodic minimizer.
# ---------------------------------------------------------------------------

def ceiling_sum(r, s, L):
    return sum(ceil_div(L - j + 1, r) for j in range(1, s + 1))


def periodic_set(r, s, L):
    """eq:app-periodic-set in the tail coordinate: {x < L : x mod r < s}."""
    return {x for x in range(L) if x % r < s}


checked_pack = 0
for r in range(1, 7):
    for s in range(1, r + 1):
        for L in range(0, 4 * r + 3):
            lhs = ceiling_sum(r, s, L)
            rhs = s * (L // r) + min(s, L % r)
            assert lhs == rhs, f"eq:app-packing-bound closed forms differ at r={r},s={s},L={L}"
            E = periodic_set(r, s, L)
            assert len(E) == rhs, f"eq:app-periodic-set misses the bound at r={r},s={s},L={L}"
            if s <= L:
                assert set(range(s)) <= E, "the periodic set omits a prescribed initial site"
            # every window of r consecutive sites inside the domain carries >= s points
            for t in range(0, L - r + 1):
                assert len({x for x in E if t <= x < t + r}) >= s, (
                    f"eq:app-periodic-set fails the window condition at r={r},s={s},L={L},t={t}"
                )
            # no admissible set is smaller, checked exhaustively on small L
            if L <= 12:
                best = None
                for size in range(0, L + 1):
                    for E2 in itertools.combinations(range(L), size):
                        S = set(E2)
                        if not set(range(min(s, L))) <= S:
                            continue
                        if all(
                            len({x for x in S if t <= x < t + r}) >= s
                            for t in range(0, L - r + 1)
                        ):
                            best = size
                            break
                    if best is not None:
                        break
                assert best == rhs, (
                    f"lem:app-packing minimum is {best}, closed form {rhs} "
                    f"at r={r},s={s},L={L}"
                )
            checked_pack += 1

assert checked_pack >= 100


# ---------------------------------------------------------------------------
# 5.  The Z-valued ceilings against the clamped reading.
# ---------------------------------------------------------------------------

def delta0_clamped(n, k, a, b):
    """eq:delta0 with a negative numerator replaced by 0."""
    if a > b and k > b:
        return sum(max(0, ceil_div(n - a - j + 1, a - b)) for j in range(1, k - b + 1))
    return 0


negative_numerator_seen = 0
for a in range(1, 5):
    for b in range(0, a):
        for k in range(b + 1, a + 1):
            for n in range(k, 12):
                assert delta0(n, k, a, b) == delta0_clamped(n, k, a, b), (
                    f"the Z reading and the clamped reading differ at "
                    f"(a,b,k,n)=({a},{b},{k},{n})"
                )
                assert delta0(n, k, a, b) >= 0
                for j in range(1, k - b + 1):
                    if n - a - j + 1 < 0:
                        negative_numerator_seen += 1
                # the shift carrying eq:app-order-raw to eq:app-order-delta, over Z
                for j in range(1, k - b + 1):
                    assert ceil_div(n - b - j + 1, a - b) == 1 + ceil_div(n - a - j + 1, a - b)

assert negative_numerator_seen > 0, "section 5 never exercised a negative numerator"

# The documented instance: a=2, b=0, k=1, n=1, j=1 has numerator -1.
assert ceil_div(1 - 2 - 1 + 1, 2 - 0) == 0
assert delta0(1, 1, 2, 0) == 0

print(f"section 1: {checked_zero} shapes, ord at p=0 matches k + delta_0")
print(f"section 2: {checked_one} shapes, ord at p=1 matches delta_1")
print(f"section 3: {checked_indep} shapes, orders independent of the root values")
print(f"section 4: {checked_pack} (r,s,L), packing bound sharp and attained")
print(f"section 5: {negative_numerator_seen} negative-numerator ceilings, Z reading = clamped")
print("ALL PASS")
