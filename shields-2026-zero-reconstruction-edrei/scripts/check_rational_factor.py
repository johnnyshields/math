#!/usr/bin/env python3
"""eq:rational-factor as a single statement: both strata, both parities, k = R included.

thm:rational-orders states, for n >= k and k <= R = max(a,b),

    D_{n,k}(p) = p^{k + delta_0(n,k)} (1-p)^{delta_1(n,k)} Dhat_{n,k}(p),
    Dhat_{n,k}(0) * Dhat_{n,k}(1) != 0,                               (eq:rational-factor)

with only one excess exponent able to be nonzero, and

    D_{n,k} == 0  <=>  k > R and n > b.                               (eq:rational-cutoff)

check_delta_zero_multiplicity.py tests the two endpoint valuations separately.  What is
tested here is the joint statement, over the hypothesis box a Lean form has to carry:

  * both strata, b <= a and a < b, the second reached by exterior duality;
  * both parities of k, since the residual *sign* statements of thm:rational-sturm need
    k odd and the factorization itself must not;
  * the terminal rank k = R, which the sign statements exclude and eq:rational-factor
    does not;
  * b = 0 and a = 0, where one alphabet is empty.

Sections.

  1.  The factorization itself.  D_{n,k} is divided by p^{k+delta_0} (1-p)^{delta_1} in
      exact arithmetic; the division must be exact, and the quotient must be nonzero at
      both p = 0 and p = 1.  Failure of exactness or a vanishing endpoint value is an
      assertion failure, not a warning.

  2.  Exclusivity.  delta_0 * delta_1 = 0 at every shape, which is the last sentence of
      thm:rational-orders.

  3.  The boundary of the hypothesis box.  At k > R on the staircase domain D_{n,k}
      vanishes identically, so k <= R is not a convenience.  At k = R it does not, so
      the bound is attained.

  4.  The duality identity the dual stratum is transported along: delta_1(n,k,a,b) is
      delta_0(n,k,b,a), and the order at p = 1 of the symbol equals the order at p = 0
      of the swapped symbol, less the pole order k.

Exact rational arithmetic throughout, via sympy over QQ.
"""

import itertools
from fractions import Fraction as F

import sympy


# ---------------------------------------------------------------------------
# The symbol and the staircase determinant of eq:candD.
# ---------------------------------------------------------------------------

def symbol_coeffs(alphas, betas, m_max):
    """Coefficients d_0, ..., d_{m_max} of D(z) = prod(1 + a_i z) / prod(1 - b_j z)."""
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


# ---------------------------------------------------------------------------
# The closed forms eq:delta0, eq:delta1.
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


# ---------------------------------------------------------------------------
# Shapes.  Two unrelated root choices, so a coincidence at one alphabet does not
# carry a section on its own.
# ---------------------------------------------------------------------------

ROOTS_A = [F(1, 2), F(3), F(5, 3), F(7, 4)]
ROOTS_B = [F(2, 3), F(11, 5), F(1, 7), F(9, 2)]
ROOTS_A2 = [F(13, 6), F(1, 9), F(4), F(17, 8)]
ROOTS_B2 = [F(5, 4), F(3, 11), F(19, 7), F(6)]


def shapes():
    """(a, b, k, n) with n >= k, k <= max(a,b), and both alphabets nonempty or not."""
    out = []
    for a in range(0, 4):
        for b in range(0, 4):
            R = max(a, b)
            if R == 0:
                continue
            for k in range(1, R + 1):
                for n in range(k, k + 5):
                    out.append((a, b, k, n))
    return out


# ---------------------------------------------------------------------------
# Section 1: the factorization.
# ---------------------------------------------------------------------------

def section_factorization():
    p = sympy.Symbol("p")
    count = 0
    parity = {0: 0, 1: 0}
    terminal = 0
    dual = 0
    for (a, b, k, n) in shapes():
        for (RA, RB) in ((ROOTS_A, ROOTS_B), (ROOTS_A2, ROOTS_B2)):
            alphas, betas = RA[:a], RB[:b]
            D = staircase_poly(alphas, betas, k, n)
            assert not D.is_zero, ("D vanishes identically at k <= R", a, b, k, n)
            e0 = k + delta0(n, k, a, b)
            e1 = delta1(n, k, a, b)
            factor = sympy.Poly(p ** e0 * (1 - p) ** e1, p)
            Dhat, rem = sympy.div(D, factor)
            assert rem.is_zero, ("eq:rational-factor is not an exact division",
                                 a, b, k, n, e0, e1)
            v0 = Dhat.eval(0)
            v1 = Dhat.eval(1)
            assert sympy.simplify(v0) != 0, ("Dhat(0) = 0", a, b, k, n)
            assert sympy.simplify(v1) != 0, ("Dhat(1) = 0", a, b, k, n)
            # The exponents are exactly the endpoint multiplicities, not merely
            # lower bounds: dividing by one more power must leave a remainder.
            more0 = sympy.div(D, sympy.Poly(p ** (e0 + 1) * (1 - p) ** e1, p))[1]
            more1 = sympy.div(D, sympy.Poly(p ** e0 * (1 - p) ** (e1 + 1), p))[1]
            assert not more0.is_zero, ("p-order is larger than k + delta_0", a, b, k, n)
            assert not more1.is_zero, ("(1-p)-order is larger than delta_1", a, b, k, n)
            count += 1
            parity[k % 2] += 1
            if k == max(a, b):
                terminal += 1
            if a < b:
                dual += 1
    print(f"  section 1: {count} shapes, eq:rational-factor exact with Dhat(0)Dhat(1) != 0")
    print(f"             {parity[1]} odd k, {parity[0]} even k, "
          f"{terminal} at k = R, {dual} on the dual stratum a < b")
    assert parity[0] > 0 and parity[1] > 0 and terminal > 0 and dual > 0


# ---------------------------------------------------------------------------
# Section 2: exclusivity.
# ---------------------------------------------------------------------------

def section_exclusive():
    count = 0
    both_seen = {0: 0, 1: 0}
    for a in range(0, 6):
        for b in range(0, 6):
            for k in range(1, 8):
                for n in range(k, k + 8):
                    d0, d1 = delta0(n, k, a, b), delta1(n, k, a, b)
                    assert d0 * d1 == 0, ("both excess exponents nonzero", a, b, k, n)
                    assert d0 >= 0 and d1 >= 0, ("negative excess exponent", a, b, k, n)
                    if d0 > 0:
                        both_seen[0] += 1
                    if d1 > 0:
                        both_seen[1] += 1
                    count += 1
    print(f"  section 2: {count} shapes, delta_0 * delta_1 = 0 and both nonnegative")
    print(f"             {both_seen[0]} with delta_0 > 0, {both_seen[1]} with delta_1 > 0")
    assert both_seen[0] > 0 and both_seen[1] > 0


# ---------------------------------------------------------------------------
# Section 3: the boundary of the hypothesis box, eq:rational-cutoff.
# ---------------------------------------------------------------------------

def section_cutoff():
    vanish = 0
    attain = 0
    for a in range(0, 4):
        for b in range(0, 4):
            R = max(a, b)
            if R == 0:
                continue
            alphas, betas = ROOTS_A[:a], ROOTS_B[:b]
            for k in range(R + 1, R + 3):
                for n in range(k, k + 3):
                    D = staircase_poly(alphas, betas, k, n)
                    assert D.is_zero, ("k > R but D is not identically zero", a, b, k, n)
                    vanish += 1
            k = R
            for n in range(k, k + 3):
                D = staircase_poly(alphas, betas, k, n)
                assert not D.is_zero, ("k = R but D vanishes identically", a, b, k, n)
                attain += 1
    print(f"  section 3: {vanish} shapes with k > R vanish identically, "
          f"{attain} with k = R do not")


# ---------------------------------------------------------------------------
# Section 4: the duality the dual stratum is transported along.
# ---------------------------------------------------------------------------

def ord_at(poly, point):
    p = poly.gen
    q = sympy.Poly(poly.as_expr().subs(p, p + point), p)
    if q.is_zero:
        return None
    for m, c in enumerate(q.all_coeffs()[::-1]):
        if sympy.simplify(c) != 0:
            return m
    return None


def section_duality():
    count = 0
    for a in range(0, 4):
        for b in range(0, 4):
            R = max(a, b)
            if R == 0:
                continue
            for k in range(1, R + 1):
                for n in range(k, k + 4):
                    assert delta1(n, k, a, b) == delta0(n, k, b, a)
                    D = staircase_poly(ROOTS_A[:a], ROOTS_B[:b], k, n)
                    Ddual = staircase_poly(ROOTS_B[:b], ROOTS_A[:a], k, n)
                    o1 = ord_at(D, 1)
                    o0d = ord_at(Ddual, 0)
                    assert o1 == o0d - k, ("eq:D-duality shifts the order by k",
                                           a, b, k, n, o1, o0d)
                    assert o1 == delta1(n, k, a, b), ("order at 1 is not delta_1",
                                                      a, b, k, n)
                    count += 1
    print(f"  section 4: {count} shapes, ord_1 D = ord_0 D^dual - k = delta_1")


def main():
    print("eq:rational-factor, joint statement")
    section_factorization()
    section_exclusive()
    section_cutoff()
    section_duality()
    print("ALL PASS")


if __name__ == "__main__":
    main()
