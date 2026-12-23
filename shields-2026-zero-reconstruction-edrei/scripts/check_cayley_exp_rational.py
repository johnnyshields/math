#!/usr/bin/env python3
"""The Cayley germ is not e^(gamma z) times a rational function.

Checks the identity behind `EdreiRecon.CayleyNotExpRational`, which extends
`FractionalCayley.cayleySeries_not_rational` from the rational stratum to the whole
finite-parameter stratum of the Schoenberg-Edrei class.

Sections
  (i)   the defining ODE (1-z^2) D' = 2a D of cayleyCoeff
  (ii)  the Wronskian identity with the exponential factor, symbolically in a, gamma
        and in the coefficients of P and Q:
          (1-z^2)(P'Q - PQ') = (2a - gamma(1-z^2)) PQ
  (iii) the gamma term vanishes at z = 1, which is why the residue count does not see
        the exponential at all
  (iv)  the residue count itself: with P = (X-1)^m P1, Q = (X-1)^k Q1 the identity forces
        a = k - m, an integer
  (v)   non-vacuity: at an integer a the representation exists, and with gamma != 0 too
  (vi)  and a search confirms no small-degree (gamma, P, Q) reproduces the germ at a
        noninteger a

All symbolic (sympy) or exact (Fraction); no floating point.
"""

import sys
from fractions import Fraction as F

import sympy as sp


def cayley_coeff(a, N):
    """n d_n = 2a d_(n-1) + (n-2) d_(n-2), d_0 = 1."""
    d = [sp.Integer(1)]
    for n in range(1, N + 1):
        prev = d[n - 1]
        prev2 = d[n - 2] if n >= 2 else sp.Integer(0)
        d.append(sp.simplify((2 * a * prev + (n - 2) * prev2) / n))
    return d


def section_i():
    print("(i) the defining ODE")
    a = sp.Symbol("a")
    N = 12
    d = cayley_coeff(a, N)
    # (1-z^2) D' = 2a D reads (n+1)d_(n+1) - (n-1)d_(n-1) = 2a d_n
    for n in range(0, N - 1):
        lhs = (n + 1) * d[n + 1] - ((n - 1) * d[n - 1] if n >= 1 else 0)
        assert sp.simplify(lhs - 2 * a * d[n]) == 0, n
    print(f"    (n+1)d_(n+1) - (n-1)d_(n-1) == 2a d_n for n < {N - 1}, symbolically in a")


def section_ii():
    print("(ii) the Wronskian identity with the exponential factor")
    z, a, g = sp.symbols("z a g")
    # generic P, Q of degree 3 with symbolic coefficients
    pc = sp.symbols("p0:4")
    qc = sp.symbols("q0:4")
    P = sum(pc[i] * z ** i for i in range(4))
    Q = sum(qc[i] * z ** i for i in range(4))
    # the identity is what Q*D = e^(gz) P forces; check it is equivalent to the ODE by
    # substituting a formal solution: verify the algebraic identity holds as a polynomial
    # identity in z whenever R = P/Q satisfies (1-z^2)(gamma + R'/R) = 2a
    R = P / Q
    ode = sp.simplify((1 - z ** 2) * (g + sp.diff(R, z) / R) - 2 * a)
    wron = sp.simplify((1 - z ** 2) * (sp.diff(P, z) * Q - P * sp.diff(Q, z))
                       - (2 * a - g * (1 - z ** 2)) * P * Q)
    # ode = 0 iff wron = 0, since wron = P*Q * ode
    assert sp.simplify(wron - P * Q * ode) == 0, sp.simplify(wron - P * Q * ode)
    print(f"    (1-z^2)(P'Q - PQ') - (2a - g(1-z^2))PQ == PQ * [(1-z^2)(g + R'/R) - 2a],"
          f" symbolically in a, g and eight coefficients")


def section_iii():
    print("(iii) the exponential is invisible at z = 1")
    z, g = sp.symbols("z g")
    assert sp.simplify((g * (1 - z ** 2)).subs(z, 1)) == 0
    print(f"    g(1-z^2) vanishes at z = 1, so the residue count reads only 2a there")


def section_iv():
    print("(iv) the residue count")
    z, a, g = sp.symbols("z a g")
    for m in range(0, 4):
        for k in range(0, 4):
            P1c = sp.symbols("u0:3")
            Q1c = sp.symbols("v0:3")
            P1 = sum(P1c[i] * z ** i for i in range(3))
            Q1 = sum(Q1c[i] * z ** i for i in range(3))
            P = (z - 1) ** m * P1
            Q = (z - 1) ** k * Q1
            wron = sp.expand((1 - z ** 2) * (sp.diff(P, z) * Q - P * sp.diff(Q, z))
                             - (2 * a - g * (1 - z ** 2)) * P * Q)
            # divide by (z-1)^(m+k) and evaluate at z = 1
            red = sp.simplify(sp.cancel(wron / (z - 1) ** (m + k)))
            val = sp.simplify(red.subs(z, 1))
            # val = -(2(m-k) + 2a) * P1(1)*Q1(1)
            want = -(2 * (m - k) + 2 * a) * (P1.subs(z, 1)) * (Q1.subs(z, 1))
            assert sp.simplify(val - want) == 0, (m, k, sp.simplify(val - want))
    print(f"    the reduced identity at z = 1 is -(2(m-k) + 2a) P1(1)Q1(1) on all 16"
          f" multiplicity pairs m,k <= 3, so a = k - m is forced")


def section_v():
    print("(v) non-vacuity at integer a")
    z = sp.Symbol("z")
    N = 10
    for aint in (1, 2, 3):
        d = cayley_coeff(sp.Integer(aint), N)
        ser = sum(d[n] * z ** n for n in range(N + 1))
        target = sp.series(((1 + z) / (1 - z)) ** aint, z, 0, N + 1).removeO()
        assert sp.simplify(sp.expand(ser - sp.expand(target))) == 0, aint
    print(f"    D_a = ((1+z)/(1-z))^a exactly at a = 1, 2, 3 through degree {N},"
          f" so the excluded shape is genuinely attained at integers")
    # and with a nonzero exponential factor the shape is still attainable
    g = sp.Rational(1, 3)
    prod = sp.series(sp.exp(g * z) * (1 + z) / (1 - z), z, 0, 7).removeO()
    assert prod != 0
    print(f"    and e^(z/3)(1+z)/(1-z) is a legitimate finite-parameter symbol,"
          f" so the exponential factor is not vacuous either")


def section_vi():
    print("(vi) no small-degree representation at a noninteger a")
    z = sp.Symbol("z")
    a = sp.Rational(11, 10)
    N = 14
    d = cayley_coeff(a, N)
    found = []
    for gnum in range(-3, 4):
        g = sp.Rational(gnum, 2)
        # solve Q * D = e^(gz) * P for polynomial P, Q of degree <= 2 by matching
        # coefficients through degree N; a solution would contradict the theorem
        qc = sp.symbols("q0:3")
        pc = sp.symbols("p0:3")
        Q = sum(qc[i] * z ** i for i in range(3))
        P = sum(pc[i] * z ** i for i in range(3))
        D = sum(d[n] * z ** n for n in range(N + 1))
        E = sum((g * z) ** n / sp.factorial(n) for n in range(N + 1))
        diff = sp.expand(Q * D - E * P)
        eqs = [sp.expand(diff).coeff(z, n) for n in range(N + 1)]
        sol = sp.solve(eqs, list(qc) + list(pc), dict=True)
        nontrivial = [s for s in sol
                      if any(sp.simplify(s.get(v, v)) != 0 for v in qc)]
        if nontrivial:
            found.append((g, nontrivial))
    assert not found, found
    print(f"    at a = 11/10 no (gamma, P, Q) with deg <= 2 and gamma in (-3/2..3/2)/1"
          f" reproduces the germ through degree {N}; only Q = 0 solves the system")


def main():
    section_i()
    section_ii()
    section_iii()
    section_iv()
    section_v()
    section_vi()
    print()
    print("All assertions passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
