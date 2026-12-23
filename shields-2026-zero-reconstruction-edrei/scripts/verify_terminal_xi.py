r"""Paper section 5.6 (Exteriorization in Xi-coordinates) -- prop:terminal-Xi.

Claim verified: at the balanced terminal rational stratum a = b = R with R odd,
eq:Xi-exterior holds at k = R, and it holds by Vieta rather than by the exterior
Riesz-measure theorem, which is quoted for nonrational symbols only.

  C1  The inverse branches of h = 1 - f solve (1-w) C(t) - A(t) = 0, a polynomial
      in t of degree R with constant term -w and leading coefficient
      (1-w) B_* + A_*, nonzero near w = 0.  All R branches therefore enter the
      rank-R cluster.
  C2  The product of those roots is Xfrak_R(w) = w / ((A_* + B_*) - B_* w), so
      a_R = 1 / (A_* + B_*) by eq:ak.
  C3  Xfrak_R / a_R = w / (1 - p_* w) = Xi_{delta_{p_*}} with p_* of
      eq:balanced-collapse, which is the limiting measure at that rank by
      cor:functor-limit.

Three routes to C2, testing different things: Vieta on the exact branch
polynomial; the transform identity w Xfrak_R'/Xfrak_R = M_{delta_{p_*}} that
thm:exterior-Xi's proof runs through; and a numeric product of all R branches,
computed by root-finding at several w with no symbolic algebra in common with
the first two.  The terminal collapse itself, D_{n,R}(p) = K p^R (p-p_*)^{n-R},
is verified in verify_xi_transform.py and is taken as given here.

Discipline: sympy exact for the algebra; mpmath mp.dps=40 for the numeric route.
Every check is an assert.  Exit nonzero on any failure; prints
"ALL CHECKS PASSED" only if all pass.
"""

import sympy as sp
import mpmath as mp

t, w = sp.symbols("t w")
failures = []


def check(name, cond):
    print(("  PASS  " if cond else "  FAIL  ") + name)
    if not cond:
        failures.append(name)


def branch_polynomial(alphas, betas):
    """(1-w) C(t) - A(t) for a rational symbol, gamma = 0, per eq:fAC."""
    A = sp.prod([(1 - a * t) for a in alphas])
    C = sp.prod([(1 + b * t) for b in betas])
    return sp.Poly(sp.expand((1 - w) * C - A), t)


def terminal_case(alphas, betas, label):
    R = len(alphas)
    assert len(betas) == R and R % 2 == 1, "balanced terminal stratum, R odd"
    Astar = sp.prod(alphas)
    Bstar = sp.prod(betas)
    pstar = sp.nsimplify(Bstar / (Astar + Bstar))
    print(f"\n{label}:  R = {R}, A_* = {Astar}, B_* = {Bstar}, p_* = {pstar}")

    P = branch_polynomial(alphas, betas)
    coeffs = P.all_coeffs()          # descending powers of t
    lead, const = coeffs[0], coeffs[-1]

    # C1 -- degree, constant term, leading coefficient
    check("C1 degree in t is R", P.degree() == R)
    check("C1 constant term is -w", sp.simplify(const + w) == 0)
    check(
        "C1 leading coefficient is (1-w) B_* + A_*",
        sp.simplify(lead - ((1 - w) * Bstar + Astar)) == 0,
    )
    check(
        "C1 leading coefficient is nonzero at w = 0",
        sp.simplify(lead.subs(w, 0)) != 0,
    )

    # C2 route 1 -- Vieta
    vieta = sp.simplify((-1) ** R * const / lead)
    closed = w / ((Astar + Bstar) - Bstar * w)
    check("C2 Vieta product equals w/((A_*+B_*) - B_* w)",
          sp.simplify(vieta - closed) == 0)

    # C2 route 2 -- the transform identity thm:exterior-Xi's proof actually uses:
    # M_{mu}(w) = w Xfrak_R'(w)/Xfrak_R(w) must be the moment transform of
    # delta_{p_*}, namely 1/(1 - p_* w).  This tests the closed form against a
    # different identity rather than restating Vieta.
    logderiv = sp.simplify(w * sp.diff(closed, w) / closed)
    check("C2 w Xfrak_R'/Xfrak_R = M_{delta_{p_*}} = 1/(1 - p_* w)",
          sp.simplify(logderiv - 1 / (1 - pstar * w)) == 0)

    # C2 route 3 -- numeric branch product, independent of the symbolic algebra
    mp.mp.dps = 40
    for wv in ("0.05", "-0.13", "0.31"):
        wv = mp.mpf(wv)
        pf = sp.lambdify(t, P.as_expr().subs(w, sp.nsimplify(wv)), "mpmath")
        num = mp.polyroots(
            [mp.mpf(str(sp.nsimplify(c.subs(w, sp.nsimplify(wv))))) for c in coeffs],
            maxsteps=200, extraprec=200,
        )
        approx = mp.mpf(1)
        for r in num:
            approx *= r
        exact = mp.mpf(str(sp.nsimplify(closed.subs(w, sp.nsimplify(wv)))))
        check(f"C2 numeric branch product at w = {wv} matches",
              abs(approx - exact) < mp.mpf("1e-30"))
        del pf

    # eq:ak -- a_R is the derivative of Xfrak_R at the origin
    aR = sp.simplify(sp.limit(closed / w, w, 0))
    check("C3 a_R = 1/(A_* + B_*)", sp.simplify(aR - 1 / (Astar + Bstar)) == 0)

    # C3 -- Xfrak_R / a_R is the reconstruction transform of delta_{p_*}
    Xi_delta = w / (1 - pstar * w)                      # eq:Xi-mu at mu = delta_{p_*}
    check("C3 Xfrak_R / a_R = Xi_{delta_{p_*}}",
          sp.simplify(closed / aR - Xi_delta) == 0)
    return pstar


print("=" * 70)
print("prop:terminal-Xi -- eq:Xi-exterior at the balanced terminal rational rank")
print("=" * 70)

# The two symbols prop:no-Markov names, at k = R = 3.
p1 = terminal_case([1, 1, 1], [1, 1, 1], "D_1 = ((1+z)/(1-z))^3")
p2 = terminal_case([1, 1, 1], [2, 1, 1], "D_2 = (1+z)^3/((1-2z)(1-z)^2)")
check("terminal points match eq:balanced-collapse: p_1 = 1/2, p_2 = 2/3",
      p1 == sp.Rational(1, 2) and p2 == sp.Rational(2, 3))

# A higher odd rank with unequal parameters.
terminal_case([1, 2, 3, 1, 1], [2, 1, 1, 3, 1], "R = 5, unequal parameters")

# Fully symbolic in A_*, B_*.
As, Bs = sp.symbols("A_* B_*", positive=True)
Xf = w / ((As + Bs) - Bs * w)
aR = sp.limit(Xf / w, w, 0)
check("symbolic in A_*, B_*: Xfrak_R/a_R = w/(1 - p_* w)",
      sp.simplify(Xf / aR - w / (1 - Bs / (As + Bs) * w)) == 0)

print()
print("=" * 70)
if failures:
    print("FAILURES:", failures)
    raise SystemExit(1)
print("ALL CHECKS PASSED")
