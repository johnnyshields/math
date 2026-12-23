r"""Paper section 5.7 (Duality and intrinsic nonlinearity) -- prop:no-Markov, input eq:balanced-collapse.

Exact-rational, determinant-first check of the balanced terminal collapse

    D_{n,R}(p) = K_{A,C} (A_* + B_*)^{n-R} p^R (p - p_*)^{n-R},
    p_* = B_*/(A_* + B_*),   A_* = prod alpha_i,   B_* = prod beta_j,
    K_{A,C} = prod_{j=1}^{b} beta_j^R A(-1/beta_j),

on the two symbols prop:no-Markov names, at k = R = 3:

    D_1(z) = ((1+z)/(1-z))^3               alpha = (1,1,1), beta = (1,1,1)
    D_2(z) = (1+z)^3/((1-2z)(1-z)^2)       alpha = (1,1,1), beta = (2,1,1)

The staircase determinant is formed straight from eq:candD --
c_0(p) = 1, c_m(p) = p d_m for m >= 1, c_m = 0 for m < 0, and
D_{n,k}(p) = det[c_{k+j-i}(p)]_{i,j=0}^{n-1} -- with d_n the exact Taylor
coefficients of D.  Nothing is routed through B_n or the exponential formula, so
this is independent of verify_no_markov_symbol_pair.py, which reaches the same
collapse through the rank-one array.

The sweep over the balanced stratum also measures the general form the collapse
specializes.  The source theorem in the classification paper gives

    D_{n,R}(p) = K_{A,C} p^R (p A_* + (-1)^R (1-p) B_*)^{n-R},

with the sign (-1)^R of eq:operator-det, and attaches "if R is odd" to
eq:balanced-collapse.  For even R the affine factor is (A_* - B_*)p + B_*, whose
zero B_*/(B_* - A_*) lies outside [0,1] -- or is absent when A_* = B_*, the factor
reducing to the constant B_* and the degree of P_{n,R} dropping to 0.  This paper
quotes eq:balanced-collapse without that antecedent; prop:no-Markov is unaffected,
since it runs at odd k >= 3, and both witnesses have R = k odd.

Everything is Fraction / sympy Poly over QQ; no floats.
"""

import sympy as sp

p = sp.Symbol("p")
z = sp.Symbol("z")
t = sp.Symbol("t")

FAILURES = []


def check(name, cond, detail=""):
    status = "ok  " if cond else "FAIL"
    print(f"  [{status}] {name}" + (f"   {detail}" if detail else ""))
    if not cond:
        FAILURES.append(name)


def taylor_d(alphas, betas, N):
    """Exact d_0..d_N for D(z) = prod(1 + alpha_i z)/prod(1 - beta_j z) (gamma = 0)."""
    D = sp.prod([1 + a * z for a in alphas]) / sp.prod([1 - b * z for b in betas])
    ser = sp.series(D, z, 0, N + 1).removeO()
    poly = sp.Poly(sp.expand(ser), z)
    return [sp.Rational(poly.coeff_monomial(z**n)) for n in range(N + 1)]


def staircase(d, n, k):
    """D_{n,k}(p) = det[c_{k+j-i}(p)] from eq:candD, exactly."""

    def c(m):
        if m < 0:
            return sp.Integer(0)
        if m == 0:
            return sp.Integer(1)
        return p * d[m]

    M = sp.Matrix(n, n, lambda i, j: c(k + j - i))
    return sp.expand(M.det())


def terminal_constants(alphas, betas, gamma=0):
    """K_{A,C}, A_*, B_*, p_* of eq:terminal-resultant / eq:balanced-collapse."""
    R = max(len(alphas), len(betas))
    A = sp.exp(-gamma * t) * sp.prod([1 - a * t for a in alphas])
    A_star = sp.prod([sp.Rational(a) for a in alphas])
    B_star = sp.prod([sp.Rational(b) for b in betas])
    K = sp.Integer(1)
    for b in betas:
        K *= sp.Rational(b) ** R * sp.simplify(A.subs(t, -sp.Rational(1, 1) / sp.Rational(b)))
    K = sp.nsimplify(sp.simplify(K), rational=True)
    p_star = sp.Rational(B_star, A_star + B_star)
    return K, A_star, B_star, p_star


def run_symbol(label, alphas, betas, ns):
    R = max(len(alphas), len(betas))
    a_count, b_count = len(alphas), len(betas)
    K, A_star, B_star, p_star = terminal_constants(alphas, betas)
    print(f"\n{label}:  alpha = {alphas}, beta = {betas}")
    check(f"{label}: balanced terminal stratum a = b = R", a_count == b_count == R,
          f"a = {a_count}, b = {b_count}, R = {R}")
    print(f"    K_AC = {K},  A_* = {A_star},  B_* = {B_star},  p_* = {p_star}")

    d = taylor_d(alphas, betas, max(ns) + R + 1)
    print(f"    d_0..d_6 = {[str(x) for x in d[:7]]}")

    for n in ns:
        got = sp.expand(staircase(d, n, R))
        want = sp.expand(K * (A_star + B_star) ** (n - R) * p**R * (p - p_star) ** (n - R))
        print(f"    D_{{{n},{R}}}(p) = {sp.factor(got)}")
        check(f"{label}: eq:balanced-collapse at n = {n}", sp.simplify(got - want) == 0,
              f"want {sp.factor(want)}")

        # The collapse is exactly the statement that P_{n,R} = D_{n,R}/p^R has
        # its only zero at p_*, with multiplicity n-R.
        P = sp.cancel(got / p**R)
        roots = sp.Poly(P, p).all_roots() if n > R else []
        check(f"{label}: every zero of P_{{{n},{R}}} equals p_* at n = {n}",
              all(r == p_star for r in roots) and len(roots) == n - R,
              f"roots = {roots}")
    return p_star


FAMILY = [
    ([1], [1]),
    ([2], [1]),
    ([1], [3]),
    ([sp.Rational(1, 2)], [sp.Rational(3, 2)]),
    ([1, 1], [1, 1]),
    ([1, 2], [3, 1]),
    ([sp.Rational(1, 3), 2], [1, sp.Rational(5, 2)]),
    ([1, 1, 1], [1, 1, 1]),
    ([1, 1, 1], [2, 1, 1]),
    ([1, 2, 3], [1, 1, 2]),
    ([sp.Rational(1, 2), 1, 2], [3, sp.Rational(1, 4), 1]),
    ([1, 1, 2, 2], [1, 3, 1, 2]),
    ([1, 1, 1, 1, 1], [2, 1, 1, 1, 1]),
]


def collapse_factor(A_star, B_star, R):
    """The affine factor p A_* + (-1)^R (1-p) B_* of the general balanced collapse.

    Written as (A_* + s B_*)p - s B_* with s = (-1)^{R+1}, which is the factor
    eq:balanced-collapse displays for odd R and (A_* - B_*)p + B_* for even R.
    """
    s = 1 if R % 2 == 1 else -1
    return (A_star + s * B_star) * p - s * B_star


def run_family():
    """The collapse across the balanced stratum, not only at the two witnesses.

    The Lean development proves the collapse at R = 3 for the two symbols
    prop:no-Markov names; this sweep is what says the identity is not an accident of
    those two.  Each entry has a = b = R with all parameters positive.  Odd R is
    checked against eq:balanced-collapse verbatim; even R is checked against the
    parity-corrected factor, because the displayed form is false there -- see
    run_even_parity_counterexamples.
    """
    print("\nterminal collapse across the balanced stratum:")
    for alphas, betas in FAMILY:
        R = len(alphas)
        assert len(betas) == R
        K, A_star, B_star, p_star = terminal_constants(alphas, betas)
        check(f"K_AC > 0 for alpha = {alphas}, beta = {betas}", K > 0, f"K_AC = {K}")
        d = taylor_d(alphas, betas, R + 3 + R + 1)
        lin = collapse_factor(A_star, B_star, R)
        for n in range(R, R + 4):
            got = sp.expand(staircase(d, n, R))
            want = sp.expand(K * p**R * lin ** (n - R))
            check(f"collapse at alpha = {alphas}, beta = {betas}, n = {n}",
                  sp.simplify(got - want) == 0,
                  f"got {sp.factor(got)}, want {sp.factor(want)}")
            if R % 2 == 1:
                # For odd R the parity-corrected factor is the displayed one.
                displayed = sp.expand(
                    K * (A_star + B_star) ** (n - R) * p**R * (p - p_star) ** (n - R))
                check(f"eq:balanced-collapse verbatim at alpha = {alphas}, "
                      f"beta = {betas}, n = {n}",
                      sp.simplify(got - displayed) == 0, f"want {sp.factor(displayed)}")


def run_even_parity_counterexamples():
    """eq:balanced-collapse is displayed without a parity restriction on R and fails at even R.

    prop:no-Markov is unaffected: it runs at odd k >= 3, and both witnesses have
    R = k odd.  The two entries below are the cheapest refutations of the displayed
    form at even R -- one where the collapse point leaves [0,1], one where the
    degree of P_{n,R} drops to zero.
    """
    print("\neq:balanced-collapse at even R (displayed form, expected to fail):")
    for alphas, betas, note in [
        ([1, 2], [3, 1], "collapse point leaves [0,1]"),
        ([1, 1], [1, 1], "degree of P_{n,R} drops to 0"),
    ]:
        R = len(alphas)
        K, A_star, B_star, p_star = terminal_constants(alphas, betas)
        d = taylor_d(alphas, betas, 2 * R + 4)
        n = R + 1
        got = sp.expand(staircase(d, n, R))
        displayed = sp.expand(K * (A_star + B_star) ** (n - R) * p**R * (p - p_star) ** (n - R))
        check(f"displayed form fails at alpha = {alphas}, beta = {betas}, n = {n} ({note})",
              sp.simplify(got - displayed) != 0,
              f"D_{{{n},{R}}} = {sp.factor(got)}, displayed = {sp.factor(displayed)}")
        # The zeros are lambda/(lambda-1) of thm:transfer's even-k clause, with
        # lambda = B_*/A_* the terminal eigenvalue ratio.
        if A_star != B_star:
            lam = sp.Rational(B_star, A_star)
            check(f"even-R zeros are lambda/(lambda-1) at alpha = {alphas}, beta = {betas}",
                  sp.simplify(got / (K * p**R) - ((A_star - B_star) * p + B_star)) == 0
                  and sp.simplify(lam / (lam - 1) - B_star / (B_star - A_star)) == 0,
                  f"lambda/(lambda-1) = {sp.nsimplify(lam / (lam - 1))}")


def main():
    print("prop:no-Markov -- balanced terminal collapse, exact determinants over QQ")
    ns = [3, 4, 5, 6]
    p1 = run_symbol("D_1 = ((1+z)/(1-z))^3", [1, 1, 1], [1, 1, 1], ns)
    p2 = run_symbol("D_2 = (1+z)^3/((1-2z)(1-z)^2)", [1, 1, 1], [2, 1, 1], ns)

    run_family()
    run_even_parity_counterexamples()

    print()
    check("terminal points differ", p1 != p2, f"p_1 = {p1}, p_2 = {p2}")
    check("terminal points are 1/2 and 2/3",
          p1 == sp.Rational(1, 2) and p2 == sp.Rational(2, 3))

    # d_1(D_1) = 2k = 6, which is what puts \hat D_1 on the fractional Cayley
    # germ eq:app-fractional-Cayley at a = k.
    d1 = taylor_d([1, 1, 1], [1, 1, 1], 2)
    check("d_1(D_1) = 2k = 6", d1[1] == 6, f"d_1 = {d1[1]}")

    print()
    if FAILURES:
        print("FAIL:", ", ".join(FAILURES))
        raise SystemExit(1)
    print("ALL PASS")


if __name__ == "__main__":
    main()
