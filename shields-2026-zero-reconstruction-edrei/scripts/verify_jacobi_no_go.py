r"""Paper section 5.4 (subsec:functor-Hessenberg), prop:Jacobi-no-go.

The proposition riding on thm:Hessenberg: the leading sections of the
Toeplitz--Hessenberg matrix are not tridiagonal in disguise, so the rank-one
staircase family is not a scalar orthogonal polynomial sequence.

Claim.  For the elementary symbol f(t) = (1-t)/((1+t)(1+2t)) the monic rank-one
staircase polynomials are

    Q_1 = 1,
    Q_2 = p - 5/8,
    Q_3 = p^2 - (5/4) p + 11/32,
    Q_4 = p^3 - (15/8) p^2 + (69/64) p - 23/128,

and no three-term (Jacobi) recurrence reproduces them: the first two steps force
a_1 = a_2 = 5/8 and b_1^2 = 3/64, after which

    Q_4 - (p - 5/8) Q_3 = -3(4p - 3)/256,

which is not a scalar multiple of Q_2 = p - 5/8.  Hence the family is not the
characteristic-polynomial sequence of nested Jacobi sections and the arrays are
not disguised scalar orthogonal polynomials.

Three independent routes are run.  Route A builds the B_n directly from the
Taylor coefficients of f; route B goes through the d-coefficients of the symbol;
route C sums p^l [t^n] h^l with h = 1 - f.  All three must agree with the
displayed values and with each other.

Run: python3 verify_jacobi_no_go.py   (expects sympy)
"""
import sys
import sympy as sp

p, t = sp.symbols('p t')
FAIL = []


def check(name, cond, detail=""):
    if cond:
        print(f"  PASS  {name}")
    else:
        FAIL.append(name)
        print(f"  FAIL  {name}  {detail}")


# ---------------------------------------------------------------------------
# Route A: B_n straight from the Taylor coefficients of f.
# ---------------------------------------------------------------------------
def f_taylor(alphas, betas, gamma, N):
    z = sp.symbols('z')
    D = sp.exp(gamma * z)
    for a in alphas:
        D *= (1 + a * z)
    for b in betas:
        D *= 1 / (1 - b * z)
    ser = sp.series(D, z, 0, N + 1).removeO()
    d = [sp.nsimplify(ser.coeff(z, n)) for n in range(N + 1)]
    return [d[m] * (-1) ** m for m in range(N + 1)], d


def B_polys_taylor(fc, N):
    B = [sp.Integer(1)]
    for n in range(1, N + 1):
        B.append(sp.expand(-p * sum(fc[m] * B[n - m] for m in range(1, n + 1))))
    return B


# ---------------------------------------------------------------------------
# Route B: through the d-coefficients of the symbol.
# ---------------------------------------------------------------------------
def f_series(gamma, alphas, betas, order):
    """Exact truncated Taylor series of f(t)=D(-t) to given order (rational coeffs)."""
    s = sp.Integer(1)
    if gamma != 0:
        s = sum((-gamma * t) ** n / sp.factorial(n) for n in range(order + 1))
    for a in alphas:                                    # numerator (1 - alpha t)
        s = sp.expand(s * (1 - a * t))
    for b in betas:                                     # denominator (1 + beta t)^{-1}
        inv = sum((-b * t) ** n for n in range(order + 1))
        s = sp.expand(s * inv)
    s = sp.series(s, t, 0, order + 1).removeO()
    return sp.Poly(s, t)


def d_coeffs(fpoly, order):
    return [fpoly.coeff_monomial(t ** n) for n in range(order + 1)]


def B_polys_d(dcoef, nmax):
    """B_n(p): coefficients of F_p = 1/(1-p+p f) = 1/(1 + p*sum_{m>=1} d_m t^m)."""
    g = [sp.Integer(1)] + [p * dcoef[m] for m in range(1, nmax + 1)]
    B = [sp.Integer(1)]
    for n in range(1, nmax + 1):
        B.append(sp.expand(-sum(g[j] * B[n - j] for j in range(1, n + 1))))
    return B


def Q_polys(B, d1, nmax):
    return [sp.Integer(1)] + [sp.expand(B[n] / (p * d1 ** n)) for n in range(1, nmax + 1)]


EXPECTED = {
    1: sp.Integer(1),
    2: p - sp.Rational(5, 8),
    3: p ** 2 - sp.Rational(5, 4) * p + sp.Rational(11, 32),
    4: p ** 3 - sp.Rational(15, 8) * p ** 2 + sp.Rational(69, 64) * p - sp.Rational(23, 128),
}
PAPER_RESIDUAL = sp.expand(-3 * (4 * p - 3) / 256)

print("=" * 78)
print("Jacobi no-go:  f(t) = (1-t)/((1+t)(1+2t))")
print("=" * 78)

print("\nRoute A -- B_n from the Taylor coefficients of f")
fc, d = f_taylor([1], [1, 2], 0, 6)
d1_A = d[1]
B_A = B_polys_taylor(fc, 6)
Q_A = {n: sp.expand(B_A[n] / (p * d1_A ** n)) for n in range(1, 5)}
for n in range(1, 5):
    check(f"Q_{n} matches the displayed value",
          sp.simplify(Q_A[n] - EXPECTED[n]) == 0, f"got {sp.expand(Q_A[n])}")

print("\nRoute B -- via the d-coefficients of the symbol")
fp = f_series(sp.Integer(0), [sp.Integer(1)], [sp.Integer(1), sp.Integer(2)], 6)
dcoef = d_coeffs(fp, 6)
d1_B = -dcoef[1]
check("d_1 == 4", d1_B == 4, f"d1={d1_B}")
Q_B = {n: q for n, q in enumerate(Q_polys(B_polys_d(dcoef, 4), d1_B, 4))}
for n in range(1, 5):
    check(f"Q_{n} matches the displayed value",
          sp.expand(Q_B[n] - EXPECTED[n]) == 0, f"got {sp.expand(Q_B[n])}")

print("\nRoute C -- Q_n = B_n/(p d_1^n) with B_n = sum_{l>=1} p^l [t^n] h^l, h = 1 - f")
z = sp.symbols('z')
f_J = (1 - t) / ((1 + t) * (1 + 2 * t))
D_J = f_J.subs(t, -z)
d1_C = sp.series(D_J, z, 0, 9).removeO().coeff(z, 1)


def Q_via_h(n):
    h = 1 - f_J
    tot = 0
    for ell in range(1, n + 1):
        tot += p ** ell * sp.series(h ** ell, t, 0, n + 1).removeO().coeff(t, n)
    return sp.expand(sp.simplify(tot / (p * d1_C ** n)))


Q_C = {n: Q_via_h(n) for n in range(1, 5)}
for n in range(1, 5):
    check(f"Q_{n} matches the displayed value",
          sp.simplify(Q_C[n] - EXPECTED[n]) == 0, f"got {Q_C[n]}")

print("\nRoutes agree")
for n in range(1, 5):
    check(f"route A Q_{n} == route B Q_{n}", sp.simplify(Q_A[n] - Q_B[n]) == 0)
    check(f"route A Q_{n} == route C Q_{n}", sp.simplify(Q_A[n] - Q_C[n]) == 0)

print("\nThree-term recurrence obstruction")
Q1, Q2, Q3, Q4 = (EXPECTED[n] for n in (1, 2, 3, 4))

a1 = sp.Rational(5, 8)
check("step 1 forces a_1 = 5/8, i.e. Q_2 = (p - a_1) Q_1",
      sp.expand(Q2 - (p - a1) * Q1) == 0)

A2, B1 = sp.symbols('A2 B1')
sol = sp.solve(sp.Poly(sp.expand(Q3 - ((p - A2) * Q2 - B1 * Q1)), p).all_coeffs(),
               [A2, B1], dict=True)[0]
check("step 2 forces a_2 = 5/8", sol[A2] == sp.Rational(5, 8), f"a_2={sol[A2]}")
check("step 2 forces b_1^2 = 3/64", sol[B1] == sp.Rational(3, 64), f"b_1^2={sol[B1]}")

a3 = sp.Rational(5, 8)
residual = sp.expand(Q4 - (p - a3) * Q3)
check("a_3 = 5/8 kills the p^2 term of Q_4 - (p - a_3) Q_3",
      sp.Poly(residual, p).degree() <= 1)
check("residual == -3(4p - 3)/256",
      sp.expand(residual - PAPER_RESIDUAL) == 0, f"residual={residual}")

ratio = sp.simplify(residual / Q2)
check("residual is NOT a scalar multiple of Q_2 = p - 5/8",
      ratio.free_symbols == {p}, f"residual/Q_2 = {ratio}")
check("root of the residual (3/4) differs from the root of Q_2 (5/8)",
      sp.Rational(3, 4) != sp.Rational(5, 8))

# No pair (a, b) whatsoever gives a three-term step at the third stage.
A3, B2 = sp.symbols('A3 B2')
sol3 = sp.solve(sp.Poly(sp.expand(Q4 - ((p - A3) * Q3 - B2 * Q2)), p).all_coeffs(),
                [A3, B2], dict=True)
check("no (a_3, b_2) at all satisfies Q_4 = (p - a_3) Q_3 - b_2 Q_2",
      sol3 == [], f"solutions found: {sol3}")

print("\n" + "=" * 78)
if FAIL:
    print(f"FAILURES ({len(FAIL)}): " + "; ".join(FAIL))
    sys.exit(1)
print("ALL CHECKS PASSED")
