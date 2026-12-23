"""Sign of the q-expansion coefficients of the mixed second staircase.

Paper thm:mobius-rigidity, clause (2): det(T_{n,2} + q S_n^2) = 0 for some n >= 2 and
some q > 0.  Closing that clause from clause (3)'s algebra needs the coefficients
a_{n,r} of

    P_n(q) = det(T_{n,2} + q S_n^2) = sum_{r=0}^{n-2} a_{n,r} q^r

to be individually nonnegative for a totally nonnegative symbol: then P_n(q_0) = 0 at a
single q_0 > 0 forces every a_{n,r} = 0, rather than merely exhibiting one root.

The mechanism is a generalized Laplace expansion.  The columns of S_n^2 are the shifted
unit vectors e_{j+2}, so choosing a subset J of columns to take from S_n^2 leaves a minor
of T_{n,2} on rows [n] \\ (J+2) and columns [n] \\ J, with Laplace sign
(-1)^{sum_{j in J} (j+2) + sum_{j in J} j} = +1.  Every such minor is a minor of the
Toeplitz matrix of a Pólya frequency sequence, hence nonnegative.

Coefficients are kept as exact ``sp.Rational``.  ``sp.nsimplify`` must not be used on
them: it searches for a closed form and rewrote 1101/1024 as a product of radicals, which
made a control fail while the arithmetic was correct.

Two things are checked over Schoenberg-Edrei symbols
D(z) = e^{gamma z} prod (1 + alpha_i z) / prod (1 - beta_j z), and the second is the
sharper one.

``check_signs`` tests the conclusion -- that every a_{n,r} is nonnegative -- together with
two controls on the matrix conventions: a_{n,0} = det T_{n,2}, and a_{n,n-2} is the Hankel
d_n^2 - d_{n-1} d_{n+1}.

``check_laplace_identity`` tests the expansion itself, in the row form the Lean proof
takes: a subset K of rows drawn from S_n^2 contributes nothing unless K is contained in
{2, ..., n-1}, and otherwise leaves the minor of T_{n,2} on rows [n] \\ K against columns
[n] \\ (K-2), so

    a_{n,r} = sum over K contained in {2,...,n-1} with |K| = r of
                  det T_{n,2}[ [n] \\ K | [n] \\ (K-2) ].

That is an identity rather than an inequality, so it pins the sign, the row-column
pairing and the set of surviving terms at once.  A sign error or a mismatched complement
breaks it where a sign-only check would not notice.

Run: python3 check_mixed_staircase_coeffs.py
"""

import sympy as sp

Q = sp.symbols("q")


def se_coeffs(gamma, alphas, betas, nmax):
    """Taylor coefficients d_0..d_nmax of e^{gamma z} prod(1+a z)/prod(1-b z)."""
    z = sp.symbols("z")
    expr = sp.exp(gamma * z)
    for a in alphas:
        expr *= 1 + a * z
    for b in betas:
        expr /= 1 - b * z
    ser = sp.series(expr, z, 0, nmax + 1).removeO()
    poly = sp.Poly(sp.expand(ser), z)
    return [sp.Rational(poly.coeff_monomial(z**m)) for m in range(nmax + 1)]


def d_of(coeffs, m):
    """d_m with d_m = 0 for m < 0, padded with 0 past the computed range."""
    if m < 0 or m >= len(coeffs):
        return sp.Integer(0)
    return coeffs[m]


def mixed_staircase(coeffs, n):
    """T_{n,2} + q S_n^2, entry (i,j) = d_{2+j-i} + q [i = j+2]."""
    return sp.Matrix(
        n,
        n,
        lambda i, j: d_of(coeffs, 2 + j - i) + (Q if i == j + 2 else 0),
    )


def toeplitz_minor(coeffs, n, k):
    """det[d_{k+j-i}]_{i,j=0}^{n-1}."""
    return sp.Matrix(n, n, lambda i, j: d_of(coeffs, k + j - i)).det()


def poly_coeffs_in_q(expr, n):
    p = sp.Poly(sp.expand(expr), Q)
    return [sp.Rational(p.coeff_monomial(Q**r)) for r in range(n - 1)]


SYMBOLS = [
    # (label, gamma, alphas, betas)
    ("Cayley  (1+z)^3/(1-z)^3", 0, [1, 1, 1], [1, 1, 1]),
    ("shifted pole", 0, [1, 1, 1], [2, 1, 1]),
    ("numerator only", 0, [sp.Rational(1, 2), sp.Rational(1, 3), 2], []),
    ("denominator only", 0, [], [sp.Rational(1, 2), sp.Rational(1, 4)]),
    ("with exponential", sp.Rational(3, 2), [sp.Rational(1, 2)], [sp.Rational(1, 3)]),
    ("Mobius stratum (1+2z)/(1-3z)", 0, [2], [3]),
    ("unbalanced a>b", 0, [1, 2, 3, 1], [sp.Rational(1, 2)]),
    ("unbalanced b>a", 0, [sp.Rational(1, 5)], [1, 2, 1]),
]

NMAX_N = 7


def block_minor(coeffs, n, k, rows, cols):
    """det of T_{n,k} on the given row and column index lists."""
    M = sp.Matrix(
        len(rows),
        len(cols),
        lambda a, b: d_of(coeffs, k + cols[b] - rows[a]),
    )
    return M.det()


def laplace_terms(coeffs, n, r):
    """sum over K subset of {2,...,n-1}, |K| = r, of det T_{n,2}[[n]\\K | [n]\\(K-2)]."""
    from itertools import combinations

    total = sp.Integer(0)
    for K in combinations(range(2, n), r):
        rows = [i for i in range(n) if i not in K]
        shifted = {i - 2 for i in K}
        cols = [j for j in range(n) if j not in shifted]
        total += block_minor(coeffs, n, 2, rows, cols)
    return total


def check_signs():
    failures = []
    checked = 0
    for label, gamma, alphas, betas in SYMBOLS:
        coeffs = se_coeffs(gamma, alphas, betas, NMAX_N + 2)
        for n in range(2, NMAX_N + 1):
            a = poly_coeffs_in_q(mixed_staircase(coeffs, n).det(), n)

            # control 1: constant term is det T_{n,2}
            const = toeplitz_minor(coeffs, n, 2)
            assert sp.simplify(a[0] - const) == 0, (
                f"{label}, n={n}: a_{{n,0}} != det T_{{n,2}}"
            )

            # control 2: top coefficient is the Hankel d_n^2 - d_{n-1} d_{n+1}
            hankel = d_of(coeffs, n) ** 2 - d_of(coeffs, n - 1) * d_of(coeffs, n + 1)
            assert sp.simplify(a[n - 2] - hankel) == 0, (
                f"{label}, n={n}: top coefficient != Hankel"
            )

            for r, val in enumerate(a):
                checked += 1
                v = sp.Rational(val)
                if v < 0:
                    failures.append((label, n, r, v))
    return checked, failures


def check_laplace_identity():
    """Every coefficient equals its sum of complementary minors, term for term."""
    mismatches = []
    checked = 0
    for label, gamma, alphas, betas in SYMBOLS:
        coeffs = se_coeffs(gamma, alphas, betas, NMAX_N + 2)
        for n in range(2, NMAX_N + 1):
            a = poly_coeffs_in_q(mixed_staircase(coeffs, n).det(), n)
            for r, val in enumerate(a):
                checked += 1
                lhs = sp.Rational(val)
                rhs = sp.Rational(laplace_terms(coeffs, n, r))
                if lhs != rhs:
                    mismatches.append((label, n, r, lhs, rhs))
    return checked, mismatches


def main():
    checked, failures = check_signs()
    print(f"symbols: {len(SYMBOLS)}   ranks n = 2..{NMAX_N}")
    print(f"coefficients checked: {checked}")
    print("controls passed: a_(n,0) = det T_(n,2) and a_(n,n-2) = d_n^2 - d_(n-1) d_(n+1)")
    if failures:
        print(f"NEGATIVE COEFFICIENTS: {len(failures)}")
        for label, n, r, v in failures[:20]:
            print(f"  {label}: n={n} r={r} a={v}")
        raise SystemExit("FAIL: the coefficient-nonnegativity claim is false")
    print("all coefficients nonnegative")

    checked, mismatches = check_laplace_identity()
    print(f"Laplace identity checked on {checked} coefficients")
    if mismatches:
        print(f"MISMATCHES: {len(mismatches)}")
        for label, n, r, lhs, rhs in mismatches[:20]:
            print(f"  {label}: n={n} r={r}  a={lhs}  sum of minors={rhs}")
        raise SystemExit("FAIL: the subset expansion is not the claimed one")
    print("every coefficient equals its sum of complementary minors")
    print("PASS")


if __name__ == "__main__":
    main()
