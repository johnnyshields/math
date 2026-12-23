#!/usr/bin/env python3
r"""Paper section 6 (Oscillatory exterior transfer matrices) -- sec:transfer.

Corollary cor:principal-minor-transform and the identity eq:principal-minor-transform:
in the coordinate eq:fugacity-coordinate,

    xi = -(1-p)/p,   p = 1/(1-xi),

the normalized staircase polynomial transforms into the principal-minor generating
polynomial of the exterior transfer block,

    Z_{n,k}(xi) := (1-xi)^m / Delta_{n,k} * P_{n,k}(1/(1-xi))
                 = det(Id_m + xi Khat_{n,k})
                 = sum_{J subset {0,...,m-1}} xi^{|J|} det Khat_{n,k}[J,J],

so its coefficients are nonnegative, and its zeros are eq:fugacity-zeros,

    xi^{(k)}_{n,j} = -1/lambda_j(Khat_{n,k}) = -(1 - rho^{(k)}_{n,j}) / rho^{(k)}_{n,j}.

The corollary is built on thm:transfer -- specifically the determinant identity
eq:operator-det, the total nonnegativity of Khat_{n,k} established in its proof, and
eq:transfer-determinant -- together with eq:Pnk (P_{n,k} = D_{n,k}/p^k) and
eq:logistic-spectrum (rho = lambda/(1+lambda)).

What is NOT claimed, mirroring rem:transfer-not-Hermitian: the nonnegativity of the
coefficients comes from total nonnegativity of Khat_{n,k} alone.  It is not a
self-adjointness statement.  That remark is an existential one -- Khat_{n,k} need not be
symmetric, normal, or diagonally symmetrizable -- so it is verified by exhibiting a
witness: `not_hermitian_witness` builds Khat_{4,1} from a rational symbol and shows it
fails all three, while the identity holds there regardless.  The abstract test set below
also includes a totally nonnegative matrix with a VANISHING principal minor, so
"nonnegative" and not "positive" is the sharp word in the general statement.

Everything here is exact.  Real-root counts go through Sturm sequences
(`Poly.count_roots`) and zero tests through exact substitution, so no floating-point
tolerance enters any assertion.  Symbolic work only; no numerical route is needed.
"""
import sys
from itertools import combinations

import sympy as sp

xi = sp.symbols("xi")
p = sp.symbols("p")


# --------------------------------------------------------------------------
# test matrices
# --------------------------------------------------------------------------

def tn_test_matrices():
    """Totally nonnegative matrices, flagged by whether they are oscillatory."""
    out = []

    # Jacobi (tridiagonal) matrices with positive diagonal, positive off-diagonals
    # and diagonal dominance: totally nonnegative, nonsingular, positive first sub-
    # and super-diagonals, hence oscillatory by Gantmacher-Krein.
    for m, d, e in [(3, 3, 1), (4, 5, 2), (5, 4, 1)]:
        M = sp.zeros(m, m)
        for i in range(m):
            M[i, i] = sp.Integer(d)
            if i + 1 < m:
                M[i, i + 1] = sp.Integer(e)
                M[i + 1, i] = sp.Integer(e)
        out.append(("jacobi_%d_%d_%d" % (m, d, e), M, True))

    # Generalized Vandermonde with increasing positive nodes: totally positive,
    # hence oscillatory.
    for nodes in ([sp.Rational(1, 2), 1, sp.Rational(3, 2)], [1, 2, 3, 4]):
        m = len(nodes)
        M = sp.Matrix(m, m, lambda i, j: nodes[i] ** j)
        out.append(("vandermonde_%d" % m, M, True))

    # Lower triangular with constant diagonal: the balanced terminal-rank shape of
    # thm:transfer.  Totally nonnegative and nonsingular, but not oscillatory.
    out.append(("terminal_lower_triangular",
                sp.Matrix([[1, 0, 0], [2, 1, 0], [1, 3, 1]]), False))

    # Totally nonnegative with a vanishing principal minor and vanishing
    # determinant: coefficient nonnegativity survives, positivity does not, and the
    # degree drops below m.
    out.append(("tn_with_zero_minor",
                sp.Matrix([[1, 1, 1], [1, 1, 1], [1, 1, 2]]), False))

    return out


def principal_minor_sum(K):
    """sum_{J subset {0,...,m-1}} xi^{|J|} det K[J,J]."""
    m = K.rows
    total = sp.Integer(0)
    for r in range(m + 1):
        for J in combinations(range(m), r):
            total += xi ** r * K[list(J), list(J)].det()
    return sp.expand(total)


def is_totally_nonnegative(K):
    m = K.rows
    for r in range(1, m + 1):
        for rows in combinations(range(m), r):
            for cols in combinations(range(m), r):
                if K[list(rows), list(cols)].det() < 0:
                    return False
    return True


# --------------------------------------------------------------------------
# the identity on abstract totally nonnegative matrices
# --------------------------------------------------------------------------

def check_matrix(name, K, oscillatory):
    m = K.rows
    Id = sp.eye(m)

    assert is_totally_nonnegative(K), "%s: not totally nonnegative" % name

    # eq:principal-minor-transform, second equality:
    # det(Id + xi K) = sum_J xi^{|J|} det K[J,J]
    det_poly = sp.expand((Id + xi * K).det())
    assert sp.simplify(det_poly - principal_minor_sum(K)) == 0, \
        "%s: det(Id + xi K) != sum of principal minors" % name

    # nonnegative coefficients, constant term 1, coefficient of xi^m equal to det K
    coeffs = sp.Poly(det_poly, xi).all_coeffs()[::-1]
    coeffs += [sp.Integer(0)] * (m + 1 - len(coeffs))
    assert all(c >= 0 for c in coeffs), "%s: negative coefficient %s" % (name, coeffs)
    assert coeffs[0] == 1, "%s: constant term %s != 1" % (name, coeffs[0])
    assert coeffs[m] == K.det(), "%s: coefficient of xi^m != det K" % name
    # degree m exactly when K is nonsingular, which on a strict rank-k stratum is
    # thm:transfer; a singular totally nonnegative matrix drops the degree but keeps
    # coefficient nonnegativity, as the corollary asserts
    if K.det() != 0:
        assert sp.Poly(det_poly, xi).degree() == m, "%s: degree != m" % name
    else:
        assert sp.Poly(det_poly, xi).degree() < m, "%s: singular K but degree m" % name

    # eq:fugacity-coordinate and the pencil rearrangement inside eq:operator-det:
    # p Id - (1-p) K = p (Id + xi K), as an identity over Q(p)
    xi_of_p = -(1 - p) / p
    assert sp.simplify(sp.Matrix(p * Id - (1 - p) * K - p * (Id + xi_of_p * K))) \
        == sp.zeros(m, m), "%s: p Id - (1-p) K != p (Id + xi K)" % name
    assert sp.simplify(xi_of_p.subs(p, 1 / (1 - xi)) - xi) == 0, \
        "%s: p = 1/(1-xi) does not invert xi = -(1-p)/p" % name

    # The "p^m = (1-xi)^{-m}" step of the proof.  Writing it as a scalar identity
    # would be vacuous -- p = 1/(1-xi) raises to ANY exponent -- so what is tested
    # is the claim that carries the proof: the exponent pulled out of the
    # determinant is the DIMENSION of Khat_{n,k}, which eq:K-nk makes m = n-k.
    assert K.rows == K.cols == m
    lhs = (p * Id - (1 - p) * K).det().subs(p, 1 / (1 - xi))
    assert sp.simplify(lhs - (1 - xi) ** (-m) * (Id + xi * K).det()) == 0, \
        "%s: det(p Id - (1-p) K) != (1-xi)^{-m} det(Id + xi K)" % name
    # and the exponent is forced: m-1 and m+1 must both fail (K nonsingular, so
    # det(Id + xi K) is not identically zero and the powers cannot coincide)
    if K.det() != 0:
        for bad in (m - 1, m + 1):
            assert sp.simplify(lhs - (1 - xi) ** (-bad) * (Id + xi * K).det()) != 0, \
                "%s: exponent %d also works, so the test is vacuous" % (name, bad)

    # the zeros, read off the characteristic polynomial rather than from
    # floating-point eigenvalues: det(Id + xi K) = (-xi)^m chi_K(-1/xi)
    lam = sp.symbols("lam")
    chi = sp.Poly(K.charpoly(lam).as_expr(), lam)
    assert sp.simplify(det_poly - sp.expand(
        (-xi) ** m * chi.as_expr().subs(lam, -1 / xi))) == 0, \
        "%s: det(Id + xi K) != (-xi)^m chi_K(-1/xi)" % name

    if oscillatory:
        # oscillatory => m simple positive eigenvalues (Gantmacher-Krein)
        assert sp.gcd(chi.as_expr(), sp.diff(chi.as_expr(), lam)) == 1, \
            "%s: repeated eigenvalue, oscillation violated" % name
        assert chi.count_roots(0, sp.oo) == m, \
            "%s: not all m eigenvalues real and positive" % name
        # hence m simple negative zeros of Z
        assert sp.gcd(det_poly, sp.diff(det_poly, xi)) == 1, \
            "%s: zeros of Z are not simple" % name
        assert sp.Poly(det_poly, xi).count_roots(-sp.oo, 0) == m, \
            "%s: not all m zeros of Z real and negative" % name
        for lam_j in sp.real_roots(chi):
            assert sp.simplify(det_poly.subs(xi, -1 / lam_j)) == 0, \
                "%s: -1/lambda is not a zero of Z" % name
            assert sp.simplify(sp.diff(det_poly, xi).subs(xi, -1 / lam_j)) != 0, \
                "%s: zero at -1/lambda is not simple" % name

    # eq:logistic-spectrum in the form used by eq:fugacity-zeros:
    # rho = lambda/(1+lambda) gives -(1-rho)/rho = -1/lambda
    lam = sp.symbols("lam")
    rho_sym = lam / (1 + lam)
    assert sp.simplify(-(1 - rho_sym) / rho_sym + 1 / lam) == 0, \
        "%s: -(1-rho)/rho != -1/lambda" % name

    return det_poly


# --------------------------------------------------------------------------
# the full chain on Schoenberg-Edrei data
# --------------------------------------------------------------------------

def se_chain_check(alphas, betas, n, k, order=None):
    """Build P_{n,k}, Delta_{n,k} and Khat_{n,k} from a rational Schoenberg-Edrei
    symbol and verify the whole of eq:principal-minor-transform, plus the
    eq:operator-det and eq:transfer-determinant it rests on."""
    t = sp.symbols("t")
    m = n - k
    order = order or (n + k + 4)

    # D(z) = prod (1 + alpha_i z) / prod (1 - beta_j z);  f(t) = D(-t)
    D = sp.prod([1 + a * t for a in alphas]) / sp.prod([1 - b * t for b in betas])
    f = sp.simplify(D.subs(t, -t))

    # d_n: the coefficients of D
    dser = sp.expand(sp.series(D, t, 0, order + 1).removeO())
    d = [dser.coeff(t, i) for i in range(order + 1)]

    def dcoef(i):
        return sp.Integer(0) if i < 0 or i > order else d[i]

    # B_n(p): the coefficients of F_p = 1/(1 - p + p f)   (eq:intro-pencil)
    bser = sp.expand(sp.series(sp.together(1 / (1 - p + p * f)), t, 0,
                               order + 1).removeO())
    B = [sp.simplify(bser.coeff(t, i)) for i in range(order + 1)]

    # D_{n,k}(p) = det[B_{n-i+j}]_{i,j=1..k}   (eq:intro-staircase)
    Dnk = sp.simplify(sp.Matrix(k, k, lambda i, j: B[n - (i + 1) + (j + 1)]).det())

    # eq:Pnk : P_{n,k} = D_{n,k}/p^k, the division being exact on every stratum
    Pnk = sp.cancel(Dnk / p ** k)
    assert sp.simplify(sp.cancel(Pnk * p ** k - Dnk)) == 0, "P_{n,k} p^k != D_{n,k}"
    assert sp.denom(Pnk) == 1, "p^k does not divide D_{n,k}"
    assert sp.Poly(sp.expand(Pnk), p).degree() == m, "deg P_{n,k} != n-k"

    # T_{n,k} = [d_{k+j-i}], Delta_{n,k} = det T_{n,k}, K_{n,k} = E_n T^{-1} E_n
    T = sp.Matrix(n, n, lambda i, j: dcoef(k + j - i))
    Delta = sp.simplify(T.det())
    assert Delta > 0, "Delta_{n,k} not positive: outside the strict stratum"
    E = sp.diag(*[(-1) ** i for i in range(n)])
    Khat = sp.simplify(E * T.inv() * E)[list(range(m)), list(range(k, n))]  # eq:K-nk
    assert Khat.rows == m and Khat.cols == m
    assert is_totally_nonnegative(Khat), "Khat_{n,k} not totally nonnegative"

    # eq:transfer-determinant : |det Khat| = Delta_{k,n}/Delta_{n,k}
    Delta_kn = sp.Matrix(k, k, lambda i, j: dcoef(n + j - i)).det()
    assert Delta_kn > 0, "Delta_{k,n} not positive: outside the strict stratum"
    assert sp.simplify(sp.Abs(Khat.det()) - Delta_kn / Delta) == 0, \
        "eq:transfer-determinant fails"

    # eq:operator-det, in the parity the corollary consumes
    assert sp.simplify(sp.expand(
        Dnk / p ** k
        - Delta * (p * sp.eye(m) + (-1) ** k * (1 - p) * Khat).det())) == 0, \
        "eq:operator-det fails"

    # eq:principal-minor-transform, the full chain
    Z_from_P = sp.expand((1 - xi) ** m / Delta * Pnk.subs(p, 1 / (1 - xi)))
    Z_from_det = sp.expand((sp.eye(m) + xi * Khat).det())
    assert sp.simplify(Z_from_P - Z_from_det) == 0, \
        "(1-xi)^m/Delta * P(1/(1-xi)) != det(Id + xi Khat)"
    assert sp.simplify(Z_from_det - principal_minor_sum(Khat)) == 0, \
        "det(Id + xi Khat) != principal-minor sum"
    assert all(c >= 0 for c in sp.Poly(Z_from_det, xi).all_coeffs()), \
        "negative coefficient in Z_{n,k}"

    # P_{n,k} has m simple zeros in (0,1); Z_{n,k} has m simple negative zeros; the
    # correspondence is the Moebius map of eq:fugacity-coordinate.  Root counts by
    # Sturm sequence, zero tests by exact substitution.
    Ppoly = sp.Poly(sp.expand(Pnk), p)
    Zpoly = sp.Poly(Z_from_det, xi)
    assert sp.gcd(Ppoly.as_expr(), sp.diff(Ppoly.as_expr(), p)) == 1, \
        "zeros of P_{n,k} not simple"
    assert Ppoly.count_roots(0, 1) == m, "P_{n,k} has a zero outside (0,1)"
    assert Zpoly.degree() == m, "deg Z_{n,k} != m"
    assert sp.gcd(Zpoly.as_expr(), sp.diff(Zpoly.as_expr(), xi)) == 1, \
        "zeros of Z_{n,k} not simple"
    assert Zpoly.count_roots(-sp.oo, 0) == m, "Z_{n,k} has a zero outside (-oo,0)"
    for rho in sp.real_roots(Ppoly):
        xi_star = sp.simplify(-(1 - rho) / rho)
        assert sp.simplify(Z_from_det.subs(xi, xi_star)) == 0, \
            "-(1-rho)/rho is not a zero of Z_{n,k}"
        lam = sp.simplify(rho / (1 - rho))     # inverse of eq:logistic-spectrum
        assert sp.simplify(lam / (1 + lam) - rho) == 0, "eq:logistic-spectrum inverse"
        assert sp.simplify(-1 / lam - xi_star) == 0, "-1/lambda != -(1-rho)/rho"
        assert sp.simplify((lam * sp.eye(m) - Khat).det()) == 0, \
            "lambda is not an eigenvalue of Khat_{n,k}"

    return Z_from_det, Khat


# --------------------------------------------------------------------------
# rem:transfer-not-Hermitian, as an existential statement
# --------------------------------------------------------------------------

def is_diagonally_symmetrizable(K):
    """For an entrywise-positive K, some positive diagonal D makes D K D^{-1}
    symmetric exactly when every 3-cycle of entries equals its reverse."""
    m = K.rows
    assert all(K[i, j] > 0 for i in range(m) for j in range(m)), \
        "the 3-cycle criterion needs positive entries"
    for i in range(m):
        for j in range(m):
            for l in range(m):
                if sp.simplify(K[i, j] * K[j, l] * K[l, i]
                               - K[j, i] * K[l, j] * K[i, l]) != 0:
                    return False
    return True


def not_hermitian_witness(Khat, name):
    """rem:transfer-not-Hermitian says Khat_{n,k} need NOT be symmetric, normal or
    diagonally symmetrizable.  Exhibit one that is none of the three."""
    m = Khat.rows
    assert m >= 3, "%s: every positive 2x2 matrix is diagonally symmetrizable" % name
    assert sp.simplify(Khat - Khat.T) != sp.zeros(m, m), "%s: symmetric" % name
    assert sp.simplify(Khat * Khat.T - Khat.T * Khat) != sp.zeros(m, m), \
        "%s: normal" % name
    assert not is_diagonally_symmetrizable(Khat), \
        "%s: diagonally symmetrizable" % name


def main():
    print("cor:principal-minor-transform -- eq:principal-minor-transform on abstract")
    print("totally nonnegative matrices (exact; oscillatory cases flagged):")
    for name, K, osc in tn_test_matrices():
        poly = check_matrix(name, K, osc)
        print("  PASS  %-26s m=%d osc=%-5s  Z(xi) = %s"
              % (name, K.rows, osc, sp.factor(poly)))

    print()
    print("The same chain on Schoenberg-Edrei data, built from the symbol and the")
    print("pencil: eq:Pnk, eq:transfer-determinant, eq:operator-det, then")
    print("eq:principal-minor-transform and eq:fugacity-zeros.")
    # The strict rank-k stratum needs Delta_{n,k} > 0 AND Delta_{k,n} > 0, i.e. both
    # (k <= a or n <= b) and (n <= a or k <= b) by eq:hook-criterion; oscillation
    # needs k < R = max(a,b).
    cases = [
        ([sp.Rational(1, 2), sp.Rational(1, 3)], [sp.Rational(1, 5)], 3, 1),
        ([sp.Rational(1, 2), sp.Rational(1, 3)], [sp.Rational(1, 5)], 4, 1),
        ([1, sp.Rational(1, 2), sp.Rational(1, 4)], [sp.Rational(1, 3)], 4, 1),
        ([1, sp.Rational(1, 2), sp.Rational(1, 4), sp.Rational(1, 8)],
         [sp.Rational(1, 3)], 4, 3),
        ([1, sp.Rational(1, 2), sp.Rational(1, 4), sp.Rational(1, 8)],
         [sp.Rational(1, 3), sp.Rational(1, 7), sp.Rational(1, 11)], 5, 3),
    ]
    blocks = {}
    for alphas, betas, n, k in cases:
        Z, Khat = se_chain_check(alphas, betas, n, k)
        blocks[(n, k, len(alphas), len(betas))] = Khat
        print("  PASS  n=%d k=%d m=%d  Z(xi) = %s" % (n, k, n - k, sp.expand(Z)))

    print()
    print("rem:transfer-not-Hermitian, as the existential statement it is:")
    for key, Khat in sorted(blocks.items()):
        if Khat.rows < 3:
            continue
        name = "Khat_{%d,%d}" % (key[0], key[1])
        not_hermitian_witness(Khat, name)
        print("  PASS  %s is neither symmetric, nor normal, nor diagonally"
              % name)
        print("        symmetrizable, and the identity holds there anyway")

    print()
    print("ALL PRINCIPAL-MINOR TRANSFORM CHECKS PASSED")
    print("  Coefficient nonnegativity follows from total nonnegativity of")
    print("  Khat_{n,k} alone.  No step used symmetry; tn_with_zero_minor has a")
    print("  vanishing principal minor, so nonnegative and not positive is the")
    print("  sharp word; and the witnesses above show self-adjointness genuinely")
    print("  fails, which is what rem:transfer-not-Hermitian asserts.")


if __name__ == "__main__":
    main()
    sys.exit(0)
