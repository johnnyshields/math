"""The order recomputed on a cancellation stratum (Appendix A).

Equation \\ref{eq:appNF-adapted-orders} takes its orders on an order stratum, and
Lemma \\ref{lem:appNF-order-strata} computes them along a monomial scaling as the least weight
whose level does not vanish identically.  Restricting to a subfamily where a leading function
vanishes identically recomputes them.  Two notions of "least weight" are in play and this script
separates them: least weight carrying a nonzero COEFFICIENT, and least weight whose LEVEL does not
vanish identically on the stratum.  They agree on the whole parameter space and part company on a
stratum, which is the whole content of the recursion.  Every claim is asserted, not printed.

(1) The two orders differ.  For phi = u_1 - u_2 + u_1^2 at equal weights the coefficient order is
    1 with level lambda_1 - lambda_2, and on Sigma = {lambda_1 = lambda_2} that level vanishes
    identically while the weight-2 level lambda_1^2 does not, so the order there is 2.

(2) The sub-order part vanishes EXACTLY, not merely to leading order.  On Sigma the scaled
    coefficient has no n^{-w} term at all for w below the restricted order -- the levels below it
    are zero as polynomials on Sigma, so they contribute nothing at every n.  This is what lets
    the expansion be proved by the same argument as on the whole space, and it is checked here by
    reading the coefficients of the Laurent polynomial in 1/n rather than by taking a limit.

(3) The minimum is over levels, not over the next weight present.  A family whose weight-2 level
    is lambda_1(lambda_1 - lambda_2) also vanishes on Sigma, so the order jumps 1 -> 3, skipping a
    weight that carries nonzero coefficients.

(4) Unequal weights, and a curved stratum.  With mu = (1,2) and Sigma = {lambda_2 = lambda_1^2}
    the same three statements hold, so nothing depends on the stratum being linear or on the
    weights being equal.

(5) No recursion off the cancellation locus.  Where the ambient level survives somewhere on the
    stratum the two orders agree, which is the hypothesis that stops the recursion.

(6) The expansion holds at the recomputed order: n^rho * phi(u_n) tends to the recomputed level,
    on the stratum, checked as a symbolic limit.
"""
import sympy as sp

n = sp.symbols("n", positive=True)
l1, l2 = sp.symbols("lambda_1 lambda_2")


def level(coeffs, mu, w):
    """The weight-w level, a polynomial in lambda."""
    out = sp.Integer(0)
    for kappa, c in coeffs.items():
        if sum(m * k for m, k in zip(mu, kappa)) == w:
            out += c * l1 ** kappa[0] * l2 ** kappa[1]
    return sp.expand(out)


def weights(coeffs, mu):
    """The weights carrying a nonzero coefficient, ascending."""
    return sorted({sum(m * k for m, k in zip(mu, kappa))
                   for kappa, c in coeffs.items() if c != 0})


def coeff_order(coeffs, mu):
    """Least weight carrying a nonzero coefficient."""
    return min(weights(coeffs, mu))


def level_order(coeffs, mu, subs):
    """Least weight whose level does not vanish identically on the stratum."""
    for w in weights(coeffs, mu):
        if sp.simplify(level(coeffs, mu, w).subs(subs)) != 0:
            return w
    raise AssertionError("every level vanishes on the stratum: path-flat there")


def scaled(coeffs, mu):
    """phi(u_n) with u_l = lambda_l * n^{-mu_l}."""
    out = sp.Integer(0)
    for kappa, c in coeffs.items():
        out += c * (l1 * n ** (-mu[0])) ** kappa[0] * (l2 * n ** (-mu[1])) ** kappa[1]
    return sp.expand(out)


def nu_coefficients(expr):
    """The map w -> coefficient of n^{-w} in a finite sum of powers of n."""
    out = {}
    for term in sp.Add.make_args(sp.expand(expr)):
        p = sp.Poly(term, n) if term.is_polynomial(n) else None
        deg = sp.degree(term, n) if p is not None else sp.simplify(
            sp.log(term / term.subs(n, 1)) / sp.log(n))
        out.setdefault(sp.nsimplify(-deg), sp.Integer(0))
        out[sp.nsimplify(-deg)] += sp.simplify(term * n ** (-deg))
    return {w: sp.expand(c) for w, c in out.items() if sp.expand(c) != 0}


def check_case(name, coeffs, mu, subs, want_ambient, want_restricted, want_level):
    rho_amb = coeff_order(coeffs, mu)
    assert rho_amb == want_ambient, (name, rho_amb, want_ambient)

    # on the whole space the two notions agree: no substitution, nothing cancels
    assert level_order(coeffs, mu, {}) == rho_amb, name

    rho_res = level_order(coeffs, mu, subs)
    assert rho_res == want_restricted, (name, rho_res, want_restricted)
    assert rho_res > rho_amb, name

    lead = sp.simplify(level(coeffs, mu, rho_res).subs(subs))
    assert sp.simplify(lead - want_level) == 0, (name, lead, want_level)
    assert lead != 0, name

    # (2) exactness: on the stratum no power below the restricted order survives, at any n
    on_sigma = sp.expand(scaled(coeffs, mu).subs(subs))
    for w, c in nu_coefficients(on_sigma).items():
        assert w >= rho_res, (name, "residual power below the restricted order", w, c)

    # (6) the expansion at the recomputed order
    lim = sp.limit(sp.expand(n ** rho_res * on_sigma), n, sp.oo)
    assert sp.simplify(lim - lead) == 0, (name, lim, lead)
    return rho_amb, rho_res


# (1), (2), (6): phi = u_1 - u_2 + u_1^2, equal weights, Sigma = {lambda_1 = lambda_2}
A = {(1, 0): sp.Integer(1), (0, 1): sp.Integer(-1), (2, 0): sp.Integer(1)}
assert check_case("A", A, (1, 1), {l2: l1}, 1, 2, l1 ** 2) == (1, 2)
assert sp.expand(level(A, (1, 1), 1) - (l1 - l2)) == 0
assert sp.simplify(level(A, (1, 1), 1).subs({l2: l1})) == 0
assert level(A, (1, 1), 1) != 0            # nonzero as a polynomial, zero on Sigma

# (3) the minimum is over levels: weight 2 carries coefficients but its level dies on Sigma too
B = {(1, 0): sp.Integer(1), (0, 1): sp.Integer(-1),
     (2, 0): sp.Integer(1), (1, 1): sp.Integer(-1), (3, 0): sp.Integer(1)}
assert 2 in weights(B, (1, 1))
assert sp.expand(level(B, (1, 1), 2) - l1 * (l1 - l2)) == 0
assert sp.simplify(level(B, (1, 1), 2).subs({l2: l1})) == 0
assert check_case("B", B, (1, 1), {l2: l1}, 1, 3, l1 ** 3) == (1, 3)

# (4) unequal weights mu = (1,2), curved stratum Sigma = {lambda_2 = lambda_1^2}
C = {(2, 0): sp.Integer(1), (0, 1): sp.Integer(-1), (3, 0): sp.Integer(1)}
assert weights(C, (1, 2)) == [2, 3]
assert sp.expand(level(C, (1, 2), 2) - (l1 ** 2 - l2)) == 0
assert check_case("C", C, (1, 2), {l2: l1 ** 2}, 2, 3, l1 ** 3) == (2, 3)

# (5) no recursion where the ambient level survives on the stratum
D = {(1, 0): sp.Integer(1), (0, 1): sp.Integer(1), (2, 0): sp.Integer(1)}
assert coeff_order(D, (1, 1)) == 1
assert level_order(D, (1, 1), {l2: l1}) == 1
assert sp.simplify(level(D, (1, 1), 1).subs({l2: l1}) - 2 * l1) == 0

# the exactness guard of (2) is not vacuous: on a stratum that does not kill the weight-1 level
# the scaled coefficient does carry an n^{-1} term, and the guard fires on it
bad = sp.expand(scaled(A, (1, 1)).subs({l2: 2 * l1}))
assert any(w < 2 for w in nu_coefficients(bad)), "the exactness guard is vacuous"

# and the restricted order is never below the ambient one, on any of the four
for name, coeffs, mu, subs in (("A", A, (1, 1), {l2: l1}), ("B", B, (1, 1), {l2: l1}),
                               ("C", C, (1, 2), {l2: l1 ** 2}), ("D", D, (1, 1), {l2: l1})):
    assert level_order(coeffs, mu, subs) >= coeff_order(coeffs, mu), name

print("ALL PASS")
