r"""Paper section 9 (Generic bi-infinite bands and two sinc edges) -- thm:principal-pair.

Where the convention |t_{k+2}| = infinity in eq:packet-gaps is needed.

The proof of thm:principal-pair reads the second inequality of eq:packet-gaps
with |t_{k+2}| = infinity "where R = k+1", R = max(a,b) being the degree of
H_p = (1-p)C + pA on the rational strata.  That is not the only configuration
in scope carrying no level root of rank k+2.  For a = b = R the leading
coefficient

    ell(p) = [t^R] H_p = (1-p) e_R(beta) + p (-1)^R e_R(alpha)

vanishes at one interior parameter p_* when R is odd (prop:app-L1-rational),
and there the degree falls by exactly one, to R - 1.  With k odd and R = k + 2
that leaves exactly k+1 finite level roots, so t_{k+2} again does not exist --
at a single parameter of (0,1) rather than throughout it.

Asserted here:

  (1) the smallest instance k = 1, a = b = R = 3, alpha = beta = (1,2,3),
      exactly: p_* = 1/2, H_{p_*} = 1 + 11 t^2 of degree 2 = k+1, its two
      roots finite, nonzero and equimodular, and no root of rank k+2;
  (2) R = k+2 is not R = k+1, so the reading the proof names does not cover it;
  (3) the hypotheses of thm:principal-pair hold at that symbol -- k odd,
      a >= k+1, b >= k+1, x_k < x_{k+1}, y_k < y_{k+1};
  (4) deg H_p = R at every other rational p of (0,1), ell carrying the single
      zero p_*, so the absence is at one parameter and not on an interval;
  (5) a second, unsymmetric instance at the same (k,R), and one at k = 3,
      R = 5, so the finding is not an artifact of alpha = beta;
  (6) the boundary is exactly R = k+2: over a = b = R symbols with R odd, k
      odd and k < R, the interior drop leaves exactly k+1 finite roots iff
      R = k+2, and strictly more when R > k+2;
  (7) at R = k+1 with k odd the drop parameter is not interior, so there the
      absence of t_{k+2} holds throughout (0,1) -- the case already named.

Exact rational arithmetic throughout; moduli are compared with mpmath at 60
digits.
"""

import sympy as sp
import mpmath as mp

mp.mp.dps = 60

t, p = sp.symbols("t p")


def symbol(alpha, beta):
    """A(t) = prod(1 - alpha_i t), C(t) = prod(1 + beta_j t), gamma = 0."""
    A = sp.prod([1 - sp.Integer(a) * t for a in alpha])
    C = sp.prod([1 + sp.Integer(b) * t for b in beta])
    return sp.expand(A), sp.expand(C)


def pencil(alpha, beta, pval):
    A, C = symbol(alpha, beta)
    return sp.Poly(sp.expand((1 - pval) * C + pval * A), t)


def leading_coeff_affine(alpha, beta):
    """ell(p) = [t^R] H_p as an exact affine polynomial in p, for a = b = R."""
    R = len(alpha)
    assert len(beta) == R
    eR_a = sp.prod([sp.Integer(a) for a in alpha])
    eR_b = sp.prod([sp.Integer(b) for b in beta])
    return sp.expand((1 - p) * eR_b + p * (-1) ** R * eR_a)


def drop_parameter(alpha, beta):
    ell = leading_coeff_affine(alpha, beta)
    roots = sp.solve(sp.Eq(ell, 0), p)
    assert len(roots) == 1, (alpha, beta, roots)
    return sp.nsimplify(roots[0])


def finite_roots(poly):
    """Roots with multiplicity, as mpmath complex numbers."""
    coeffs = [mp.mpf(sp.Rational(c).p) / mp.mpf(sp.Rational(c).q) for c in poly.all_coeffs()]
    return mp.polyroots(coeffs, maxsteps=200, extraprec=400)


def ordered_moduli(poly):
    return sorted(abs(r) for r in finite_roots(poly))


# ------------------------------------------------- ell against the expansion

# The affine form used above is cross-checked against the coefficient read off
# the expanded pencil, symbolically in p, so the docstring's formula for ell is
# not taken on trust.
for al, be in [((1, 2, 3), (1, 2, 3)), ((1, 2, 3), (1, 4, 9)),
               ((1, 2, 3, 5, 7), (2, 3, 5, 7, 11))]:
    RR = len(al)
    A, C = symbol(al, be)
    Hp = sp.Poly(sp.expand((1 - p) * C + p * A), t)
    measured = sp.expand(Hp.coeff_monomial(t ** RR))
    assert sp.simplify(measured - leading_coeff_affine(al, be)) == 0, (al, be, measured)

# ---------------------------------------------------------------- (1),(2),(3)

k = 1
alpha = (1, 2, 3)
beta = (1, 2, 3)
a = b = R = 3

assert k % 2 == 1
assert R == max(a, b)
assert R == k + 2
assert R != k + 1, "the reading the proof names is R = k+1; this instance is not it"
assert R % 2 == 1
assert a >= k + 1 and b >= k + 1

x = sorted(sp.Rational(1, ai) for ai in alpha)
y = sorted(sp.Rational(1, bj) for bj in beta)
assert x[k - 1] < x[k], (x, "x_k < x_{k+1} fails")
assert y[k - 1] < y[k], (y, "y_k < y_{k+1} fails")

p_star = drop_parameter(alpha, beta)
assert p_star == sp.Rational(1, 2), p_star
assert 0 < p_star < 1

H_star = pencil(alpha, beta, p_star)
assert sp.expand(H_star.as_expr() - (1 + 11 * t ** 2)) == 0, H_star.as_expr()
assert H_star.degree() == R - 1 == k + 1, H_star.degree()
assert H_star.eval(0) == 1

roots_star = finite_roots(H_star)
assert len(roots_star) == k + 1 == 2
assert all(abs(r) > 0 for r in roots_star), "no level root at the origin"
assert all(mp.isfinite(r.real) and mp.isfinite(r.imag) for r in roots_star)

mods = ordered_moduli(H_star)
assert abs(mods[0] - mods[1]) < mp.mpf(10) ** -50, mods
assert abs(mods[0] - 1 / mp.sqrt(11)) < mp.mpf(10) ** -50, mods

# t_{k+2} does not exist: the polynomial carries exactly k+1 roots.
assert H_star.degree() < k + 2, "a rank-(k+2) level root would exist"

# ---------------------------------------------------------------------- (4)

ell = leading_coeff_affine(alpha, beta)
assert sp.Poly(ell, p).degree() == 1
for num, den in [(1, 7), (1, 4), (1, 3), (2, 5), (3, 5), (2, 3), (3, 4), (6, 7)]:
    pv = sp.Rational(num, den)
    assert pv != p_star
    Hp = pencil(alpha, beta, pv)
    assert Hp.degree() == R, (pv, Hp.degree())
    assert len(finite_roots(Hp)) == R
    assert ordered_moduli(Hp)[k + 1] < mp.inf, "t_{k+2} is finite off p_*"

# ---------------------------------------------------------------------- (5)

for kk, al, be in [
    (1, (1, 2, 3), (1, 4, 9)),
    (1, (2, 5, 7), (1, 3, 11)),
    (3, (1, 2, 3, 4, 5), (1, 2, 3, 4, 5)),
    (3, (1, 2, 3, 5, 7), (2, 3, 5, 7, 11)),
]:
    RR = len(al)
    assert RR == len(be) == kk + 2 and RR % 2 == 1 and kk % 2 == 1
    ps = drop_parameter(al, be)
    assert 0 < ps < 1, (al, be, ps)
    Hs = pencil(al, be, ps)
    assert Hs.degree() == RR - 1 == kk + 1, (al, be, Hs.degree())
    assert len(finite_roots(Hs)) == kk + 1
    xs = sorted(sp.Rational(1, ai) for ai in al)
    ys = sorted(sp.Rational(1, bj) for bj in be)
    assert xs[kk - 1] < xs[kk] and ys[kk - 1] < ys[kk]

# ---------------------------------------------------------------------- (6)

BASE = (1, 2, 3, 5, 7, 11, 13)
witnesses = []
for RR in (3, 5, 7):
    al = BASE[:RR]
    be = tuple(bj + 1 for bj in BASE[:RR])
    ps = drop_parameter(al, be)
    assert 0 < ps < 1, (RR, ps)
    Hs = pencil(al, be, ps)
    assert Hs.degree() == RR - 1, (RR, Hs.degree())
    for kk in range(1, RR, 2):
        surviving = Hs.degree()
        if RR == kk + 2:
            assert surviving == kk + 1, (RR, kk, surviving)
            witnesses.append((kk, RR))
        else:
            assert RR > kk + 2
            assert surviving > kk + 1, (RR, kk, surviving)
assert witnesses == [(1, 3), (3, 5), (5, 7)], witnesses

# ---------------------------------------------------------------------- (7)

for kk in (1, 3, 5):
    RR = kk + 1
    assert RR % 2 == 0, "k odd forces R = k+1 even"
    al = BASE[:RR]
    be = tuple(bj + 1 for bj in BASE[:RR])
    ps = drop_parameter(al, be)
    assert not (0 < ps < 1), (kk, ps)
    for num, den in [(1, 5), (1, 2), (4, 5)]:
        Hp = pencil(al, be, sp.Rational(num, den))
        assert Hp.degree() == RR == kk + 1
        assert Hp.degree() < kk + 2, "t_{k+2} absent throughout (0,1)"

print("check_principal_pair_degree_drop: PASS")
