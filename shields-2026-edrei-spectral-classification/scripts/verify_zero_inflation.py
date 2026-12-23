#!/usr/bin/env python3
r"""Paper section 2 (Schoenberg-Edrei symbols, pencils, and principal results) -- sec:setup-main.

Remark rem:zero-inflation, sitting immediately after eq:candD.  The pencil
coefficients of eq:candD,

    c_0(p) = 1,   c_m(p) = p d_m  (m >= 1),   c_m(p) = 0  (m < 0),

have generating function 1 - p + p D(z).  Fixing a radius r inside the disk of
convergence and normalizing turns that pencil into a probability generating
function which is a two-point mixture:

    G(u)   = D(r u) / D(r),
    G_p(u) = (1 - p + p D(r u)) / (1 - p + p D(r)),
    G_p    = 1 - w + w G,             w = p D(r) / (1 - p + p D(r)),

so the pencil is a structural-zero (zero-inflation) deformation of the
Polya-frequency count law determined by D.

Eight checks, all exact:

  (1) sum_m c_m(p) z^m = 1 - p + p D(z)                    -- the bridge to eq:candD
  (2) G is a PGF: nonnegative coefficients, G(1) = 1
  (3) G_p is a PGF, for 0 <= p <= 1
  (4) the mixture identity, on a truncated generic D and independently on a
      genuine Schoenberg-Edrei symbol e^{gamma z}(1 + alpha z)/(1 - beta z)
  (5) w in [0,1], with w = 0 at p = 0 and w = 1 at p = 1
  (6) ZERO-INFLATION, NOT A LAW SUPPORTED AWAY FROM THE ORIGIN: G itself
      charges {0} with mass 1/D(r) > 0, so the mixed-in component is not
      concentrated on the positive integers.

  (7) the staircase bridge the remark's last sentence needs: the rank-k
      staircase minor of the NORMALIZED law is r^{kn} N^{-n} cD_{n,k}(p) with
      N = 1 - p + p D(r), a strictly positive multiple, so the two have the
      same zeros in p on [0,1].  Without this the remark's closing claim would
      not follow from eq:candD.
  (8) N = 1 - p + p D(r) >= 1 on [0,1], which is what the remark asserts about
      the unnormalized coefficient sum: it follows from d_0 = 1, d_m >= 0 and
      r > 0, all three checked exactly.

Exact rational/symbolic arithmetic throughout; no numpy, no floating point.
"""
import sys

import sympy as sp

z, u, p, r = sp.symbols("z u p r")


# --------------------------------------------------------------------------
# (1) the pencil generating function is 1 - p + p D
# --------------------------------------------------------------------------

def check_pencil_generating_function(order=8):
    """eq:candD: c_0 = 1, c_m = p d_m (m >= 1).  Sum c_m z^m = 1 - p + p D(z)."""
    d = sp.symbols("d1:%d" % (order + 1))          # d_1 .. d_order
    D = 1 + sum(d[i - 1] * z ** i for i in range(1, order + 1))   # d_0 = 1
    c = [sp.Integer(1)] + [p * d[i - 1] for i in range(1, order + 1)]
    lhs = sum(c[i] * z ** i for i in range(order + 1))
    assert sp.expand(lhs - (1 - p + p * D)) == 0, \
        "sum c_m(p) z^m != 1 - p + p D(z)"
    return D, c


# --------------------------------------------------------------------------
# (2)-(6) the two generating functions and the mixture
# --------------------------------------------------------------------------

def coefficients(expr, var, order):
    ser = sp.series(expr, var, 0, order + 1).removeO()
    return [sp.simplify(sp.expand(ser).coeff(var, i)) for i in range(order + 1)]


def check_mixture(D_expr, name, order=6, subs=None):
    """The mixture identity and the PGF properties, for a given symbol D."""
    subs = subs or {}
    Dr = D_expr.subs(z, r)
    Dru = D_expr.subs(z, r * u)
    N = 1 - p + Dr * p

    G = Dru / Dr
    G_p = (1 - p + p * Dru) / N
    w = p * Dr / N

    # (4) the mixture identity, as an identity in u, p, r
    assert sp.simplify(sp.together(G_p - (1 - w + w * G))) == 0, \
        "%s: G_p != 1 - w + w G" % name

    # (2),(3) unit mass at u = 1
    assert sp.simplify(G.subs(u, 1) - 1) == 0, "%s: G(1) != 1" % name
    assert sp.simplify(G_p.subs(u, 1) - 1) == 0, "%s: G_p(1) != 1" % name

    # (6) zero-inflation: G puts mass 1/D(r) at the origin, so the mixed-in
    # component is not supported away from the origin
    assert sp.simplify(G.subs(u, 0) - 1 / Dr) == 0, "%s: G(0) != 1/D(r)" % name
    # the total mass at the origin agrees with the mixture reading
    assert sp.simplify(sp.together(G_p.subs(u, 0) - ((1 - w) + w / Dr))) == 0, \
        "%s: mass at 0 disagrees with the mixture" % name
    assert sp.simplify(sp.together(G_p.subs(u, 0) - 1 / N)) == 0, \
        "%s: G_p(0) != 1/N" % name

    # (2),(3) nonnegative coefficients, at concrete nonnegative data
    if subs:
        Dr_num = sp.nsimplify(Dr.subs(subs))
        assert Dr_num > 1, "%s: D(r) must exceed 1 for d_0 = 1, d_m >= 0" % name
        for pv in [sp.Integer(0), sp.Rational(1, 4), sp.Rational(1, 2),
                   sp.Rational(3, 4), sp.Integer(1)]:
            loc = dict(subs)
            loc[p] = pv
            for k, c in enumerate(coefficients(G.subs(loc), u, order)):
                assert c >= 0, "%s: G coefficient %d negative: %s" % (name, k, c)
            for k, c in enumerate(coefficients(G_p.subs(loc), u, order)):
                assert c >= 0, "%s: G_p coefficient %d negative: %s" % (name, k, c)

            # (5) w in [0,1], with the two endpoints exact
            wv = sp.simplify(w.subs(loc))
            assert 0 <= wv <= 1, "%s: w = %s outside [0,1] at p = %s" % (name, wv, pv)
            if pv == 0:
                assert wv == 0, "%s: w != 0 at p = 0" % name
            if pv == 1:
                assert wv == 1, "%s: w != 1 at p = 1" % name

        # G is NOT concentrated away from the origin
        assert sp.simplify(G.subs(subs).subs(p, sp.Rational(1, 2)).subs(u, 0)) > 0, \
            "%s: G(0) = 0, so the mixed-in component would miss the origin" % name

    return G, G_p, w


# --------------------------------------------------------------------------
# (7) the staircase bridge: normalizing does not move the zeros in p
# --------------------------------------------------------------------------

def check_staircase_bridge(D_expr, n, k, subs, order=None):
    """The rank-k staircase minor of the normalized law equals
    r^{kn} N^{-n} cD_{n,k}(p), so the zero sets in p coincide on [0,1].

    The identity is multilinearity plus a diagonal rescaling, so it holds for an
    arbitrary nonzero normalizer.  It is therefore checked against a FREE
    positive symbol nu standing for 1/N -- stronger than the single value the
    remark uses -- with the concrete rational symbol data substituted into the
    coefficients first.  Both moves keep the arithmetic exact; leaving gamma,
    alpha, beta symbolic inside an n x n determinant instead makes the n = 4
    case blow up.  Positivity of the actual multiplier is a separate scalar
    check, and check (8) supplies N >= 1.
    """
    order = order or (n + k + 2)
    rv = subs[r]
    assert rv > 0, "the radius must be positive"
    dser = [sp.nsimplify(v.subs(subs)) for v in coefficients(D_expr, z, order)]
    assert dser[0] == 1, "d_0 != 1"
    assert all(v >= 0 for v in dser), "the symbol coefficients must be nonnegative"

    nu = sp.Symbol("nu", positive=True)            # nu stands for 1/N

    def cm(i):
        if i < 0 or i > order:
            return sp.Integer(0)
        return sp.Integer(1) if i == 0 else p * dser[i]

    # cD_{n,k}(p) of eq:candD
    Dnk = sp.Matrix(n, n, lambda i, j: cm(k + j - i)).det()

    # the same minor built from the coefficients of the NORMALIZED law
    # G_p(u) = sum_m c_m(p) r^m u^m / N
    Dnk_norm = sp.Matrix(
        n, n, lambda i, j: cm(k + j - i) * rv ** (k + j - i) * nu).det()

    assert sp.expand(Dnk_norm - rv ** (k * n) * nu ** n * Dnk) == 0, \
        "n=%d k=%d: normalized staircase minor != r^{kn} N^{-n} cD_{n,k}" % (n, k)

    # (8) N = 1 - p + p D(r) >= 1 on [0,1]: exact, from d_0 = 1 and d_m >= 0.
    # The truncation is a lower bound for D(r) because the omitted tail is
    # nonnegative, and its leading term is already d_0 = 1.
    Dr_low = sum(dser[i] * rv ** i for i in range(order + 1))
    assert Dr_low >= 1, "D(r) >= d_0 = 1 fails"
    Dsym = sp.Symbol("Dr", positive=True)
    assert sp.expand((1 - p + p * Dsym) - (1 + p * (Dsym - 1))) == 0, \
        "N != 1 + p (D(r) - 1)"

    # the multiplier is strictly positive on 0 <= p <= 1, so the zeros agree
    for pv in [sp.Integer(0), sp.Rational(1, 3), sp.Rational(1, 2), sp.Integer(1)]:
        N_low = 1 - pv + pv * Dr_low
        assert N_low >= 1, "n=%d k=%d: N < 1 at p=%s" % (n, k, pv)
        assert rv ** (k * n) / N_low ** n > 0, \
            "n=%d k=%d: multiplier not positive at p=%s" % (n, k, pv)
    return Dnk


def main():
    print("rem:zero-inflation -- the structural-zero reading of eq:candD")
    print()

    D_generic, _ = check_pencil_generating_function()
    print("  PASS  (1) sum_m c_m(p) z^m = 1 - p + p D(z)                [eq:candD]")

    # a truncated generic symbol with free nonnegative coefficients
    check_mixture(D_generic, "generic truncated D")
    print("  PASS  (4) mixture identity on a truncated generic D, symbolically")

    # a genuine Schoenberg-Edrei symbol e^{gamma z} (1 + alpha z)/(1 - beta z)
    gamma, alpha, beta = sp.symbols("gamma alpha beta", nonnegative=True)
    D_se = sp.exp(gamma * z) * (1 + alpha * z) / (1 - beta * z)
    subs_se = {gamma: sp.Rational(1, 2), alpha: sp.Rational(1, 3),
               beta: sp.Rational(1, 5), r: sp.Rational(1, 2)}
    check_mixture(D_se, "Schoenberg-Edrei e^{gamma z}(1+alpha z)/(1-beta z)",
                  subs=subs_se)
    print("  PASS  (2),(3) both are PGFs; (5) w in [0,1], 0 at p=0, 1 at p=1")
    print("  PASS  (4) mixture identity again on a genuine Schoenberg-Edrei symbol")
    print("  PASS  (6) G(0) = 1/D(r) > 0: the mixed-in component reaches the origin")

    for n, k in [(2, 1), (3, 1), (3, 2), (4, 1), (4, 2), (4, 3),
                 (5, 1), (5, 3), (6, 3)]:
        check_staircase_bridge(D_se, n, k, subs_se)
    print("  PASS  (7) normalized staircase minor = r^{kn} N^{-n} cD_{n,k}(p) at")
    print("            nine (n,k), for a free normalizer, so the zeros in p are unmoved")
    print("  PASS  (8) N = 1 - p + p D(r) >= 1 on [0,1], from d_0 = 1 and d_m >= 0")

    print()
    print("ALL ZERO-INFLATION CHECKS PASSED")
    print("  The deformation is structural-zero / zero-inflation.  The mixed-in")
    print("  component G charges the origin with mass 1/D(r) > 0, so the component")
    print("  is not supported away from the origin, which is what rem:zero-inflation")
    print("  asserts and what a law concentrated on the positive integers would deny.")


if __name__ == "__main__":
    main()
    sys.exit(0)
