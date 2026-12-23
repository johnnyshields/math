#!/usr/bin/env python3
r"""Paper section 2 (Schoenberg-Edrei symbols, pencils, and principal results) -- sec:setup-main.

Remark rem:zero-inflation, closing sentence, and the pencil eq:candD it deforms.

verify_zero_inflation.py already checks the remark as printed: it runs the
scaling law on the actual pencil coefficients c_m(p) of eq:candD, which vanish
for m < 0, with a free positive normalizer.  This script checks the two
STRENGTHENINGS under which the identity still holds, both of which are needed to
state it without side conditions:

  (A) FREE TWO-SIDED COEFFICIENTS.  The identity

          c'_m = c_m r^m / S   ==>   det[c'_{k+j-i}] = r^{kn} S^{-n} det[c_{k+j-i}]

      needs no support assumption on c at all: it holds for an arbitrary
      two-sided sequence c : Z -> R, with independent symbols at the negative
      indices, because it is multilinearity plus a diagonal rescaling.  The
      version proved in verify_zero_inflation.py substitutes c_m = 0 for m < 0
      first, which is the special case eq:candD needs but a weaker statement.

  (B) NO HYPOTHESIS ON S.  The r factor must be invertible; S need not be.  With
      the convention x/0 = 0 the identity survives S = 0: for n >= 1 both sides
      are 0, and for n = 0 both sides are 1 (empty determinant, 0^0 = 1).

  (C) The pencil eq:candD extended to Z, and the coefficients of G_p.  The
      m-th coefficient of G_p is c_m(p) r^m / S, so the deformed law of the
      remark is exactly the rescaling in (A) applied to eq:candD.  In
      particular the coefficient at the origin is 1/S, not 1 -- the numerator
      contributes 1 - p + p d_0 = 1 there, since d_0 = 1.

Exact symbolic arithmetic throughout; no floating point.
"""
import sys

import sympy as sp

p, r, S, u = sp.symbols("p r S u")


def lean_div(a, b):
    """Division with the Lean/Mathlib convention x / 0 = 0."""
    return sp.Integer(0) if b == 0 else a / b


# --------------------------------------------------------------------------
# (A) the scaling law for a free two-sided coefficient sequence
# --------------------------------------------------------------------------

def check_free_scaling(n, k, half_width=8):
    """det[c_{k+j-i} r^{k+j-i} / S] = r^{kn} S^{-n} det[c_{k+j-i}], with every
    c_m an independent symbol -- negative indices included, no support
    assumption.  This is the statement the Lean theorem `det_toeplitz_scale`
    makes: its hypothesis is `r != 0` and nothing else."""
    csym = {m: sp.Symbol("c_%s" % ("m%d" % -m if m < 0 else "%d" % m))
            for m in range(-half_width, half_width + 1)}

    def c(m):
        assert m in csym, "index %d outside the symbol window" % m
        return csym[m]

    base = sp.Matrix(n, n, lambda i, j: c(k + j - i))
    deformed = sp.Matrix(n, n, lambda i, j: c(k + j - i) * r ** (k + j - i) / S)

    lhs = deformed.det()
    rhs = r ** (k * n) / S ** n * base.det()
    assert sp.cancel(sp.together(sp.expand(lhs - rhs))) == 0, \
        "n=%d k=%d: free-coefficient scaling law fails" % (n, k)

    # the exponent is r^{kn} and nothing else: perturbing it breaks the identity
    for bad in (k * n - 1, k * n + 1):
        wrong = r ** bad / S ** n * base.det()
        assert sp.cancel(sp.together(sp.expand(lhs - wrong))) != 0, \
            "n=%d k=%d: exponent r^%d also works, so r^{kn} is not forced" % (n, k, bad)
    return lhs


# --------------------------------------------------------------------------
# (B) the degenerate normalizer S = 0, under the Lean convention x/0 = 0
# --------------------------------------------------------------------------

def check_degenerate_normalizer(n, k, rv=sp.Rational(3, 2)):
    """With x/0 = 0 every deformed entry is 0, so the deformed determinant is 0
    for n >= 1 and 1 for n = 0; the right-hand side r^{kn} / 0^n agrees, since
    0^0 = 1.  No hypothesis on S is therefore needed."""
    dvals = {m: sp.Rational(m * m + 1, 7) for m in range(-6, 9)}

    base = sp.Matrix(n, n, lambda i, j: dvals[k + j - i])
    deformed = sp.Matrix(
        n, n, lambda i, j: lean_div(dvals[k + j - i] * rv ** (k + j - i), sp.Integer(0)))

    lhs = deformed.det()
    rhs = lean_div(rv ** (k * n), sp.Integer(0) ** n) * base.det()
    assert sp.simplify(lhs - rhs) == 0, \
        "n=%d k=%d: S = 0 case disagrees (%s vs %s)" % (n, k, lhs, rhs)
    if n == 0:
        assert lhs == 1, "n=0: the empty determinant is not 1"
    else:
        assert lhs == 0, "n=%d: the deformed determinant is not 0 at S = 0" % n
    return lhs


# --------------------------------------------------------------------------
# (C) eq:candD on Z, and the coefficients of G_p
# --------------------------------------------------------------------------

def check_pencil_coefficients(order=7):
    """c_0(p) = 1, c_m(p) = p d_m for m >= 1, c_m(p) = 0 for m < 0; and
    [u^m] G_p = c_m(p) r^m / S with S = 1 - p + p D(r).  The value at the origin
    is 1/S."""
    d = sp.symbols("d1:%d" % (order + 1), nonnegative=True)
    D = 1 + sum(d[i - 1] * sp.Symbol("z") ** i for i in range(1, order + 1))
    z = sp.Symbol("z")

    def cm(m):
        if m < 0:
            return sp.Integer(0)
        if m == 0:
            return sp.Integer(1)
        return p * d[m - 1] if m <= order else sp.Integer(0)

    Dr = D.subs(z, r)
    Dru = D.subs(z, r * u)
    Sv = 1 - p + p * Dr

    # the normalizer of the remark, and the assertion that it is 1 + p (D(r) - 1)
    assert sp.expand(Sv - (1 + p * (Dr - 1))) == 0, "S != 1 + p (D(r) - 1)"

    G_p = (1 - p + p * Dru) / Sv
    series = sp.expand(sp.series(G_p * Sv, u, 0, order + 1).removeO())
    for m in range(order + 1):
        got = sp.expand(series.coeff(u, m))
        want = sp.expand(cm(m) * r ** m)
        assert sp.simplify(got - want) == 0, \
            "[u^%d] of the G_p numerator is %s, not c_%d(p) r^%d" % (m, got, m, m)

    # the coefficient at the origin is 1/S, not 1
    assert sp.simplify(G_p.subs(u, 0) - 1 / Sv) == 0, "G_p(0) != 1/S"
    assert sp.simplify(cm(0) * r ** 0 / Sv - 1 / Sv) == 0, "c_0(p) r^0 / S != 1/S"

    # negative indices really are zero, which is what makes (A) a strengthening
    for m in (-1, -2, -5):
        assert cm(m) == 0, "c_%d(p) != 0" % m
    return G_p


def main():
    print("rem:zero-inflation -- the scaling law without side conditions")
    print()

    pairs = [(n, k) for n in (1, 2, 3, 4) for k in (0, 1, 2, 3)]
    for n, k in pairs:
        check_free_scaling(n, k)
    print("  PASS  (A) det[c_m r^m / S] = r^{kn} S^{-n} det[c_m] for FREE two-sided c,")
    print("            at %d (n,k) pairs, n = 1..4, k = 0..3, negative indices" % len(pairs))
    print("            carrying independent symbols; r^{kn} is forced, r^{kn+-1} fails")

    for n in (0, 1, 2, 3):
        for k in (0, 1, 2):
            check_degenerate_normalizer(n, k)
    print("  PASS  (B) S = 0 needs no exclusion under x/0 = 0: both sides vanish for")
    print("            n >= 1 and both are 1 for n = 0")

    check_pencil_coefficients()
    print("  PASS  (C) [u^m] G_p = c_m(p) r^m / S for eq:candD extended by 0 to m < 0;")
    print("            the coefficient at the origin is 1/S, not 1")

    print()
    print("ALL FREE-SCALING CHECKS PASSED")
    print("  The exponent r^{kn} printed in rem:zero-inflation is correct, and the")
    print("  identity it rests on needs neither a support assumption on the")
    print("  coefficient sequence nor invertibility of the normalizer.")


if __name__ == "__main__":
    main()
    sys.exit(0)
