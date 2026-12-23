r"""Appendix A -- "the numerator is entire in z", as
EdreiClass/MinorHolomorphy.lean discharges it.

thm:app-cluster's proof sets E_{n,k} = D_{n,k}/(A_k R_k^{-n}) - 1 and asserts
that the numerator D_{n,k} is entire in the pencil parameter.  The Lean
development discharges that from Base/StaircaseFactor.lean's staircasePoly: the
parameter enters the staircase minor POLYNOMIALLY, so no analysis is involved.
This script checks the three things that claim rests on.

  (1) D_{n,k}(p) really is a polynomial in p, exactly.  The Toeplitz entries are
      the coefficients of pencilInv p d = (1 - p h)^{-1} with h = 1 - f; since h
      has zero constant term the geometric series terminates degreewise,
      [t^m](1 - p h)^{-1} = sum_{l<=m} p^l [t^m]h^l, a polynomial in p of degree
      <= m.  Verified symbolically: the determinant is a sympy Poly in p at
      several (k, n), with the predicted degree bound.

  (2) The coefficient sequence d is parameter-FREE.  This is the whole reason
      (1) holds, and it is the thing that would break if the appendix's z entered
      the symbol as well as the pencil.  Checked by confirming that d is built
      from f = A/C alone, in the convention Base/PencilRecurrence.lean fixes:
      [t^j]h = (-1)^{j+1} d_j with d_j = (-1)^j [t^j]f, i.e. h = 1 - f.

  (3) The object is the appendix's D_{n,k}.  AndreiefRep.det_staircase_eq_andreief
      writes det[B_{n-i+j}] with B the TAYLOR coefficients of the symbol
      F_p = C/H_p, which do depend on p.  Checked numerically that the two
      determinants agree at several parameters, ranks and orders -- so the
      polynomial object of (1) is the analytic object of the appendix, which is
      what analyticAt_toeplitzMinor_of_coeff's hypothesis hB expresses.

  (4) The factorization p^k | D_{n,k} for n >= k (staircaseMinor_eq_pow_mul), as a
      cross-check that the polynomial produced here is the tree's.

The pencil is the polynomial one of eq:Hp, H_p = (1-p)C + pA with

    C(t) = (1+t/7)(1+t/5)(1+t/11),  A(t) = (1-t/3)(1-t/2)(1-t/13),

the same pencil the other verify_lean_* scripts use.  Series work is exact
sympy; the comparison of (3) is mpmath at 40 digits.
"""

import mpmath as mp
import sympy as sp

mp.mp.dps = 40

C_INV = [7, 5, 11]
A_INV = [3, 2, 13]

t, p = sp.symbols("t p")
Csym = sp.expand(sp.prod([(1 + t / sp.Integer(c)) for c in C_INV]))
Asym = sp.expand(sp.prod([(1 - t / sp.Integer(a)) for a in A_INV]))
Hsym = sp.expand((1 - p) * Csym + p * Asym)

MAXM = 12  # series truncation order in t


def series_coeffs(expr, order):
    """Taylor coefficients [t^0..t^order] of a rational expression in t."""
    ser = sp.series(expr, t, 0, order + 1).removeO()
    poly = sp.Poly(sp.expand(ser), t)
    return [sp.simplify(poly.coeff_monomial(t ** m)) for m in range(order + 1)]


# ---------------------------------------------------------------------------
# (2) The coefficient sequence d is parameter-free
# ---------------------------------------------------------------------------

# f = A/C is the symbol of eq:fAC; it does not involve p at all.
fser = series_coeffs(Asym / Csym, MAXM)
assert all(sp.simplify(c.diff(p)) == 0 for c in fser), (
    "the symbol coefficients must not depend on the pencil parameter; if they "
    "did, D_{n,k} would not be polynomial in p and the Lean route would fail"
)
assert sp.simplify(fser[0] - 1) == 0, "eq:fAC normalizes f(0) = 1"

# Base/PencilRecurrence.lean's convention: d_j = (-1)^j [t^j] f, so that
# [t^j] h = (-1)^{j+1} d_j equals -[t^j] f for j >= 1, i.e. h = 1 - f.
dseq = [sp.simplify((-1) ** j * fser[j]) for j in range(MAXM + 1)]
hcoeff = [sp.Integer(0)] + [sp.simplify((-1) ** (j + 1) * dseq[j]) for j in range(1, MAXM + 1)]
hdirect = [sp.Integer(0)] + [sp.simplify(-fser[j]) for j in range(1, MAXM + 1)]
assert all(sp.simplify(hcoeff[j] - hdirect[j]) == 0 for j in range(MAXM + 1)), (
    "the d-convention of Base/PencilRecurrence.lean does not reproduce h = 1 - f"
)


# ---------------------------------------------------------------------------
# (1) D_{n,k}(p) is exactly a polynomial in p, of the predicted degree
# ---------------------------------------------------------------------------

def h_poly_trunc(order):
    return sum(hcoeff[j] * t ** j for j in range(order + 1))


def pencil_inv_coeffs(order):
    """[t^m] (1 - p h)^{-1} for m = 0..order, as polynomials in p."""
    hp = h_poly_trunc(order)
    out = []
    # geometric series: sum_{l=0}^{order} p^l h^l, truncated in t
    acc = [sp.Integer(1)] + [sp.Integer(0)] * order  # h^0
    total = [sp.Integer(0)] * (order + 1)
    cur = acc
    for l in range(order + 1):
        for m in range(order + 1):
            total[m] += p ** l * cur[m]
        # cur <- cur * h, truncated
        nxt = [sp.Integer(0)] * (order + 1)
        for m in range(order + 1):
            if cur[m] == 0:
                continue
            for j in range(1, order + 1 - m):
                nxt[m + j] += cur[m] * hcoeff[j]
        cur = nxt
    for m in range(order + 1):
        out.append(sp.expand(total[m]))
    return out


PINV = pencil_inv_coeffs(MAXM)

# cross-check the geometric expansion against direct series division of C/H_p
FSER = series_coeffs(Csym / Hsym, MAXM)
for m in range(MAXM + 1):
    assert sp.simplify(sp.expand(PINV[m] - FSER[m])) == 0, (
        f"pencilInv coefficient {m} disagrees with the Taylor coefficient of C/H_p"
    )

# each coefficient is a polynomial in p of degree <= m
for m in range(MAXM + 1):
    pol = sp.Poly(PINV[m], p)
    assert pol.total_degree() <= m, (
        f"[t^{m}](1-p h)^{{-1}} has p-degree {pol.total_degree()} > {m}"
    )


def staircase_minor_sym(k, n):
    """det[ B_{n-i+j}(p) ] with the B_m = 0 convention for m < 0, i,j zero-based."""
    M = sp.zeros(k, k)
    for i in range(k):
        for j in range(k):
            idx = n + j - i
            M[i, j] = sp.Integer(0) if idx < 0 else PINV[idx]
    return sp.expand(M.det())


# The symbol f = A/C is RATIONAL with a = b = 3, so the hook criterion makes
# Delta_{n,k} = 0 for k > 3: beyond that rank the minor vanishes identically and
# carries no order statement.  The cases below stay at the ranks it does not.
CASES = [(1, 1), (1, 3), (2, 2), (2, 4), (3, 3), (3, 5)]
RATIONAL_RANK = 3

for k, n in CASES:
    assert n + k - 1 <= MAXM, "raise MAXM for this case"
    D = staircase_minor_sym(k, n)
    pol = sp.Poly(D, p)  # raises if D is not a polynomial in p
    # every entry has p-degree <= n+k-1, so the determinant has degree <= k(n+k-1)
    assert pol.total_degree() <= k * (n + k - 1), (
        f"D_{{{n},{k}}} has p-degree {pol.total_degree()}, above the entrywise bound"
    )
    assert sp.simplify(D.diff(t) if D.has(t) else sp.Integer(0)) == 0, (
        "the minor must not retain a t-dependence"
    )


# ---------------------------------------------------------------------------
# (4) p^k divides D_{n,k} for n >= k
# ---------------------------------------------------------------------------

for k, n in CASES:
    if n < k:
        continue
    D = staircase_minor_sym(k, n)
    pol = sp.Poly(D, p)
    assert not pol.is_zero, f"D_{{{n},{k}}} should not vanish below the rational rank"
    quot, rem = sp.div(pol, sp.Poly(p ** k, p))
    assert rem.is_zero, (
        f"p^{k} does not divide D_{{{n},{k}}}; staircaseMinor_eq_pow_mul would be false"
    )
    # the order is exactly k -- which prop:degree-parity-new conditions on
    # Delta_{k,n} != 0, and below the rational rank that holds
    assert sp.simplify(quot.as_expr().subs(p, 0)) != 0, (
        f"the order of D_{{{n},{k}}} at p = 0 exceeds {k}"
    )
    # deg D_{n,k} <= n, i.e. deg P_{n,k} <= n-k of natDegree_staircaseReduced_le
    assert pol.total_degree() <= n, (
        f"deg D_{{{n},{k}}} = {pol.total_degree()} exceeds n = {n}"
    )

# Above the rational rank the minor vanishes identically -- the vanishing half of
# the hook criterion, and the reason the order statement is conditional.
for k, n in ((RATIONAL_RANK + 1, RATIONAL_RANK + 1), (RATIONAL_RANK + 1, RATIONAL_RANK + 3),
             (RATIONAL_RANK + 2, RATIONAL_RANK + 2)):
    if n + k - 1 > MAXM:
        continue
    assert sp.Poly(staircase_minor_sym(k, n), p).is_zero, (
        f"a rational symbol of rank {RATIONAL_RANK} should give D_{{{n},{k}}} = 0"
    )


# ---------------------------------------------------------------------------
# (3) The polynomial object is the appendix's D_{n,k}
# ---------------------------------------------------------------------------

# Numerically: build the Toeplitz determinant from the TAYLOR coefficients of
# F_p = C/H_p at a concrete p, and compare with the polynomial evaluated there.
def taylor_symbol_mp(pv, order):
    """[t^m] C/H_p for m = 0..order, by series division with mpmath."""
    def asc(inv, sign):
        co = [mp.mpf(1)]
        for c in inv:
            nxt = [mp.mpf(0)] * (len(co) + 1)
            for i, a in enumerate(co):
                nxt[i] += a
                nxt[i + 1] += a * sign / c
            co = nxt
        return co

    Cc, Ac = asc(C_INV, 1), asc(A_INV, -1)
    L = max(len(Cc), len(Ac))
    Cc += [mp.mpf(0)] * (L - len(Cc))
    Ac += [mp.mpf(0)] * (L - len(Ac))
    Hc = [(1 - pv) * Cc[i] + pv * Ac[i] for i in range(L)]
    assert abs(Hc[0] - 1) < mp.mpf(10) ** (-30), "H_p(0) must be 1"
    out = []
    for m in range(order + 1):
        num = Cc[m] if m < L else mp.mpf(0)
        for j in range(1, m + 1):
            hj = Hc[j] if j < L else mp.mpf(0)
            num -= hj * out[m - j]
        out.append(num / Hc[0])
    return out


def _mp_of(expr):
    """Exact sympy value to an mpmath number at the working precision."""
    return mp.mpf(str(sp.N(expr, mp.mp.dps + 10)))


for pv_q in (sp.Rational(2, 5), sp.Rational(3, 4), sp.Rational(-1, 3)):
    pv = _mp_of(pv_q)
    B = taylor_symbol_mp(pv, MAXM)
    for k, n in CASES:
        M = mp.matrix(k, k)
        for i in range(k):
            for j in range(k):
                idx = n + j - i
                M[i, j] = mp.mpf(0) if idx < 0 else B[idx]
        num = mp.det(M)
        sym = _mp_of(staircase_minor_sym(k, n).subs(p, pv_q))
        assert abs(num - sym) < mp.mpf(10) ** (-25) * max(abs(sym), mp.mpf(1)), (
            f"at p = {pv_q}, k = {k}, n = {n}: the Taylor-coefficient Toeplitz "
            f"determinant {num} disagrees with the polynomial {sym}; the object "
            "identification behind analyticAt_toeplitzMinor_of_coeff would fail"
        )

print("verify_lean_minor_holomorphy.py: PASS")
