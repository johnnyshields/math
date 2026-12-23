"""Leading coefficient of the pencil H_p on the rational strata (Section 2, subsec:prelim-geometry).

The paragraph closing \\ref{subsec:prelim-geometry} asserts that for rational D the ordered
zero moduli of H_p are continuous on (0,1), on the ground that the leading coefficient of H_p
is affine in p and the degree falls at one parameter at most.  This script settles every
arithmetic half of that assertion, and locates the drop parameter, for rational symbols

    A(t) = prod_i (1 - alpha_i t),   C(t) = prod_j (1 + beta_j t),   H_p = (1-p) C + p A,

with alpha_i, beta_j > 0 rational, a = #alpha, b = #beta, R = max(a, b).  Write
A_R = [t^R] A, C_R = [t^R] C, A_* = prod alpha_i, B_* = prod beta_j.

(1) AFFINE.  ell(p) := [t^R] H_p = (1-p) C_R + p A_R, degree at most one in p, so it vanishes
    at one parameter at most.  Checked as an exact polynomial identity.

(2) WHERE THE DROP SITS.  ell has a zero in the OPEN interval (0,1) exactly when a = b = R
    with R odd, and then that zero is

        p_dag = B_* / (A_* + B_*) = p_* ,

    the terminal collapse point of \\S\\ref{subsec:mobius-family}.  When a > b the zero is
    p = 0; when b > a it is p = 1; when a = b = R with R even, A_R = A_* > 0 and C_R = B_* > 0
    are both positive, so ell > 0 on the whole of [0,1] and there is no drop at all.
    So a drop parameter INSIDE (0,1) does occur, and the claim carrying the paragraph cannot
    be that it does not.

(3) THE DROP IS BY EXACTLY ONE.  At p_dag the degree is R-1, not less: a fall by two needs
    C_R A_{R-1} - C_{R-1} A_R = 0, and that determinant equals

        (-1)^{R-1} [ e_R(beta) e_{R-1}(alpha) + e_{R-1}(beta) e_R(alpha) ],

    a sum of positive terms when a = b = R.  Both the identity and the nonvanishing are
    checked exactly.  In the only sub-case that reaches (0,1), R odd, there is a cheaper
    route in the parameters the paper already carries: (A_* + B_*) H_{p_*} = A_* C + B_* A and

        [t^{R-1}] (A_* + B_*) H_{p_*} = A_* B_* ( sum_i 1/alpha_i + sum_j 1/beta_j ) > 0.

(4) THE PACKET SURVIVES.  For odd k < R the first k+1 zero moduli are the content.  If R is
    odd then k <= R-2, so R-1 >= k+1 finite zeros remain at p_dag; if R is even then k = R-1
    is possible but there is no drop inside (0,1) at all, by (2).  Both branches are swept.

(5) WHAT IS CONTINUOUS AND WHAT IS NOT.  Across p_dag the k+1 modulus-smallest zeros converge
    to the zeros of the reduced polynomial, while exactly one zero escapes to infinity: the
    product of all root moduli is |H_p(0) / ell(p)| = 1/|ell(p)| -> infinity.  So the first
    k+1 ordered moduli are continuous at p_dag and the LAST one is not -- the assertion has to
    be read on the modulus-minimal packet, not on the full ordered list.

(6) THE ONE-LINE ROUTE, which is what the paper states.  None of (2)-(3) is needed.  Since

        [t^m] H_z = (1-z) e_m(beta) + z (-1)^m e_m(alpha),

    and k+1 is EVEN for odd k, the alternating sign disappears at m = k+1, leaving a positive
    combination of two nonnegative numbers that are not both zero because max(a,b) = R > k.
    So [t^{k+1}] H_z > 0 and deg H_z >= k+1 at every z in (0,1), with no case split, no drop
    parameter to locate and no determinant.

The band-center instance on the Moebius slice -- the a = b = 3 witness whose drop sits at
p = 1/2, inside its band, with the minimal pair surviving -- is `check_thm91_slice_scope.py`
part A' and is not repeated here.
"""

import sympy as sp
from mpmath import mp, mpf, polyroots

mp.dps = 50

t, p = sp.symbols("t p")


def symbol_polys(alpha, beta):
    """A, C as sympy Polys in t for the rational symbol with these parameters."""
    A = sp.Poly(sp.prod([1 - a * t for a in alpha]), t) if alpha else sp.Poly(1, t)
    C = sp.Poly(sp.prod([1 + b * t for b in beta]), t) if beta else sp.Poly(1, t)
    return A, C


def coeff(P, m):
    """[t^m] P, exact."""
    return sp.expand(P.as_expr().expand().coeff(t, m))


def pencil(alpha, beta):
    A, C = symbol_polys(alpha, beta)
    H = sp.Poly(sp.expand((1 - p) * C.as_expr() + p * A.as_expr()), t)
    return A, C, H


def ell_of(alpha, beta):
    """The leading coefficient ell(p) = [t^R] H_p, as an exact expression in p."""
    a, b = len(alpha), len(beta)
    R = max(a, b)
    A, C, H = pencil(alpha, beta)
    return R, sp.expand(H.as_expr().coeff(t, R)), coeff(A, R), coeff(C, R)


# ---------------------------------------------------------------------------
# The sample family.  Every symbol is normalized to the slice eq:normalized-slice,
# sum alpha + sum beta = 1, so it is a legitimate point of the paper's parameter space.
# ---------------------------------------------------------------------------
Q = sp.Rational
SYMBOLS = [
    # (name, alpha, beta)
    ("a=b=1  (Moebius, R=1 odd)", [Q(1, 2)], [Q(1, 2)]),
    ("a=b=1  asymmetric", [Q(3, 5)], [Q(2, 5)]),
    ("a=b=3  R odd", [Q(3, 10), Q(1, 10), Q(1, 10)], [Q(1, 4), Q(3, 20), Q(1, 10)]),
    ("a=b=3  R odd, equal packets", [Q(1, 4), Q(1, 8), Q(1, 8)], [Q(1, 4), Q(1, 8), Q(1, 8)]),
    ("a=b=5  R odd", [Q(1, 5), Q(1, 10), Q(1, 20), Q(1, 20), Q(1, 20)],
     [Q(1, 4), Q(1, 8), Q(1, 16), Q(1, 16), Q(1, 20)]),
    ("a=b=2  R even", [Q(3, 10), Q(1, 5)], [Q(1, 4), Q(1, 4)]),
    ("a=b=4  R even", [Q(1, 5), Q(1, 10), Q(1, 10), Q(1, 10)],
     [Q(1, 5), Q(1, 8), Q(1, 8), Q(1, 20)]),
    ("a=b=6  R even", [Q(1, 6), Q(1, 8), Q(1, 12), Q(1, 24), Q(1, 24), Q(1, 24)],
     [Q(1, 4), Q(1, 12), Q(1, 24), Q(1, 24), Q(1, 24), Q(1, 24)]),
    ("a=3 > b=2", [Q(1, 4), Q(1, 8), Q(1, 8)], [Q(1, 4), Q(1, 4)]),
    ("a=2 < b=4", [Q(1, 4), Q(1, 4)], [Q(1, 5), Q(1, 10), Q(1, 10), Q(1, 10)]),
    ("a=1 < b=3", [Q(2, 5)], [Q(1, 5), Q(1, 5), Q(1, 5)]),
    ("a=5 > b=1", [Q(1, 5), Q(1, 10), Q(1, 10), Q(1, 20), Q(1, 20)], [Q(1, 2)]),
]

print("=" * 78)
print("(1)-(3)  ell(p) affine, its zero located, and the size of the degree drop")
print("=" * 78)
print()

drops_inside = []

for name, alpha, beta in SYMBOLS:
    a, b = len(alpha), len(beta)
    R, ell, A_R, C_R = ell_of(alpha, beta)
    assert sum(alpha) + sum(beta) == 1, ("off slice", name)

    # (1) affine, and equal to (1-p) C_R + p A_R.
    assert sp.Poly(ell, p).degree() <= 1, ("ell not affine", name, ell)
    assert sp.simplify(ell - ((1 - p) * C_R + p * A_R)) == 0, ("ell formula", name)

    A_star = sp.prod(alpha)
    B_star = sp.prod(beta)
    assert A_R == (-1) ** a * A_star if a == R else A_R == 0, ("A_R", name)
    assert C_R == B_star if b == R else C_R == 0, ("C_R", name)

    # (2) the zero of ell.
    roots = sp.solve(sp.Eq(ell, 0), p)
    assert len(roots) <= 1, ("more than one drop parameter", name, roots)
    if roots:
        pdag = sp.expand(roots[0])
    else:
        pdag = None
        # ell has no zero at all: check it is bounded away from 0 on [0,1].
        assert C_R > 0 and A_R > 0, ("no-zero case needs both ends positive", name)

    inside = pdag is not None and sp.Rational(0) < pdag < sp.Rational(1)

    # the closed-form predictions of the paragraph
    if a > b:
        assert pdag == 0, ("a>b should drop at p=0", name, pdag)
    elif b > a:
        assert pdag == 1, ("b>a should drop at p=1", name, pdag)
    else:  # a == b == R
        pred = sp.expand(B_star / (B_star - (-1) ** R * A_star)) if B_star != (-1) ** R * A_star else None
        if R % 2 == 1:
            assert pdag is not None and sp.simplify(pdag - B_star / (A_star + B_star)) == 0, \
                ("R odd closed form", name, pdag)
            assert inside, ("R odd drop must be inside (0,1)", name, pdag)
        else:
            # A_R = A_* > 0 and C_R = B_* > 0, so ell > 0 on [0,1].
            assert A_R > 0 and C_R > 0, ("R even signs", name)
            assert not inside, ("R even drop must not be inside (0,1)", name, pdag)
        if pred is not None and pdag is not None:
            assert sp.simplify(pdag - pred) == 0, ("closed form", name, pdag, pred)

    # (3) at a drop the degree falls by exactly one -- but only on the a = b = R branch.
    # When a != b the drop parameter is an endpoint, H_0 = C and H_1 = A, and the degree
    # falls all the way to min(a, b); that is outside (0,1) and so outside the claim.
    if pdag is not None:
        A, C, H = pencil(alpha, beta)
        Hd = sp.Poly(sp.expand(H.as_expr().subs(p, pdag)), t)
        if a == b == R:
            assert Hd.degree() == R - 1, ("degree does not fall by exactly one", name, Hd.degree())
        else:
            assert pdag in (0, 1), ("a != b drop should be an endpoint", name, pdag)
            assert Hd.degree() == min(a, b), ("endpoint degree", name, Hd.degree())
        A_Rm1, C_Rm1 = coeff(A, R - 1), coeff(C, R - 1)
        det = sp.expand(C_R * A_Rm1 - C_Rm1 * A_R)
        if a == b == R:
            eR_a, eRm1_a = sp.prod(alpha), sum(sp.prod(alpha) / x for x in alpha)
            eR_b, eRm1_b = sp.prod(beta), sum(sp.prod(beta) / x for x in beta)
            rhs = (-1) ** (R - 1) * (eR_b * eRm1_a + eRm1_b * eR_a)
            assert sp.simplify(det - rhs) == 0, ("determinant identity", name, det, rhs)
            assert det != 0, ("determinant vanishes", name)

            # The cheaper route, in the only sub-case that matters: R odd, where the drop
            # sits at p_* = B_*/(A_* + B_*).  There (A_* + B_*) H_{p_*} = A_* C + B_* A and
            #     [t^{R-1}] = A_* B_* ( sum_i 1/alpha_i + sum_j 1/beta_j ) > 0,
            # a single positive quantity in the symbol parameters already fixed by the paper.
            if R % 2 == 1:
                assert sp.simplify(pdag - B_star / (A_star + B_star)) == 0, ("p_*", name)
                scaled = sp.Poly(sp.expand(A_star * C.as_expr() + B_star * A.as_expr()), t)
                assert sp.simplify(scaled.as_expr() - (A_star + B_star) * Hd.as_expr()) == 0, \
                    ("scaled pencil", name)
                lhs = coeff(scaled, R - 1)
                rhs2 = A_star * B_star * (sum(1 / x for x in alpha) + sum(1 / y for y in beta))
                assert sp.simplify(lhs - rhs2) == 0, ("[t^{R-1}] identity", name, lhs, rhs2)
                assert lhs > 0, ("[t^{R-1}] not positive", name, lhs)

    if inside:
        drops_inside.append((name, a, b, R, pdag))

    print(f"{name:32s} a={a} b={b} R={R}  ell(p)={sp.expand(ell)}")
    print(f"{'':32s} drop parameter = {pdag}   inside (0,1): {inside}")

print()
print("Drop parameters strictly inside (0,1):")
for name, a, b, R, pdag in drops_inside:
    print(f"  {name:32s} p_dag = {pdag} = {float(pdag):.6f}   (a=b=R={R}, R odd)")
assert all(a == b and R % 2 == 1 for _, a, b, R, _ in drops_inside), \
    "a drop inside (0,1) off the a=b=R-odd branch"
assert drops_inside, "the family should contain at least one drop inside (0,1)"

print()
print("=" * 78)
print("(4)  the modulus-minimal packet survives every drop inside (0,1)")
print("=" * 78)
print()

for name, alpha, beta in SYMBOLS:
    a, b = len(alpha), len(beta)
    R = max(a, b)
    _, ell, _, _ = ell_of(alpha, beta)
    roots = sp.solve(sp.Eq(ell, 0), p)
    pdag = sp.expand(roots[0]) if roots else None
    inside = pdag is not None and sp.Rational(0) < pdag < sp.Rational(1)
    for k in range(1, R, 2):          # odd k < R
        if inside:
            # R odd on this branch, so k <= R-2 and R-1 >= k+1 finite zeros remain.
            assert R % 2 == 1, ("drop inside with R even", name)
            assert k <= R - 2, ("odd k < R odd should give k <= R-2", name, k, R)
            assert R - 1 >= k + 1, ("packet lost at the drop", name, k, R)
        else:
            # deg H_p = R >= k+1 at every p in (0,1).
            assert R >= k + 1, ("packet lost off any drop", name, k, R)
    print(f"{name:32s} odd k < R: {list(range(1, R, 2))}   drop inside: {inside}  packet safe")

print()
print("=" * 78)
print("(5)  across a drop inside (0,1): first k+1 moduli converge, the last escapes")
print("=" * 78)
print()


def root_moduli(alpha, beta, pval):
    A, C, H = pencil(alpha, beta)
    Hp = sp.Poly(sp.expand(H.as_expr().subs(p, sp.expand(pval))), t)
    cs = [mpf(sp.Rational(c)) for c in Hp.all_coeffs()]
    if len(cs) <= 1:
        return []
    rs = polyroots(cs, maxsteps=400, extraprec=400)
    return sorted(abs(r) for r in rs)


name, alpha, beta = SYMBOLS[4]        # a=b=5, R odd
R = 5
_, ell, _, _ = ell_of(alpha, beta)
pdag = sp.expand(sp.solve(sp.Eq(ell, 0), p)[0])
base = root_moduli(alpha, beta, pdag)
print(f"{name}:  p_dag = {pdag} = {float(pdag):.10f}")
print(f"  moduli at p_dag ({len(base)} of them): " + ", ".join(f"{float(x):.6f}" for x in base))
assert len(base) == R - 1

for k in (1, 3):
    print(f"  k = {k}:")
    prev_gap = None
    for e in (Q(1, 100), Q(1, 1000), Q(1, 10000), Q(1, 100000)):
        for sgn in (1, -1):
            pv = pdag + sgn * e
            ms = root_moduli(alpha, beta, pv)
            assert len(ms) == R, (name, pv, len(ms))
            gap = max(abs(ms[i] - base[i]) for i in range(k + 1))
            escape = ms[-1]
            # product of all root moduli is 1/|ell(p)|
            prod = mpf(1)
            for x in ms:
                prod *= x
            ellv = abs(mpf(sp.Rational(sp.expand(ell.subs(p, pv)))))
            assert abs(prod - 1 / ellv) < mpf(10) ** (-20) * (1 / ellv), ("product identity", pv)
            print(f"    p = p_dag {'+' if sgn > 0 else '-'} {e}:  "
                  f"max|Delta first {k+1} moduli| = {float(gap):.3e}   "
                  f"largest modulus = {float(escape):.6e}")
            assert escape > 1 / mpf(sp.Rational(e)) / 1000, ("no escape", pv)
        # the first k+1 moduli converge as e -> 0
        gap_now = max(
            max(abs(root_moduli(alpha, beta, pdag + s * e)[i] - base[i]) for i in range(k + 1))
            for s in (1, -1)
        )
        if prev_gap is not None:
            assert gap_now < prev_gap, ("first k+1 moduli not converging", e)
        prev_gap = gap_now
    assert prev_gap < mpf("1e-4"), ("convergence too weak", prev_gap)

# and the LAST modulus is genuinely discontinuous there
ms_near = root_moduli(alpha, beta, pdag + Q(1, 100000))
assert ms_near[-1] > 1000 * base[-1], "the escaping root should dwarf the reduced packet"
print()
print(f"  largest modulus at p_dag + 1e-5 is {float(ms_near[-1]):.3e} against "
      f"{float(base[-1]):.6f} at p_dag:")
print("  the FULL ordered-moduli list is discontinuous at p_dag; the modulus-minimal")
print("  packet is not.  The paragraph's claim holds on the packet, not on the full list.")

print()
print("=" * 78)
print("(6)  the one-line route: [t^{k+1}] H_z > 0 on (0,1) for every odd k < R")
print("=" * 78)
print()
print("None of (2)-(3) is needed to get k+1 finite zeros.  Since")
print("    [t^m] H_z = (1-z) e_m(beta) + z (-1)^m e_m(alpha),")
print("and k+1 is EVEN for odd k, the sign alternation disappears at m = k+1:")
print("    [t^{k+1}] H_z = (1-z) e_{k+1}(beta) + z e_{k+1}(alpha),")
print("a positive combination of two nonnegative numbers, not both zero because")
print("max(a,b) = R >= k+1.  So deg H_z >= k+1 at every z in (0,1), with no case split, no")
print("drop parameter to locate and no determinant.")
print()


def esym(xs, m):
    """e_m of the multiset xs, exact."""
    if m == 0:
        return sp.Integer(1)
    if m > len(xs):
        return sp.Integer(0)
    tot = sp.Integer(0)
    n = len(xs)
    for mask in range(1 << n):
        if bin(mask).count("1") == m:
            pr = sp.Integer(1)
            for i in range(n):
                if mask >> i & 1:
                    pr *= xs[i]
            tot += pr
    return sp.expand(tot)


for name, alpha, beta in SYMBOLS:
    a, b = len(alpha), len(beta)
    R = max(a, b)
    A, C, H = pencil(alpha, beta)
    for m in range(0, R + 1):
        cm = sp.expand(H.as_expr().coeff(t, m))
        pred = (1 - p) * esym(beta, m) + p * (-1) ** m * esym(alpha, m)
        assert sp.simplify(cm - pred) == 0, ("coefficient formula", name, m, cm, pred)
    ks = list(range(1, R, 2))
    for k in ks:
        m = k + 1
        assert m % 2 == 0
        eA, eB = esym(alpha, m), esym(beta, m)
        assert eA >= 0 and eB >= 0, (name, m)
        assert eA > 0 or eB > 0, ("both vanish, but max(a,b) >= k+1", name, k, a, b)
        cm = sp.expand(H.as_expr().coeff(t, m))
        # positive at every rational point of (0,1) we test, and positive as an affine
        # function of z with nonnegative endpoint values not both zero
        assert sp.simplify(cm.subs(p, 0) - eB) == 0 and sp.simplify(cm.subs(p, 1) - eA) == 0
        for zv in (Q(1, 1000), Q(1, 7), Q(1, 2), Q(5, 9), Q(625, 881), Q(6, 7), Q(999, 1000)):
            assert cm.subs(p, zv) > 0, ("[t^{k+1}] not positive", name, k, zv, cm)
        # and hence deg H_z >= k+1 there
        for zv in (Q(1, 1000), Q(1, 2), Q(5, 9), Q(625, 881), Q(999, 1000)):
            Hz = sp.Poly(sp.expand(H.as_expr().subs(p, zv)), t)
            assert Hz.degree() >= k + 1, ("degree below k+1", name, k, zv, Hz.degree())
    print(f"{name:32s} odd k < R: {str(ks):10s} "
          f"[t^(k+1)]H_z > 0 on (0,1) and deg H_z >= k+1: verified")

print()
print("ALL CHECKS PASSED")
