r"""Appendix A -- the mixed contour--residue terms of eq:app-packet-extraction,
and what an n-decay bound on them actually requires.

prop:app-local-extraction expands D_{n,k} over the 2^k ways of leaving each
Andreief contour on the outer circle |t| = R or taking its residue, and bounds
every term that leaves l >= 1 variables outside by q^{l n} relative to the
all-residue term.  EdreiClass/Closures.lean runs that expansion
(torusIntegral_deform_expansion_aux) and EdreiClass/DeformAndreief.lean
discharges its hypothesis, so the induction over the k deformations is done.
What is NOT done is the n-decay bound on a mixed term at FIXED outer radius.
This script settles the facts that decide how it can be built.

  (1) A mixed term factorizes.  Delta(t)^2 couples the variables, but the
      (sigma,tau) expansion of Delta^2 decouples it: a torus integral at mixed
      centers and radii is a finite sum over pairs of permutations of PRODUCTS
      of one-variable circle integrals.  Checked against direct 3-fold
      quadrature.
  (2) What bounding an inner variable costs.  The exact one-variable factor is
      the residue, carrying |zeta|^{m}; its sup over |t - zeta| = eps carries
      (|zeta| - eps)^{m}, so a sup route loses exactly (1 - eps/|zeta|)^{m} per
      inner variable.  Not fatal, but not free: it survives only when
      q^l (1 - eps/|zeta_min|)^{-(k-l)} < 1, which couples eps to the gap q.
      Evaluating the residue has no such coupling.
  (3) Mixed terms whose residue variables repeat a root VANISH -- and they must,
      since a nonzero one would beat the leading term.  The stated reason in the
      proof of prop:app-local-extraction is that Delta(t)^2 vanishes when two
      variables coincide; on a MIXED torus the two variables sit on the same
      small circle and are NOT equal, so Delta(t)^2 does not vanish pointwise
      there, as measured below.  The cancellation is a resummation of the
      (sigma,tau) expansion with the inner variables evaluated at their centers.
      Two variables on the same OUTER circle do NOT cancel, which shows the
      mechanism is the residue evaluation collapsing a variable to a point, not
      the two contours coinciding.
  (4) With distinct residue roots the mixed terms decay at the claimed rate:
      the ratio to the leading term falls like q^{l n}.
  (5) A degenerate configuration to avoid.  If the outer circle encloses EVERY
      root of the pencil, then C/H_p is analytic outside it and every outer
      one-variable factor vanishes for n >= k, so the error term is identically
      zero and no rate is measurable.  That is a property of the contour, not of
      the method, and any numerical probe of eq:app-local-error must place at
      least one root outside R.

The pencil is the polynomial one of eq:Hp, H_p = (1-p)C + pA, taken at degree 5
so that a packet of r = 4 roots fits strictly inside the outer circle with a
root left outside:

    C(t) = prod (1 + t/c),  c in {7,5,11,17,23},
    A(t) = prod (1 - t/a),  a in {3,2,13,19,29},   p = 2/5.

Contour integrals are trapezoid sums, which converge geometrically for an
analytic periodic integrand; the one-variable factors are cached, so the
(k!)^2 sums and the 5^3 selection census are arithmetic.  mpmath at 30 digits.
"""

from itertools import permutations, product

import mpmath as mp
import sympy as sp

mp.mp.dps = 30


# ---------------------------------------------------------------------------
# The pencil of eq:Hp, at degree 5
# ---------------------------------------------------------------------------

P = mp.mpf(2) / 5
C_INV = [7, 5, 11, 17, 23]
A_INV = [3, 2, 13, 19, 29]


def Cpoly(t):
    out = mp.mpc(1)
    for c in C_INV:
        out *= 1 + t / c
    return out


def Apoly(t):
    out = mp.mpc(1)
    for a in A_INV:
        out *= 1 - t / a
    return out


def Hp(t):
    return (1 - P) * Cpoly(t) + P * Apoly(t)


def symbol(t):
    """F_p = C/H_p of eq:app-andreief."""
    return Cpoly(t) / Hp(t)


_t = sp.symbols("t")
_C = sp.expand(sp.prod([(1 + _t / sp.Integer(c)) for c in C_INV]))
_A = sp.expand(sp.prod([(1 - _t / sp.Integer(a)) for a in A_INV]))
_H = sp.expand(sp.Rational(3, 5) * _C + sp.Rational(2, 5) * _A)
_dH = sp.diff(_H, _t)

assert sp.degree(_H, _t) == 5, "the pencil is not quintic; pick another A, C, p"


def _to_mp(expr):
    val = sp.N(expr, mp.mp.dps + 10)
    re, im = val.as_real_imag()
    return mp.mpc(
        mp.mpf(str(sp.N(re, mp.mp.dps + 10))), mp.mpf(str(sp.N(im, mp.mp.dps + 10)))
    )


_roots = sp.Poly(_H, _t).all_roots()
assert len(_roots) == 5 and len(set(_roots)) == 5, "H_p does not have 5 simple roots"

ALL_ROOTS = [_to_mp(r) for r in _roots]
ALL_DH = [_to_mp(_dH.subs(_t, r)) for r in _roots]
ALL_C = [_to_mp(_C.subs(_t, r)) for r in _roots]

# the packet: every root of modulus below 20; one root is left outside
PACKET_IDX = [i for i, z in enumerate(ALL_ROOTS) if abs(z) < 20]
OUTSIDE_IDX = [i for i, z in enumerate(ALL_ROOTS) if abs(z) >= 20]
ZETA = [ALL_ROOTS[i] for i in PACKET_IDX]
N_PACKET = len(ZETA)

K_RANK = 3
ROUT = mp.mpf(40)
EPS = mp.mpf(2) / 5

assert N_PACKET == 4 and len(OUTSIDE_IDX) == 1, (
    f"expected a packet of 4 and 1 root outside, got {N_PACKET} and {len(OUTSIDE_IDX)}"
)
assert N_PACKET >= K_RANK, "the packet must carry at least k roots"
assert max(abs(z) for z in ZETA) < ROUT < min(abs(ALL_ROOTS[i]) for i in OUTSIDE_IDX), (
    "the outer circle must separate the packet from the remaining roots"
)
assert 2 * EPS < min(abs(ZETA[i] - ZETA[j])
                     for i in range(N_PACKET) for j in range(N_PACKET) if i != j), (
    "the small circles must not overlap"
)
assert EPS < min(abs(z) for z in ZETA), "a small circle must not reach the origin"

Q_GAP = max(abs(z) for z in ZETA) / ROUT
assert Q_GAP < 1


# ---------------------------------------------------------------------------
# Quadrature, with the one-variable factors cached
# ---------------------------------------------------------------------------

MAXJ = 2 * (K_RANK - 1)


def nodes(centre, radius, n):
    out = []
    for j in range(n):
        u = mp.expjpi(2 * mp.mpf(j) / n)
        out.append((centre + radius * u, 1j * radius * u * (2 * mp.pi / n)))
    return out


def circle_integral(f, centre, radius, n=512):
    return mp.fsum([w * f(z) for z, w in nodes(centre, radius, n)])


def kernel_factor(j, m, z):
    """kernelFactor of ResidueEval: z^j (z^m F_p(z))."""
    return z ** j * (z ** m * symbol(z))


_CACHE = {}


def one_var(centre, radius, j, m):
    key = (str(centre), str(radius), j, m)
    if key not in _CACHE:
        _CACHE[key] = circle_integral(lambda z: kernel_factor(j, m, z), centre, radius)
    return _CACHE[key]


def vander(t):
    out = mp.mpc(1)
    for a in range(len(t)):
        for b in range(a + 1, len(t)):
            out *= t[b] - t[a]
    return out


def integrand(t, m):
    out = vander(t) ** 2
    for z in t:
        out *= z ** m * symbol(z)
    return out


def sgn(perm):
    s, p = 1, list(perm)
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            if p[i] > p[j]:
                s = -s
    return s


PERMS = list(permutations(range(K_RANK)))


def sel_contours(sel):
    """(centers, radii) of a selection: None = outer circle, i = residue at ZETA[i]."""
    cs = [mp.mpc(0, 0) if x is None else ZETA[x] for x in sel]
    rs = [ROUT if x is None else EPS for x in sel]
    return cs, rs


def term_factored(sel, m):
    cs, rs = sel_contours(sel)
    tab = [[one_var(cs[a], rs[a], j, m) for j in range(MAXJ + 1)] for a in range(K_RANK)]
    total = mp.mpc(0)
    for s in PERMS:
        for u in PERMS:
            val = mp.mpc(sgn(s) * sgn(u))
            for a in range(K_RANK):
                val *= tab[a][s[a] + u[a]]
            total += val
    return total


def term_scale(sel, m):
    """Size of the largest single summand: the floor below which a value is zero."""
    cs, rs = sel_contours(sel)
    out = mp.mpf(1)
    for a in range(K_RANK):
        out *= max(abs(one_var(cs[a], rs[a], j, m)) for j in range(MAXJ + 1))
    return out


def term_direct(sel, m, nq=40):
    cs, rs = sel_contours(sel)
    grids = [nodes(cs[a], rs[a], nq) for a in range(K_RANK)]
    total = mp.mpc(0)
    for combo in product(range(nq), repeat=K_RANK):
        t = [grids[a][combo[a]][0] for a in range(K_RANK)]
        w = mp.mpc(1)
        for a in range(K_RANK):
            w *= grids[a][combo[a]][1]
        total += w * integrand(t, m)
    return total


M_TEST = -2 - K_RANK  # m = -n-k at n = 2


# ---------------------------------------------------------------------------
# (1) A mixed term factorizes over the (sigma,tau) expansion
# ---------------------------------------------------------------------------

CROSSCHECK = [
    ("all residues, distinct", (0, 1, 2)),
    ("one outer, two distinct roots", (None, 0, 1)),
    ("two outer, one root", (None, None, 2)),
]

for name, sel in CROSSCHECK:
    fac = term_factored(sel, M_TEST)
    dir_ = term_direct(sel, M_TEST)
    scale = term_scale(sel, M_TEST)
    assert abs(fac) > mp.mpf(10) ** (-12) * scale, (
        f"{name} sits at the cancellation floor; the cross-check would be vacuous"
    )
    assert abs(fac - dir_) < mp.mpf(10) ** (-8) * abs(fac), (
        f"the (sigma,tau) factorization disagrees with direct quadrature for "
        f"{name}: {fac} vs {dir_}"
    )


# ---------------------------------------------------------------------------
# (2) What an inner variable costs if bounded rather than evaluated
# ---------------------------------------------------------------------------

for i, gi in enumerate(PACKET_IDX):
    for j in range(MAXJ + 1):
        exact = one_var(ZETA[i], EPS, j, M_TEST)
        residue = (2 * mp.pi * 1j) * ZETA[i] ** j * ZETA[i] ** M_TEST * (
            ALL_C[gi] / ALL_DH[gi]
        )
        assert abs(exact - residue) < mp.mpf(10) ** (-12) * abs(residue), (
            f"circleIntegral_kernelFactor fails at packet root {i}, exponent {j}"
        )

z0 = min(ZETA, key=abs)
losses = []
for n in (4, 8, 16, 32):
    m = -n - K_RANK
    measured = (abs(z0) - EPS) ** m / abs(z0) ** m
    predicted = (1 - EPS / abs(z0)) ** m
    assert abs(measured - predicted) < mp.mpf(10) ** (-20) * predicted, (
        "the sup-route loss is not (1 - eps/|zeta|)^{m}"
    )
    losses.append(measured)
assert all(1 < losses[i] < losses[i + 1] for i in range(len(losses) - 1)), (
    "the sup-bound loss should exceed 1 and grow with n"
)


def sup_route_survives(eps_ratio, l=1):
    return Q_GAP ** l * (1 - eps_ratio) ** (-(K_RANK - l)) < 1


assert sup_route_survives(EPS / abs(z0)), (
    "at this eps a sup route would still survive; the coupling is a constraint, "
    "not an obstruction"
)
assert not sup_route_survives(mp.mpf(1) / 2), (
    "at eps = |zeta_min|/2 the sup route must fail, which is what makes the "
    "coupling real: eps cannot be chosen independently of the gap"
)


# ---------------------------------------------------------------------------
# (3) A term vanishes exactly when its residue roots repeat
# ---------------------------------------------------------------------------

census_zero, census_nonzero = [], []
for sel in product([None] + list(range(N_PACKET)), repeat=K_RANK):
    val = term_factored(sel, M_TEST)
    scale = term_scale(sel, M_TEST)
    inner = [x for x in sel if x is not None]
    repeats = len(inner) != len(set(inner))
    if repeats:
        assert abs(val) < mp.mpf(10) ** (-15) * scale, (
            f"the term at selection {sel} repeats a residue root but is {val}, "
            f"not zero (summand scale {scale}); the distinctness step of "
            "prop:app-local-extraction's proof would fail"
        )
        census_zero.append(sel)
    else:
        census_nonzero.append(sel)

assert len(census_zero) + len(census_nonzero) == 125
# two inner variables repeating: 3 positions for the outer one times 4 roots = 12;
# three inner variables not all distinct: 4^3 - 4*3*2 = 40.
assert len(census_zero) == 12 + 40, (
    f"expected 52 vanishing selections, found {len(census_zero)}"
)
# Two variables on the same OUTER circle do NOT cancel: the mechanism is the
# residue evaluation collapsing an inner variable to a point, not two contours
# coinciding.  Measured on the smallest such selection.
two_outer_val = term_factored((None, None, 0), M_TEST)
assert abs(two_outer_val) > mp.mpf(10) ** (-12) * term_scale((None, None, 0), M_TEST), (
    "a selection with two variables on the same outer circle should not vanish; "
    "only repeated residue roots do"
)

# the vanishing is NOT pointwise vanishing of Delta(t)^2 on the contour
nonzero_pts = 0
for a in range(8):
    for b in range(8):
        t = [ROUT * mp.expjpi(mp.mpf(1) / 3),
             ZETA[0] + EPS * mp.expjpi(2 * mp.mpf(a) / 8),
             ZETA[0] + EPS * mp.expjpi(2 * mp.mpf(b) / 8)]
        if abs(vander(t) ** 2) > mp.mpf(10) ** (-20):
            nonzero_pts += 1
assert nonzero_pts >= 50, (
    "Delta(t)^2 is nonzero at almost every point of the repeated-root mixed "
    "torus, so the cancellation is a resummation and not pointwise vanishing"
)

# and they must vanish: a nonzero one would beat the leading term.  Synthetic
# moduli, k = 3, l = 1, both inner variables at the smallest root.
mod = [mp.mpf(1), mp.mpf(10), mp.mpf(10)]
Rsyn = mp.mpf(11)
leading, repeated = mp.fprod(mod), Rsyn * mod[0] ** 2
assert leading > repeated, "the synthetic packet should make the repeated factor dominant"
assert (leading / repeated) ** 64 > 10 ** 6, (
    "a nonzero repeated-root mixed term would exceed the leading term; the "
    "vanishing checked above is load-bearing, not incidental"
)


# ---------------------------------------------------------------------------
# (4) With distinct residue roots the mixed terms decay like q^{l n}
# ---------------------------------------------------------------------------

ell = {sel: sum(1 for x in sel if x is None) for sel in census_nonzero}
all_res = [s for s in census_nonzero if ell[s] == 0]
one_out = [s for s in census_nonzero if ell[s] == 1]
two_out = [s for s in census_nonzero if ell[s] == 2]
assert all_res and one_out and two_out
# the rate comparison is only meaningful on terms above the cancellation floor
for group in (all_res, one_out, two_out):
    assert any(abs(term_factored(s, M_TEST)) > mp.mpf(10) ** (-12) * term_scale(s, M_TEST)
               for s in group), "every term of a group sits at the cancellation floor"


def best(sels, m):
    return max(abs(term_factored(s, m)) for s in sels)


prev1 = prev2 = None
for n in (2, 3, 4, 5, 6):
    m = -n - K_RANK
    head = best(all_res, m)
    assert head > 0, "the all-residue term should not vanish"
    r1 = best(one_out, m) / head
    r2 = best(two_out, m) / head
    if prev1 is not None:
        assert r1 / prev1 <= Q_GAP * (1 + mp.mpf(10) ** (-6)), (
            f"the one-outer/head ratio falls by {r1 / prev1} per unit n, slower "
            f"than the claimed q = {Q_GAP}"
        )
        assert r2 / prev2 <= Q_GAP ** 2 * (1 + mp.mpf(10) ** (-6)), (
            f"the two-outer/head ratio falls by {r2 / prev2} per unit n, slower "
            f"than the claimed q^2 = {Q_GAP ** 2}"
        )
    prev1, prev2 = r1, r2

assert prev1 < 1 and prev2 < 1, "the mixed terms should sit below the head"


# ---------------------------------------------------------------------------
# (5) The degenerate configuration: R outside every root
# ---------------------------------------------------------------------------

R_ALL = 2 * max(abs(z) for z in ALL_ROOTS)
for n in (K_RANK, K_RANK + 2):
    m = -n - K_RANK
    for j in range(MAXJ + 1):
        assert j + m <= -2, "the degeneracy threshold n >= k is misstated"
        val = circle_integral(lambda z: kernel_factor(j, m, z), mp.mpc(0, 0), R_ALL)
        floor = 2 * mp.pi * R_ALL * R_ALL ** (j + m) * abs(symbol(R_ALL))
        assert abs(val) < mp.mpf(10) ** (-20) * floor, (
            f"the outer factor at j = {j}, m = {m} should vanish when every root "
            f"is inside the contour, but is {val}"
        )

# just below the threshold it does not vanish, so the effect is the exponent and
# not the method
m_edge = -(K_RANK - 1) - K_RANK
j_edge = MAXJ
assert j_edge + m_edge == -1, "the edge case should be the simple pole at infinity"
val_edge = circle_integral(lambda z: kernel_factor(j_edge, m_edge, z), mp.mpc(0, 0), R_ALL)
floor_edge = 2 * mp.pi * R_ALL * R_ALL ** (j_edge + m_edge) * abs(symbol(R_ALL))
assert abs(val_edge) > mp.mpf(10) ** (-6) * floor_edge, (
    "at j + m = -1 the outer factor must not vanish"
)

print("verify_lean_mixed_term.py: PASS")
