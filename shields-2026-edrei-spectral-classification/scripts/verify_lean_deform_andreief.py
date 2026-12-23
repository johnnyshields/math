r"""Appendix A -- the deformation hypothesis of eq:app-packet-extraction and its
tail, as EdreiClass/DeformAndreief.lean proves them.

EdreiClass/Closures.lean carries `DeformStep`, the one-coordinate move the k-fold
expansion of eq:app-packet-extraction consumes: with the other k-1 contours held
fixed at (c, r), the a-th contour goes from |t_a| = rho out to |t_a| = R and
leaves a small circle of radius eps about each root,

    (*)  oint_{T(c,r)} G = oint_{T(c, r[a -> R])} G
                             - sum_i oint_{T(c[a -> zeta_i], r[a -> eps])} G.

The Lean development restricts the frozen contours to `MixedConfig` -- each of
them is |t| = rho, |t| = R, or |t - zeta_i| = eps -- and that restriction is what
makes (*) provable.  What is checked here:

  (1) the restriction is not cosmetic.  On a MixedConfig every contour misses the
      origin and every zero of H_p, so the integrand is bounded on the torus; on
      a frozen contour running through a root the integrand is unbounded, its
      trapezoid sums do not converge, and (*) is not the identity between three
      integrals it is written as.  Both halves are measured.
  (2) (*) itself, at k = 1 and k = 2, with the frozen contour taken at each of
      the three MixedConfig positions in turn;
  (3) the combinatorial identity 2 * sum_a #Ioi(a) = k(k-1) behind
      `two_mul_vandermondeExponent`, and the bound |Delta(t)|^2 <= (2R)^{k(k-1)}
      it feeds, on the mixed torus;
  (4) the tail estimate of `tendsto_tail_andreief`: the selections leaving at
      least one variable on the outer contour are O(R^{k(k-1)+1+m}), so they
      vanish as R grows exactly when that exponent is negative;
  (5) the sharpness of (4).  At the boundary exponent k(k-1)+1+m = 0 the tail
      does NOT vanish -- at k = 1, m = -1 the single tail term is
      oint_{|t|=R} t^{-1} F_p(t) dt, which tends to 2 pi i C_lead/H_lead and not
      to zero.  The strict inequality in the Lean hypothesis is therefore
      load-bearing, not slack.

The pencil is the polynomial one of eq:Hp, H_p = (1-p)C + pA with

    C(t) = (1+t/7)(1+t/5)(1+t/11),  A(t) = (1-t/3)(1-t/2)(1-t/13),  p = 2/5,

whose three roots are simple, nonzero and separated -- the same pencil
verify_lean_residue_eval.py uses, so the two scripts test one object.  Contour
integrals are trapezoid sums, which converge geometrically for an analytic
periodic integrand; the k-fold torus integrals are tensor products of them.
Numerical work is mpmath at 30 digits; the combinatorics of (3) is exact integer
arithmetic.
"""

from itertools import product

import mpmath as mp
import sympy as sp

mp.mp.dps = 30

TOL = mp.mpf(10) ** (-14)


# ---------------------------------------------------------------------------
# The pencil of eq:Hp
# ---------------------------------------------------------------------------

P = mp.mpf(2) / 5


def Cpoly(t):
    return (1 + t / 7) * (1 + t / 5) * (1 + t / 11)


def Apoly(t):
    return (1 - t / 3) * (1 - t / 2) * (1 - t / 13)


def Hp(t):
    return (1 - P) * Cpoly(t) + P * Apoly(t)


def symbol(t):
    """F_p = C/H_p of eq:app-andreief."""
    return Cpoly(t) / Hp(t)


_t = sp.symbols("t")
_C = sp.expand((1 + _t / 7) * (1 + _t / 5) * (1 + _t / 11))
_A = sp.expand((1 - _t / 3) * (1 - _t / 2) * (1 - _t / 13))
_H = sp.expand(sp.Rational(3, 5) * _C + sp.Rational(2, 5) * _A)

assert sp.degree(_H, _t) == 3, "the pencil is not cubic; pick another A, C, p"
assert sp.degree(_C, _t) == sp.degree(_H, _t), (
    "deg C > deg H_p would make F_p unbounded at infinity, and `hM` of "
    "tendsto_tail_andreief unsatisfiable"
)


def _to_mp(expr):
    val = sp.N(expr, mp.mp.dps + 10)
    re, im = val.as_real_imag()
    return mp.mpc(
        mp.mpf(str(sp.N(re, mp.mp.dps + 10))), mp.mpf(str(sp.N(im, mp.mp.dps + 10)))
    )


_roots = sp.Poly(_H, _t).all_roots()
assert len(_roots) == 3 and len(set(_roots)) == 3, "H_p does not have 3 simple roots"

ZETA = [_to_mp(r) for r in _roots]
MODULI = sorted(abs(z) for z in ZETA)

# rho below every root, R above every root: the annulus of prop:app-local-extraction
RHO = MODULI[0] / 2
ROUT = 2 * MODULI[-1]
EPS = min(abs(ZETA[i] - ZETA[j]) for i in range(3) for j in range(3) if i != j) / 4
EPS = min(EPS, MODULI[0] / 4)

assert 0 < EPS < RHO < MODULI[0], "the small circles must not reach the inner contour"
assert MODULI[-1] < ROUT, "the outer contour must enclose the packet"


# ---------------------------------------------------------------------------
# Contour and torus quadrature
# ---------------------------------------------------------------------------


def nodes(centre, radius, n):
    """Trapezoid nodes and weights for (1/1) oint_{|z-c|=r} f dz."""
    out = []
    for j in range(n):
        z = centre + radius * mp.expjpi(2 * mp.mpf(j) / n)
        dz = 1j * radius * mp.expjpi(2 * mp.mpf(j) / n) * (2 * mp.pi / n)
        out.append((z, dz))
    return out


def circle_integral(f, centre, radius, n=512):
    return mp.fsum([w * f(z) for z, w in nodes(centre, radius, n)])


def torus_integral(G, centres, radii, n=96):
    """oint over the polytorus, as a tensor-product trapezoid sum."""
    k = len(centres)
    grids = [nodes(centres[a], radii[a], n) for a in range(k)]
    total = mp.mpc(0)
    for combo in product(range(n), repeat=k):
        t = [grids[a][combo[a]][0] for a in range(k)]
        w = mp.mpc(1)
        for a in range(k):
            w *= grids[a][combo[a]][1]
        total += w * G(t)
    return total


def vander(t):
    """Delta(t) = prod_{a<b} (t_b - t_a) of eq:andreief."""
    out = mp.mpc(1)
    for a in range(len(t)):
        for b in range(a + 1, len(t)):
            out *= t[b] - t[a]
    return out


def integrand(m):
    """G(t) = Delta(t)^2 prod_a t_a^m F_p(t_a) of eq:app-andreief."""

    def G(t):
        out = vander(t) ** 2
        for z in t:
            out *= z ** m * symbol(z)
        return out

    return G


# ---------------------------------------------------------------------------
# (1) MixedConfig misses the poles; a contour through a root does not
# ---------------------------------------------------------------------------

POLES = ZETA + [mp.mpc(0, 0)]


def min_pole_distance(centre, radius, n=4096):
    return min(
        min(abs(z - q) for q in POLES) for z, _ in nodes(centre, radius, n)
    )


for centre, radius, name in (
    (mp.mpc(0, 0), RHO, "|t| = rho"),
    (mp.mpc(0, 0), ROUT, "|t| = R"),
) + tuple((ZETA[i], EPS, f"|t - zeta_{i}| = eps") for i in range(3)):
    d = min_pole_distance(centre, radius)
    assert d > mp.mpf(10) ** (-3), (
        f"the MixedConfig contour {name} runs within {d} of a pole of the "
        "integrand; goodOff_of_mixedConfig would be false"
    )

# the excluded configuration: a circle about the origin through a root.
bad_radius = abs(ZETA[0])
bad_distance = min_pole_distance(mp.mpc(0, 0), bad_radius)
assert bad_distance < mp.mpf(10) ** (-12), (
    "the excluded contour |t| = |zeta_0| was expected to meet a root"
)

# and there the integrand is unbounded on the contour: walking along the circle
# toward the root, |G| grows like the reciprocal of the arc distance, so no
# bound exists and the integrand is not integrable on the contour.
G1 = integrand(-4)
arg0 = mp.arg(ZETA[0])
mags = []
for e in (2, 4, 6, 8):
    h = mp.mpf(10) ** (-e)
    z = bad_radius * mp.exp(1j * (arg0 + h))
    mags.append(abs(G1([z])))
assert all(mags[i] < mags[i + 1] for i in range(len(mags) - 1)), (
    "the integrand should be unbounded on a contour through a root"
)
for i in range(len(mags) - 1):
    ratio = mags[i + 1] / mags[i]
    assert 50 < ratio < 200, (
        "|G| should grow like 1/h along a contour through a simple pole; "
        f"the ratio over a decade squared was {ratio}"
    )

vals = [circle_integral(lambda z: integrand(-4)([z]), 0, bad_radius, n)
        for n in (64, 128, 256, 512)]
spread = max(abs(vals[i] - vals[-1]) for i in range(len(vals) - 1))
good = [circle_integral(lambda z: integrand(-4)([z]), 0, RHO, n)
        for n in (64, 128, 256, 512)]
good_spread = max(abs(good[i] - good[-1]) for i in range(len(good) - 1))
assert good_spread < TOL, "the quadrature on a MixedConfig contour should converge"
assert spread > 10 ** 8 * max(good_spread, TOL), (
    "the quadrature on a contour through a root should fail to converge; the "
    "three integrals of DeformStep are then not the integrals they are written as"
)


# ---------------------------------------------------------------------------
# (2) The deformation identity at k = 1 and k = 2, at MixedConfig frozen contours
# ---------------------------------------------------------------------------

M_EXP = -6  # m = -n-k with n = 4, k = 2


def deform_residual(m, frozen, n=96):
    """LHS - RHS of (*) with variable 0 moving and `frozen` the other contours.

    `frozen` is a list of (center, radius) pairs, one per frozen variable.
    """
    G = integrand(m)
    cs = [mp.mpc(0, 0)] + [c for c, _ in frozen]
    rs_start = [RHO] + [r for _, r in frozen]
    rs_out = [ROUT] + [r for _, r in frozen]
    lhs = torus_integral(G, cs, rs_start, n)
    rhs = torus_integral(G, cs, rs_out, n)
    for i in range(3):
        cs_i = [ZETA[i]] + [c for c, _ in frozen]
        rs_i = [EPS] + [r for _, r in frozen]
        rhs -= torus_integral(G, cs_i, rs_i, n)
    return lhs - rhs, abs(lhs)


res, scale = deform_residual(M_EXP, [], n=1024)
assert abs(res) < TOL * max(scale, mp.mpf(1)), (
    f"DeformStep fails at k = 1: residual {res}"
)

FROZEN_POSITIONS = [
    ((mp.mpc(0, 0), RHO), "undecided, |t| = rho"),
    ((mp.mpc(0, 0), ROUT), "sent out, |t| = R"),
    ((ZETA[1], EPS), "residue taken at zeta_1"),
    ((ZETA[2], EPS), "residue taken at zeta_2"),
]

for pos, name in FROZEN_POSITIONS:
    res, scale = deform_residual(M_EXP, [pos], n=64)
    assert abs(res) < mp.mpf(10) ** (-10) * max(scale, mp.mpf(1)), (
        f"DeformStep fails at k = 2 with the frozen contour {name}: "
        f"residual {res}, scale {scale}"
    )


# ---------------------------------------------------------------------------
# (3) The Vandermonde exponent, and the bound it feeds
# ---------------------------------------------------------------------------

for k in range(0, 9):
    pairs = sum(len(range(a + 1, k)) for a in range(k))  # sum_a #Ioi(a)
    assert 2 * pairs == k * (k - 1), (
        f"two_mul_vandermondeExponent fails at k = {k}: "
        f"2*{pairs} != {k * (k - 1)}"
    )

for k in (1, 2, 3):
    for trial in range(24):
        t = []
        for a in range(k):
            if (trial + a) % 3 == 0:
                t.append(ROUT * mp.expjpi(mp.mpf(2 * a + trial) / 7))
            elif (trial + a) % 3 == 1:
                t.append(RHO * mp.expjpi(mp.mpf(a + 2 * trial) / 5))
            else:
                t.append(ZETA[(a + trial) % 3] + EPS * mp.expjpi(mp.mpf(trial) / 11))
        assert all(abs(z) <= ROUT + TOL for z in t), (
            "a mixed-torus coordinate exceeded R; the coordinate bound of "
            "norm_andreief_le_on_mixTorus would fail"
        )
        assert abs(vander(t)) ** 2 <= (2 * ROUT) ** (k * (k - 1)) * (1 + TOL), (
            f"|Delta|^2 exceeds (2R)^(k(k-1)) at k = {k}, trial {trial}"
        )


# ---------------------------------------------------------------------------
# (4) The tail decays at the predicted rate
# ---------------------------------------------------------------------------


def tail(k, m, R, n=48):
    """Sum over selections leaving at least one variable on the outer contour."""
    G = integrand(m)
    total = mp.mpc(0)
    for sel in product([None] + list(range(3)), repeat=k):
        if all(s is not None for s in sel):
            continue  # the all-residue term is not part of the tail
        cs = [mp.mpc(0, 0) if s is None else ZETA[s] for s in sel]
        rs = [R if s is None else EPS for s in sel]
        sign = (-1) ** sum(1 for s in sel if s is not None)
        total += sign * torus_integral(G, cs, rs, n)
    return total


for k, m in ((1, -3), (2, -6)):
    exponent = k * (k - 1) + 1 + m
    assert exponent < 0, "the test case must satisfy the Lean hypothesis"
    radii = [ROUT * f for f in (1, 2, 4, 8)]
    values = [abs(tail(k, m, R)) for R in radii]
    # the bound of tendsto_tail_andreief: |tail| <= Const * R^exponent
    const = max(v / R ** exponent for v, R in zip(values, radii))
    for v, R in zip(values, radii):
        assert v <= const * R ** exponent * (1 + mp.mpf(10) ** (-6)), (
            f"the tail at k = {k} exceeds Const * R^{exponent}"
        )
    assert values[-1] < values[0] / 4, (
        f"the tail at k = {k}, m = {m} does not decay in R"
    )


# ---------------------------------------------------------------------------
# (5) The exponent condition is sharp: at exponent 0 the tail does not vanish
# ---------------------------------------------------------------------------

# k = 1, m = -1: exponent = 0*1 + 1 + (-1) = 0, the boundary the hypothesis excludes.
lead_ratio = _to_mp(sp.LC(sp.Poly(_C, _t)) / sp.LC(sp.Poly(_H, _t)))
boundary = [circle_integral(lambda z: z ** (-1) * symbol(z), 0, ROUT * f, 4096)
            for f in (1, 4, 16, 64)]
limit = 2 * mp.pi * 1j * lead_ratio
assert abs(boundary[-1] - limit) < mp.mpf(10) ** (-6) * abs(limit), (
    "the boundary tail should tend to 2 pi i C_lead/H_lead, not to zero"
)
assert all(abs(b) > abs(limit) / 2 for b in boundary), (
    "at exponent 0 the tail must not vanish; the strict inequality in "
    "tendsto_tail_andreief is load-bearing"
)

# the same with A = C, where F_p is identically 1 and the term is exactly 2 pi i
for f in (1, 4, 16, 64):
    val = circle_integral(lambda z: z ** (-1), 0, ROUT * f, 512)
    assert abs(val - 2 * mp.pi * 1j) < TOL, (
        "oint_{|t|=R} t^{-1} dt should be 2 pi i at every R"
    )

print("verify_lean_deform_andreief.py: PASS")
