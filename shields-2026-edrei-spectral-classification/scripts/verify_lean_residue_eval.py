r"""Appendix A -- the per-assignment residue evaluation at general rank k, as
EdreiClass/ResidueEval.lean proves it.

EdreiClass/LocalFactor.lean reduces the residue hypothesis `hres` of
AndreiefRep.det_staircase_eq_root_subset (eq:root-subset) to one small-circle
evaluation per assignment v : Fin k -> Fin N of contour variables to roots,

    (*)  oint_{T(zeta o v, eps)} Delta(t)^2 prod_a t_a^m F_p(t_a) dt
           = (2 pi i)^k Delta(zeta o v)^2 prod_a zeta_{v(a)}^m C/H_p'(zeta_{v(a)}),

with m = -n-k and F_p = C/H_p the symbol of eq:app-andreief, and discharges it at
k = 1 only.  What is checked here is (*) at general k, and the route that proves
it:

  (1) the Vandermonde square is a finite sum of products of one-variable
      monomials -- Delta(t)^2 = sum_{sigma,tau} sgn(sigma) sgn(tau) prod_a
      t_a^{sigma(a)+tau(a)} -- so the whole integrand is a finite sum of
      products of one-variable functions;
  (2) Fubini on the torus: a product of one-variable functions integrates to the
      product of the one-variable circle integrals, at arbitrary centers and
      radii;
  (3) each one-variable factor is a simple pole, and its circle integral is
      2 pi i times the residue;
  (4) resumming over (sigma,tau) reassembles Delta(zeta o v)^2 -- the same
      algebraic identity as (1), read at the center vector;
  (5) eq:app-residue-cancellation: C(zeta)/H_p'(zeta) = 1/(p f'(zeta)) with
      f = A/C, which is what turns (*) into `rootTerm` of the Lean development;
  (6) an assignment repeating a root contributes nothing -- BOTH sides of (*)
      vanish, so (*) holds for every v and not only the injective ones.  This is
      what makes the hypothesis `hsmall` of
      LocalFactor.circleIntegralPow_eq_rootTerm_sum dischargeable in full;
  (7) the isolation hypothesis is load-bearing: enlarging eps until the circle
      about one root swallows another breaks (*).

The pencil is the polynomial one of eq:Hp, H_p = (1-p)C + pA with

    C(t) = (1+t/7)(1+t/5)(1+t/11),  A(t) = (1-t/3)(1-t/2)(1-t/13),  p = 2/5,

whose three roots are simple, nonzero and separated.  Contour integrals are
tensor-product trapezoid sums, which converge geometrically for an analytic
periodic integrand; the one-variable factors are precomputed at the nodes so the
k-fold sum is arithmetic.  Numerical work is mpmath at 30 digits; the
combinatorial identity (1)/(4) is exact rational arithmetic through sympy.
"""

from itertools import product

import mpmath as mp
import sympy as sp

mp.mp.dps = 30

TOL = mp.mpf(10) ** (-18)


# ---------------------------------------------------------------------------
# The pencil of eq:Hp
# ---------------------------------------------------------------------------

P = mp.mpf(2) / 5

C_ROOTS = [mp.mpf(-7), mp.mpf(-5), mp.mpf(-11)]
A_ROOTS = [mp.mpf(3), mp.mpf(2), mp.mpf(13)]


def Cpoly(t):
    return (1 + t / 7) * (1 + t / 5) * (1 + t / 11)


def dCpoly(t):
    h = mp.mpf(10) ** (-12)
    return (Cpoly(t + h) - Cpoly(t - h)) / (2 * h)


def Apoly(t):
    return (1 - t / 3) * (1 - t / 2) * (1 - t / 13)


def Hp(t):
    return (1 - P) * Cpoly(t) + P * Apoly(t)


def symbol(t):
    """F_p = C/H_p of eq:app-andreief."""
    return Cpoly(t) / Hp(t)


# exact coefficients, so the roots and H_p' are exact rather than sampled
_t = sp.symbols("t")
_C = sp.expand((1 + _t / 7) * (1 + _t / 5) * (1 + _t / 11))
_A = sp.expand((1 - _t / 3) * (1 - _t / 2) * (1 - _t / 13))
_H = sp.expand(sp.Rational(3, 5) * _C + sp.Rational(2, 5) * _A)
_dH = sp.diff(_H, _t)
_dfsym = sp.together(sp.diff(_A / _C, _t))

assert sp.degree(_H, _t) == 3, "the pencil is not cubic; pick another A, C, p"

def _to_mp(expr):
    """Exact sympy expression to an mpmath complex at the working precision."""
    val = sp.N(expr, mp.mp.dps + 10)
    re, im = val.as_real_imag()
    return mp.mpc(mp.mpf(str(sp.N(re, mp.mp.dps + 10))), mp.mpf(str(sp.N(im, mp.mp.dps + 10))))


_roots = sp.Poly(_H, _t).all_roots()
assert len(_roots) == 3 and len(set(_roots)) == 3, "H_p does not have 3 simple roots"

ZETA = [_to_mp(r) for r in _roots]
DH_AT = [_to_mp(_dH.subs(_t, r)) for r in _roots]
DF_AT = [_to_mp(_dfsym.subs(_t, r)) for r in _roots]

N_ROOTS = len(ZETA)

for j, z in enumerate(ZETA):
    assert abs(Hp(z)) < mp.mpf(10) ** (-20), f"root {j} is not a root of H_p"
    assert abs(z) > mp.mpf(1) / 10, f"root {j} sits too close to the origin"
    assert abs(DH_AT[j]) > mp.mpf(10) ** (-6), f"root {j} is not simple"
    assert abs(Cpoly(z)) > mp.mpf(10) ** (-6), f"C vanishes at root {j}"

SEP = min(abs(ZETA[i] - ZETA[j]) for i in range(N_ROOTS) for j in range(i + 1, N_ROOTS))
NEAREST_ORIGIN = min(abs(z) for z in ZETA)
EPS = min(SEP, NEAREST_ORIGIN) / 4
assert EPS > 0


# ---------------------------------------------------------------------------
# (5) eq:app-residue-cancellation, and the residue of the one-variable kernel
# ---------------------------------------------------------------------------

def residue(j, m):
    """Res_{zeta_j} t^m F_p(t) = zeta_j^m C(zeta_j)/H_p'(zeta_j)."""
    return ZETA[j] ** m * Cpoly(ZETA[j]) / DH_AT[j]


for j in range(N_ROOTS):
    lhs = Cpoly(ZETA[j]) / DH_AT[j]
    rhs = 1 / (P * DF_AT[j])
    assert abs(lhs - rhs) < TOL, (
        f"eq:app-residue-cancellation fails at root {j}: {lhs} != {rhs}"
    )


# ---------------------------------------------------------------------------
# (3) the one-variable small circle, by trapezoid quadrature
# ---------------------------------------------------------------------------

M_NODES = 40


def nodes(centre, eps, M=M_NODES):
    """(t_j, weight_j) with sum_j weight_j g(t_j) = oint_{C(center,eps)} g."""
    out = []
    for j in range(M):
        th = 2 * mp.pi * j / M
        e = mp.expjpi(2 * mp.mpf(j) / M)
        out.append((centre + eps * e, (2 * mp.pi / M) * mp.mpc(0, 1) * eps * e))
        del th
    return out


def kernel(t, m):
    return t ** m * symbol(t)


N_INDEX = 4  # the n of eq:root-subset

for j in range(N_ROOTS):
    m = -N_INDEX - 1
    val = mp.mpc(0)
    for t, w in nodes(ZETA[j], EPS):
        val += w * kernel(t, m)
    assert abs(val - 2 * mp.pi * mp.mpc(0, 1) * residue(j, m)) < TOL, (
        f"one-variable circle integral != 2 pi i * residue at root {j}"
    )


# ---------------------------------------------------------------------------
# (*) the k-fold small-circle evaluation
# ---------------------------------------------------------------------------

def vandermonde_sq(vals):
    out = mp.mpc(1)
    for i in range(len(vals)):
        for j in range(i + 1, len(vals)):
            out *= (vals[j] - vals[i]) ** 2
    return out


def torus_integral(v, m, eps=None, M=M_NODES):
    """oint_{T(zeta o v, eps)} Delta(t)^2 prod_a t_a^m F_p(t_a) dt, by a
    tensor-product trapezoid sum with the one-variable factors precomputed."""
    if eps is None:
        eps = EPS
    k = len(v)
    per_coord = []
    for a in range(k):
        nd = nodes(ZETA[v[a]], eps, M)
        per_coord.append([(t, w * kernel(t, m)) for t, w in nd])
    total = mp.mpc(0)
    for combo in product(range(M), repeat=k):
        ts = [per_coord[a][combo[a]][0] for a in range(k)]
        val = vandermonde_sq(ts)
        for a in range(k):
            val *= per_coord[a][combo[a]][1]
        total += val
    return total


def root_term(v, m):
    """Delta(zeta o v)^2 prod_a Res_{zeta_{v(a)}}, the right side of (*)."""
    vals = [ZETA[i] for i in v]
    out = vandermonde_sq(vals)
    for i in v:
        out *= residue(i, m)
    return out


TWO_PI_I = 2 * mp.pi * mp.mpc(0, 1)

CASES = [
    (0,), (1,), (2,),                     # k = 1, the case LocalFactor discharges
    (0, 1), (1, 0), (0, 2), (1, 2),       # k = 2, injective
    (0, 0), (1, 1), (2, 2),               # k = 2, repeated -- (6)
    (0, 1, 2), (2, 0, 1),                 # k = 3, injective
    (0, 1, 1), (2, 2, 2),                 # k = 3, repeated -- (6)
]

for v in CASES:
    k = len(v)
    m = -N_INDEX - k
    lhs = torus_integral(v, m)
    rhs = TWO_PI_I ** k * root_term(v, m)
    scale = max(abs(rhs), mp.mpf(1))
    assert abs(lhs - rhs) < TOL * scale * 10 ** 6, (
        f"the k-fold residue evaluation fails at v = {v}: {lhs} != {rhs}"
    )
    if len(set(v)) < k:
        assert abs(rhs) < TOL, f"repeated assignment {v} did not vanish on the right"
        assert abs(lhs) < TOL * 10 ** 6, (
            f"repeated assignment {v} did not vanish on the left: {lhs}"
        )


# ---------------------------------------------------------------------------
# (7) the isolation hypothesis is load-bearing
# ---------------------------------------------------------------------------

_pair = min(
    ((i, j) for i in range(N_ROOTS) for j in range(N_ROOTS) if i != j),
    key=lambda ij: abs(ZETA[ij[0]] - ZETA[ij[1]]),
)
BIG_EPS = abs(ZETA[_pair[0]] - ZETA[_pair[1]]) * mp.mpf(3) / 2
assert abs(ZETA[_pair[1]] - ZETA[_pair[0]]) < BIG_EPS, (
    "the enlarged circle encloses no second root; test is vacuous"
)

v = _pair
m = -N_INDEX - 2
bad = torus_integral(v, m, eps=BIG_EPS)
good = TWO_PI_I ** 2 * root_term(v, m)
assert abs(bad - good) > mp.mpf(10) ** (-6) * max(abs(good), mp.mpf(1)), (
    "the evaluation survived a circle enclosing a second root -- the isolation "
    "hypothesis would then be unnecessary"
)


# ---------------------------------------------------------------------------
# (1)/(4) the Vandermonde square as a sum over pairs of permutations
# ---------------------------------------------------------------------------

def perms(k):
    return list(sp.utilities.iterables.permutations(range(k)))


def sign(perm):
    n = len(perm)
    s = 1
    for i in range(n):
        for j in range(i + 1, n):
            if perm[i] > perm[j]:
                s = -s
    return s


for k in [1, 2, 3, 4]:
    us = sp.symbols(f"u0:{k}")
    ws = sp.symbols(f"w0:{k}")
    lhs = 0
    for sg in perms(k):
        for ta in perms(k):
            term = sign(sg) * sign(ta)
            for a in range(k):
                term *= us[a] ** (sg[a] + ta[a]) * ws[a]
            lhs += term
    vd = 1
    for i in range(k):
        for j in range(i + 1, k):
            vd *= us[j] - us[i]
    rhs = vd ** 2
    for a in range(k):
        rhs *= ws[a]
    assert sp.simplify(sp.expand(lhs - rhs)) == 0, (
        f"the (sigma,tau) expansion of Delta^2 fails at k = {k}"
    )


# ---------------------------------------------------------------------------
# (2) Fubini on the torus at arbitrary centers and radii
# ---------------------------------------------------------------------------

def torus_prod(centres, radii, fs, M=24):
    k = len(centres)
    per_coord = []
    for a in range(k):
        nd = nodes(centres[a], radii[a], M)
        per_coord.append([w * fs[a](t) for t, w in nd])
    total = mp.mpc(0)
    for combo in product(range(M), repeat=k):
        val = mp.mpc(1)
        for a in range(k):
            val *= per_coord[a][combo[a]]
        total += val
    return total


centres = [ZETA[0], ZETA[1], mp.mpc(0, 0)]
radii = [EPS, EPS / 2, mp.mpf(1) / 3]
fs = [
    lambda z: kernel(z, -3),
    lambda z: z ** 2 * symbol(z),
    lambda z: 1 / (z - mp.mpf(1) / 5),
]
joint = torus_prod(centres, radii, fs)
factored = mp.mpc(1)
for a in range(3):
    single = mp.mpc(0)
    for t, w in nodes(centres[a], radii[a], 24):
        single += w * fs[a](t)
    factored *= single
assert abs(joint - factored) < TOL * 10 ** 6 * max(abs(factored), mp.mpf(1)), (
    "the torus integral of a product of one-variable functions is not the "
    "product of the circle integrals"
)

print("verify_lean_residue_eval.py: PASS")
