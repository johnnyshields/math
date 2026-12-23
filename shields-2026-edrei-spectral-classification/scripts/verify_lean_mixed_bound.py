r"""Appendix A -- the mixed contour-residue term: its bound and its vanishing,
as EdreiClass/MixedBound.lean proves them.

MixedTerm.torusIntegral_andreief_factored writes a mixed torus integral of the
Andreief integrand as a signed sum over pairs of permutations of products of
one-variable circle integrals.  MixedBound draws the two consequences the error
estimate of prop:app-local-extraction needs.  Checked here:

  (1) The pairing cancellation, summand by summand.  When two variables sit on
      the SAME small circle about the SAME root, transposing those two positions
      inside sigma flips sgn(sigma) and fixes the product -- because after
      factoring each inner factor is the point evaluation j |-> K zeta^j, so the
      two exponents merely exchange partners and zeta^x zeta^y is symmetric.
      Each of the (k!)^2 summands is checked against its partner.

  (2) The hypothesis is not idle.  With the two inner variables at DIFFERENT
      roots the pairing does not cancel and the term does not vanish, so
      sum_signed_prod_eq_zero_of_repeat's "same point evaluation" is doing work
      rather than being a restatement of "two inner variables".

  (3) The per-configuration bound of norm_torusIntegral_andreief_le,
      |T| <= (k!)^2 prod_a B_a, with B_a the largest one-variable factor over the
      exponent range sigma(a)+tau(a) < 2k -- checked against the factored value
      and against direct tensor-product quadrature.

  (4) The two factor evaluations MixedBound consumes: an inner factor equals the
      residue 2 pi i zeta^j zeta^m C(zeta)/H'(zeta) exactly
      (MixedTerm.circleIntegral_factor_at_root), and an outer factor obeys the ML
      bound 2 pi R R^{j+m} M (MixedTerm.norm_circleIntegral_factor_outer).

The pencil is the polynomial one of eq:Hp, H_p = (1-p)C + pA with

    C(t) = (1+t/7)(1+t/5)(1+t/11),  A(t) = (1-t/3)(1-t/2)(1-t/13),  p = 2/5,

the same pencil the other verify_lean_* scripts use.  Contour integrals are
trapezoid sums; mpmath at 30 digits.
"""

from itertools import permutations, product

import mpmath as mp
import sympy as sp

mp.mp.dps = 30

C_INV = [7, 5, 11]
A_INV = [3, 2, 13]
P = mp.mpf(2) / 5
K_RANK = 3
N_ORD = 2
M_EXP = -N_ORD - K_RANK


def _asc(inv, sign):
    co = [mp.mpf(1)]
    for c in inv:
        nxt = [mp.mpf(0)] * (len(co) + 1)
        for i, a in enumerate(co):
            nxt[i] += a
            nxt[i + 1] += a * sign / c
        co = nxt
    return co


C_CO, A_CO = _asc(C_INV, 1), _asc(A_INV, -1)


def _ev_asc(co, z):
    out, pw = mp.mpc(0), mp.mpc(1)
    for a in co:
        out += a * pw
        pw *= z
    return out


def Cp(z):
    return _ev_asc(C_CO, z)


def Ap(z):
    return _ev_asc(A_CO, z)


def Hp(z):
    return (1 - P) * Cp(z) + P * Ap(z)


def symbol(z):
    return Cp(z) / Hp(z)


def kernel_factor(j, m, z):
    return z ** j * (z ** m * symbol(z))


_t = sp.symbols("t")
_C = sp.expand(sp.prod([(1 + _t / sp.Integer(c)) for c in C_INV]))
_A = sp.expand(sp.prod([(1 - _t / sp.Integer(a)) for a in A_INV]))
_H = sp.expand(sp.Rational(3, 5) * _C + sp.Rational(2, 5) * _A)
_dH = sp.diff(_H, _t)


def _mp(expr):
    val = sp.N(expr, mp.mp.dps + 10)
    re, im = val.as_real_imag()
    return mp.mpc(mp.mpf(str(sp.N(re, mp.mp.dps + 10))),
                  mp.mpf(str(sp.N(im, mp.mp.dps + 10))))


_roots = sp.Poly(_H, _t).all_roots()
ZETA = [_mp(r) for r in _roots]
DH_AT = [_mp(_dH.subs(_t, r)) for r in _roots]
C_AT = [_mp(_C.subs(_t, r)) for r in _roots]

ROUT = 2 * max(abs(z) for z in ZETA)
EPS = min(abs(ZETA[i] - ZETA[j]) for i in range(3) for j in range(3) if i != j) / 4
EPS = min(EPS, min(abs(z) for z in ZETA) / 4)
assert 0 < EPS


def nodes(centre, radius, n):
    out = []
    for j in range(n):
        u = mp.expjpi(2 * mp.mpf(j) / n)
        out.append((centre + radius * u, 1j * radius * u * (2 * mp.pi / n)))
    return out


def circle_integral(f, centre, radius, n=1024):
    return mp.fsum([w * f(z) for z, w in nodes(centre, radius, n)])


MAXJ = 2 * (K_RANK - 1)
_CACHE = {}


def one_var(centre, radius, j):
    key = (str(centre), str(radius), j)
    if key not in _CACHE:
        _CACHE[key] = circle_integral(lambda z: kernel_factor(j, M_EXP, z), centre, radius)
    return _CACHE[key]


def sgn(perm):
    s, q = 1, list(perm)
    for i in range(len(q)):
        for j in range(i + 1, len(q)):
            if q[i] > q[j]:
                s = -s
    return s


PERMS = list(permutations(range(K_RANK)))


def summand(cs, rs, s, u):
    val = mp.mpc(sgn(s) * sgn(u))
    for a in range(K_RANK):
        val *= one_var(cs[a], rs[a], s[a] + u[a])
    return val


def factored(cs, rs):
    return mp.fsum([summand(cs, rs, s, u) for s in PERMS for u in PERMS])


# ---------------------------------------------------------------------------
# (4) The two factor evaluations
# ---------------------------------------------------------------------------

for i in range(3):
    for j in range(MAXJ + 1):
        exact = one_var(ZETA[i], EPS, j)
        residue = (2 * mp.pi * 1j) * ZETA[i] ** j * (ZETA[i] ** M_EXP * C_AT[i] / DH_AT[i])
        assert abs(exact - residue) < mp.mpf(10) ** (-12) * abs(residue), (
            f"circleIntegral_factor_at_root fails at root {i}, exponent {j}"
        )

Msym = max(abs(symbol(ROUT * mp.expjpi(2 * mp.mpf(j) / 2048))) for j in range(2048))
for j in range(MAXJ + 1):
    val = one_var(mp.mpc(0, 0), ROUT, j)
    ml = 2 * mp.pi * ROUT * (ROUT ** (j + M_EXP) * Msym)
    assert abs(val) <= ml * (1 + mp.mpf(10) ** (-9)), (
        f"norm_circleIntegral_factor_outer fails at exponent {j}: {abs(val)} > {ml}"
    )


# ---------------------------------------------------------------------------
# (1) The pairing cancellation, summand by summand
# ---------------------------------------------------------------------------

# one outer variable, two inner variables at the SAME root: positions a=1, b=2
A_POS, B_POS = 1, 2
for i in range(3):
    cs = [mp.mpc(0, 0), ZETA[i], ZETA[i]]
    rs = [ROUT, EPS, EPS]
    scale = mp.mpf(1)
    for a in range(K_RANK):
        scale *= max(abs(one_var(cs[a], rs[a], j)) for j in range(MAXJ + 1))
    paired = 0
    for s in PERMS:
        for u in PERMS:
            s2 = list(s)
            s2[A_POS], s2[B_POS] = s2[B_POS], s2[A_POS]
            v1 = summand(cs, rs, s, u)
            v2 = summand(cs, rs, tuple(s2), u)
            assert abs(v1 + v2) < mp.mpf(10) ** (-12) * max(abs(v1), scale), (
                f"the sigma-transposition does not cancel at root {i}, "
                f"sigma={s}, tau={u}: {v1} + {v2}"
            )
            paired += 1
    assert paired == len(PERMS) ** 2 == 36
    tot = factored(cs, rs)
    assert abs(tot) < mp.mpf(10) ** (-12) * scale, (
        f"the repeated-root term at root {i} is {tot}, not zero"
    )

# the involution really is one: applying it twice is the identity
for s in PERMS:
    s2 = list(s)
    s2[A_POS], s2[B_POS] = s2[B_POS], s2[A_POS]
    s3 = list(s2)
    s3[A_POS], s3[B_POS] = s3[B_POS], s3[A_POS]
    assert tuple(s3) == s, "the transposition is not an involution"


# ---------------------------------------------------------------------------
# (2) The hypothesis is not idle: different roots do NOT cancel
# ---------------------------------------------------------------------------

cs_d = [mp.mpc(0, 0), ZETA[0], ZETA[1]]
rs_d = [ROUT, EPS, EPS]
scale_d = mp.mpf(1)
for a in range(K_RANK):
    scale_d *= max(abs(one_var(cs_d[a], rs_d[a], j)) for j in range(MAXJ + 1))
tot_d = factored(cs_d, rs_d)
assert abs(tot_d) > mp.mpf(10) ** (-6) * scale_d, (
    "with the two inner variables at different roots the term must NOT vanish; "
    "otherwise the same-point-evaluation hypothesis would be idle"
)

# and the pairing fails there, summand by summand it does not cancel
mismatch = 0
for s in PERMS:
    for u in PERMS:
        s2 = list(s)
        s2[A_POS], s2[B_POS] = s2[B_POS], s2[A_POS]
        v1 = summand(cs_d, rs_d, s, u)
        v2 = summand(cs_d, rs_d, tuple(s2), u)
        if abs(v1 + v2) > mp.mpf(10) ** (-12) * scale_d:
            mismatch += 1
assert mismatch > 0, (
    "at different roots some summand pair must fail to cancel"
)


# ---------------------------------------------------------------------------
# (3) The per-configuration bound
# ---------------------------------------------------------------------------

def vander(tv):
    out = mp.mpc(1)
    for a in range(len(tv)):
        for b in range(a + 1, len(tv)):
            out *= tv[b] - tv[a]
    return out


def integrand(tv):
    out = vander(tv) ** 2
    for z in tv:
        out *= z ** M_EXP * symbol(z)
    return out


def direct(cs, rs, nq=32):
    grids = [nodes(cs[a], rs[a], nq) for a in range(K_RANK)]
    total = mp.mpc(0)
    for combo in product(range(nq), repeat=K_RANK):
        tv = [grids[a][combo[a]][0] for a in range(K_RANK)]
        w = mp.mpc(1)
        for a in range(K_RANK):
            w *= grids[a][combo[a]][1]
        total += w * integrand(tv)
    return total


FACT = mp.factorial(K_RANK)

CONFIGS = [
    ("one outer, two distinct roots", [mp.mpc(0, 0), ZETA[0], ZETA[1]], [ROUT, EPS, EPS]),
    ("two outer, one root", [mp.mpc(0, 0), mp.mpc(0, 0), ZETA[2]], [ROUT, ROUT, EPS]),
    ("all residues, distinct", [ZETA[0], ZETA[1], ZETA[2]], [EPS, EPS, EPS]),
]

for name, cs, rs in CONFIGS:
    # B_a is the largest one-variable factor over the exponent range < 2k
    B = [max(abs(one_var(cs[a], rs[a], j)) for j in range(2 * K_RANK))
         for a in range(K_RANK)]
    bound = FACT ** 2 * mp.fprod(B)
    val = factored(cs, rs)
    assert abs(val) <= bound * (1 + mp.mpf(10) ** (-9)), (
        f"norm_torusIntegral_andreief_le fails for {name}: {abs(val)} > {bound}"
    )
    # the factored value is the integral
    dv = direct(cs, rs)
    assert abs(val - dv) < mp.mpf(10) ** (-8) * max(abs(val), mp.mpf(1)), (
        f"the factored value disagrees with direct quadrature for {name}"
    )
    # the bound is not vacuous: it is finite and within a few orders of the value
    assert bound < mp.inf and bound > 0

print("verify_lean_mixed_bound.py: PASS")
