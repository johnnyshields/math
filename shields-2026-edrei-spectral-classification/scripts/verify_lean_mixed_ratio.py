r"""Appendix A -- eq:app-local-error, a mixed term against the all-residue term,
as EdreiClass/MixedRatio.lean assembles it.

prop:app-local-extraction bounds a term leaving l >= 1 variables on the outer
contour by q^{l n} relative to the all-residue term.  MixedRatio assembles that
from MixedBound's per-configuration bound in four steps; this script checks each.

  (1) pow_le_max_one, and that its case split is REAL.  For 0 <= j <= J the
      bound x^j <= max(1, x^J) holds on both sides of x = 1, and each of the two
      one-sided guesses FAILS on the other side: x^j <= x^J is false for x < 1
      and j < J, and x^j <= 1 is false for x > 1.  So the max is not cosmetic.

  (2) The factor split.  Each one-variable factor is at most an n-free constant
      times its own base to the m -- 2 pi R max(1,R^J) M times R^m on the outer
      contour (norm_factor_outer_le_split), and 2 pi max(1,|z|^J) |C/H'| times
      |z|^m on a small circle (norm_factor_inner_le_split, where the factor is
      the residue exactly).  Checked at every exponent in range.

  (3) norm_rootTerm_eq: the modulus of the all-residue term is EXACTLY an n-free
      constant times (prod |zeta|)^m.  No compactness and no amplitude lower
      bound are involved, so the ratio is formed by division and not by an
      estimate.

  (4) The ratio itself: |mixed| <= Const * q^{l(n+k)} * |rootTerm-scale|, with
      the gap hypothesis prod|zeta| <= q^l prod x carried as a hypothesis.  Its
      non-idleness is checked too: shrinking the outer radius until q >= 1 makes
      the conclusion FAIL, so the hypothesis is doing the work.

The pencil is the polynomial one of eq:Hp, H_p = (1-p)C + pA, taken at degree 5

    C(t) = prod (1 + t/c),  c in {7,5,11,17,23},
    A(t) = prod (1 - t/a),  a in {3,2,13,19,29},   p = 2/5,

so that the selected packet of k = 3 roots sits strictly inside the separating
circle |t| = 40 with a root left outside it -- the same configuration
verify_lean_mixed_term.py uses, and for the same reason: with every root inside,
C/H_p is analytic outside the contour, every outer factor vanishes for n >= k,
and the ratio is unmeasurable.  Contour integrals are trapezoid sums; mpmath at
30 digits.
"""

from itertools import permutations

import mpmath as mp
import sympy as sp

mp.mp.dps = 30

# Degree 5, so that a packet of k = 3 roots sits strictly inside the separating
# circle with a root left OUTSIDE it.  With every root inside, C/H_p is analytic
# outside the contour and every outer factor vanishes for n >= k, which makes the
# ratio unmeasurable -- that degeneracy is recorded in verify_lean_mixed_term.py.
C_INV = [7, 5, 11, 17, 23]
A_INV = [3, 2, 13, 19, 29]
P = mp.mpf(2) / 5
K_RANK = 3
J_MAX = 2 * K_RANK - 1  # the Lean bound uses j < 2k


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


def _ev(co, z):
    out, pw = mp.mpc(0), mp.mpc(1)
    for a in co:
        out += a * pw
        pw *= z
    return out


def Cp(z):
    return _ev(C_CO, z)


def Ap(z):
    return _ev(A_CO, z)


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


def _mp(e):
    v = sp.N(e, mp.mp.dps + 10)
    re, im = v.as_real_imag()
    return mp.mpc(mp.mpf(str(sp.N(re, mp.mp.dps + 10))),
                  mp.mpf(str(sp.N(im, mp.mp.dps + 10))))


_roots = sp.Poly(_H, _t).all_roots()
_ALL = [_mp(r) for r in _roots]
_ALL_DH = [_mp(_dH.subs(_t, r)) for r in _roots]
_ALL_C = [_mp(_C.subs(_t, r)) for r in _roots]

ROUT = mp.mpf(40)
_inside = [i for i in range(len(_ALL)) if abs(_ALL[i]) < ROUT]
_outside = [i for i in range(len(_ALL)) if abs(_ALL[i]) >= ROUT]
assert _outside, "at least one root must lie outside the separating circle"
_sel = sorted(_inside, key=lambda i: abs(_ALL[i]))[:K_RANK]
assert len(_sel) == K_RANK
ZETA = [_ALL[i] for i in _sel]
DH_AT = [_ALL_DH[i] for i in _sel]
C_AT = [_ALL_C[i] for i in _sel]

EPS = min(abs(_ALL[i] - _ALL[j])
          for i in range(len(_ALL)) for j in range(len(_ALL)) if i != j) / 4
EPS = min(EPS, min(abs(z) for z in _ALL) / 4)
assert max(abs(z) for z in ZETA) < ROUT


def nodes(centre, radius, n):
    out = []
    for j in range(n):
        u = mp.expjpi(2 * mp.mpf(j) / n)
        out.append((centre + radius * u, 1j * radius * u * (2 * mp.pi / n)))
    return out


def circle_integral(f, centre, radius, n=1024):
    return mp.fsum([w * f(z) for z, w in nodes(centre, radius, n)])


def sgn(perm):
    s, q = 1, list(perm)
    for i in range(len(q)):
        for j in range(i + 1, len(q)):
            if q[i] > q[j]:
                s = -s
    return s


PERMS = list(permutations(range(K_RANK)))


def factored(cs, rs, m):
    tab = [[circle_integral(lambda z, j=j: kernel_factor(j, m, z), cs[a], rs[a])
            for j in range(J_MAX + 1)] for a in range(K_RANK)]
    total = mp.mpc(0)
    for s in PERMS:
        for u in PERMS:
            val = mp.mpc(sgn(s) * sgn(u))
            for a in range(K_RANK):
                val *= tab[a][s[a] + u[a]]
            total += val
    return total


# ---------------------------------------------------------------------------
# (1) pow_le_max_one, and that the case split is real
# ---------------------------------------------------------------------------

for x in (mp.mpf(1) / 4, mp.mpf(1) / 2, mp.mpf(1), mp.mpf(2), mp.mpf(7)):
    for J in (1, 3, 6):
        for j in range(J + 1):
            assert x ** j <= max(mp.mpf(1), x ** J) * (1 + mp.mpf(10) ** (-25)), (
                f"pow_le_max_one fails at x={x}, J={J}, j={j}"
            )

# the one-sided guesses each fail on the other side
xs = mp.mpf(1) / 2
assert not (xs ** 0 <= xs ** 4), (
    "for x < 1 the bound x^j <= x^J is false, so max(1, x^J) cannot be replaced by x^J"
)
xb = mp.mpf(3)
assert not (xb ** 2 <= 1), (
    "for x > 1 the bound x^j <= 1 is false, so max(1, x^J) cannot be replaced by 1"
)


# ---------------------------------------------------------------------------
# (2) The factor split, at every exponent in range
# ---------------------------------------------------------------------------

Msym = max(abs(symbol(ROUT * mp.expjpi(2 * mp.mpf(j) / 2048))) for j in range(2048))

for n in (2, 4, 6):
    m = -n - K_RANK
    # outer
    Kout = 2 * mp.pi * ROUT * max(mp.mpf(1), ROUT ** J_MAX) * Msym
    for j in range(J_MAX + 1):
        val = abs(circle_integral(lambda z, j=j: kernel_factor(j, m, z), mp.mpc(0, 0), ROUT))
        assert val <= Kout * ROUT ** m * (1 + mp.mpf(10) ** (-9)), (
            f"norm_factor_outer_le_split fails at n={n}, j={j}"
        )
    # inner
    for i in range(3):
        Kin = 2 * mp.pi * max(mp.mpf(1), abs(ZETA[i]) ** J_MAX) * abs(C_AT[i] / DH_AT[i])
        for j in range(J_MAX + 1):
            val = abs(circle_integral(lambda z, j=j: kernel_factor(j, m, z), ZETA[i], EPS))
            assert val <= Kin * abs(ZETA[i]) ** m * (1 + mp.mpf(10) ** (-9)), (
                f"norm_factor_inner_le_split fails at n={n}, root {i}, j={j}"
            )


# ---------------------------------------------------------------------------
# (3) norm_rootTerm_eq: the all-residue modulus, exactly
# ---------------------------------------------------------------------------

def vander(tv):
    out = mp.mpc(1)
    for a in range(len(tv)):
        for b in range(a + 1, len(tv)):
            out *= tv[b] - tv[a]
    return out


def _dco(co):
    n = len(co) - 1
    return [co[i + 1] * (i + 1) for i in range(n)]


dC_ASC, dA_ASC = _dco(C_CO), _dco(A_CO)


def symbol_deriv(z):
    """f' = (A/C)' at z."""
    return (_ev(dA_ASC, z) * Cp(z) - Ap(z) * _ev(dC_ASC, z)) / Cp(z) ** 2


for n in (2, 4, 6):
    m = -n - K_RANK
    zs = ZETA
    root_term = vander(zs) ** 2
    for z in zs:
        root_term *= z ** m / (P * symbol_deriv(z))
    lhs = abs(root_term)
    const = abs(vander(zs)) ** 2
    for z in zs:
        const *= 1 / (abs(P) * abs(symbol_deriv(z)))
    rhs = const * mp.fprod([abs(z) for z in zs]) ** m
    assert abs(lhs - rhs) < mp.mpf(10) ** (-22) * max(lhs, mp.mpf(1)), (
        f"norm_rootTerm_eq is not an equality at n={n}: {lhs} vs {rhs}"
    )
    # and the constant is n-free: it does not involve m at all
    assert const > 0


# ---------------------------------------------------------------------------
# (4) The ratio, and the non-idleness of the gap hypothesis
# ---------------------------------------------------------------------------

def mixed_and_head(Rout, n, out_idx):
    """One outer variable at radius Rout replacing root out_idx; the rest inner."""
    m = -n - K_RANK
    cs, rs, xs = [], [], []
    for a in range(K_RANK):
        if a == out_idx:
            cs.append(mp.mpc(0, 0)); rs.append(Rout); xs.append(Rout)
        else:
            cs.append(ZETA[a]); rs.append(EPS); xs.append(abs(ZETA[a]))
    mixed = abs(factored(cs, rs, m))
    zs = ZETA
    head = vander(zs) ** 2
    for z in zs:
        head *= z ** m / (P * symbol_deriv(z))
    return mixed, abs(head), xs


for out_idx in range(K_RANK):
    q = abs(ZETA[out_idx]) / ROUT
    assert q < 1, "the separating radius must exceed the omitted root"
    # the gap hypothesis in the product form the Lean theorem consumes
    lhs_gap = mp.fprod([abs(z) for z in ZETA])
    rhs_gap = q ** 1 * mp.fprod(mixed_and_head(ROUT, 2, out_idx)[2])
    assert lhs_gap <= rhs_gap * (1 + mp.mpf(10) ** (-25)), (
        f"the gap hypothesis fails at out_idx={out_idx}"
    )
    ratios = []
    for n in (2, 4, 6, 8):
        mixed, head, _ = mixed_and_head(ROUT, n, out_idx)
        assert head > 0
        ratios.append(mixed / head)
    # the ratio decays at least like q^(n+k) per step of 2 in n
    for i in range(len(ratios) - 1):
        assert ratios[i + 1] <= ratios[i] * q ** 2 * (1 + mp.mpf(10) ** (-6)), (
            f"the mixed/head ratio at out_idx={out_idx} falls by "
            f"{ratios[i+1]/ratios[i]}, slower than q^2 = {q**2}"
        )

# non-idleness: with the outer radius INSIDE the largest root the gap fails and
# so does the conclusion -- the mixed term then dominates the head.
R_BAD = min(abs(z) for z in ZETA) / 2
q_bad = max(abs(z) for z in ZETA) / R_BAD
assert q_bad > 1, "the bad radius must violate the gap"
bad_ratios = []
for n in (2, 4, 6):
    mixed, head, _ = mixed_and_head(R_BAD, n, 0)
    bad_ratios.append(mixed / head)
assert bad_ratios[-1] > bad_ratios[0], (
    "without the gap hypothesis the mixed term must GROW relative to the head; "
    "otherwise the hypothesis would be idle"
)
assert bad_ratios[-1] > 1, (
    f"without the gap the mixed term should exceed the head, got {bad_ratios[-1]}"
)

print("verify_lean_mixed_ratio.py: PASS")
