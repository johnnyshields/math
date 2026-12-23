r"""Appendix A -- how far PacketGap's erase-swap reaches into eq:app-gap-ratio,
as EdreiClass/GapBridge.lean records it.

PacketGap.prod_erase_le_mul_prod_erase (section 12, eq:packet-gaps) says omitting
a packet member of larger modulus shrinks the product by the ratio of the two.
GapDischarge.hgap_of_pointwise says a mixed configuration satisfies the product
hypothesis of MixedRatio.norm_mixed_le_gap_mul_rootTerm.  Checked here:

  (1) At ONE outer variable the two are the same number.  Erasing the a0-th
      packet modulus and inserting the contour radius R gives exactly
      q * prod(update y a0 R), and it equals PacketGap's erase-swap read on the
      family extended by R.  Computed both ways on the pencil's roots.

  (2) Beyond one they part company.  PacketGap's lemma erases one index on each
      side; at l >= 2 the erase-swap has to be iterated, and iterating it l times
      reproduces the pointwise bound -- so the pointwise route is not weaker, it
      is the same bound without the induction.  Checked at l = 2 and l = 3.

  (3) The comparison value is not a packet modulus.  prod_erase_lt_of_gap fixes
      the ratio to m i / m s with both indices in the family; here the competitor
      is R, the contour radius, which is not a root modulus.  Verified: for this
      pencil R lies strictly between two root moduli and is equal to none.

  (4) NO SINGLE RADIUS serves a whole compact parameter set, even when the gap
      holds at every parameter.  A two-line counterexample: packet modulus 1+z
      and remainder modulus 2+z on z in [0,1] have M(z) < mu(z) everywhere, yet
      sup M = inf mu = 2, so the interval for R is empty.  This is why
      lem:app-subset-gap covers K by finitely many U_j with their own R_j rather
      than choosing one radius, and why GapDischarge.exists_radius_separating is
      stated at one parameter.

The pencil is the polynomial one of eq:Hp, H_p = (1-p)C + pA, at degree 5

    C(t) = prod (1 + t/c),  c in {7,5,11,17,23},
    A(t) = prod (1 - t/a),  a in {3,2,13,19,29},   p = 2/5.

Exact roots from sympy; arithmetic in mpmath at 30 digits.
"""

from itertools import combinations

import mpmath as mp
import sympy as sp

mp.mp.dps = 30

C_INV = [7, 5, 11, 17, 23]
A_INV = [3, 2, 13, 19, 29]
K_RANK = 2

_t = sp.symbols("t")
_C = sp.expand(sp.prod([(1 + _t / sp.Integer(c)) for c in C_INV]))
_A = sp.expand(sp.prod([(1 - _t / sp.Integer(a)) for a in A_INV]))
_H = sp.expand(sp.Rational(3, 5) * _C + sp.Rational(2, 5) * _A)


def _mp(e):
    v = sp.N(e, mp.mp.dps + 10)
    re, im = v.as_real_imag()
    return mp.mpc(mp.mpf(str(sp.N(re, mp.mp.dps + 10))),
                  mp.mpf(str(sp.N(im, mp.mp.dps + 10))))


ROOTS = [_mp(r) for r in sp.Poly(_H, _t).all_roots()]
MODULI = sorted(abs(z) for z in ROOTS)
_idx = sorted(range(len(ROOTS)), key=lambda i: abs(ROOTS[i]))
PACKET = [abs(ROOTS[i]) for i in _idx[:K_RANK]]
REST = [abs(ROOTS[i]) for i in _idx[K_RANK:]]

M_UP, MU = max(PACKET), min(REST)
assert 0 < M_UP < MU
R = (M_UP + MU) / 2
Q = M_UP / R
assert 0 < Q < 1


# ---------------------------------------------------------------------------
# (1) At one outer variable the two agree
# ---------------------------------------------------------------------------

def update(y, a0, val):
    return [val if a == a0 else y[a] for a in range(len(y))]


for a0 in range(K_RANK):
    lhs = mp.fprod(PACKET)
    # GapDischarge / GapBridge form: q * prod(update y a0 R)
    rhs_update = Q * mp.fprod(update(PACKET, a0, R))
    assert lhs <= rhs_update * (1 + mp.mpf(10) ** (-25)), (
        f"prod_le_mul_prod_update fails at a0={a0}"
    )
    # PacketGap form on the family extended by R: erase the formal index vs erase a0
    ext = PACKET + [R]                      # m on P = {0..k-1} u {k}, m k = R
    star = K_RANK
    erase_star = mp.fprod([ext[j] for j in range(len(ext)) if j != star])
    erase_a0 = mp.fprod([ext[j] for j in range(len(ext)) if j != a0])
    assert abs(erase_star - lhs) < mp.mpf(10) ** (-25) * lhs, (
        "erasing the formal index must give the bare packet product"
    )
    assert abs(erase_a0 - mp.fprod(update(PACKET, a0, R))) < mp.mpf(10) ** (-25) * erase_a0, (
        "erasing a0 from the extended family must give the updated product"
    )
    # prod_erase_le_mul_prod_erase with a := star, b := a0, hq : m a0 <= q * R
    assert PACKET[a0] <= Q * R * (1 + mp.mpf(10) ** (-25))
    assert erase_star <= Q * erase_a0 * (1 + mp.mpf(10) ** (-25)), (
        "PacketGap's erase-swap does not reproduce hgap at l = 1"
    )


# ---------------------------------------------------------------------------
# (2) Beyond one: iterating the swap reproduces the pointwise bound
# ---------------------------------------------------------------------------

for k in (2, 3):
    y = (PACKET * 3)[:k]
    Mk = max(y)
    Rk = (Mk + MU) / 2 if Mk < MU else Mk * 2
    qk = Mk / Rk
    assert qk < 1
    for r in range(1, k + 1):
        for outer in combinations(range(k), r):
            xs = [Rk if a in outer else y[a] for a in range(k)]
            lhs = mp.fprod(y)
            rhs = qk ** r * mp.fprod(xs)
            assert lhs <= rhs * (1 + mp.mpf(10) ** (-25)), (
                f"the pointwise bound fails at k={k}, outer={outer}"
            )
            # iterating the single-index swap r times gives the same right-hand side
            cur = list(y)
            acc = mp.mpf(1)
            for a in outer:
                cur = update(cur, a, Rk)
                acc *= qk
            assert abs(acc * mp.fprod(cur) - rhs) < mp.mpf(10) ** (-25) * rhs, (
                "iterating the erase-swap does not reproduce the pointwise bound"
            )


# ---------------------------------------------------------------------------
# (3) The competitor R is not a packet modulus
# ---------------------------------------------------------------------------

assert all(abs(R - mu) > mp.mpf(10) ** (-20) for mu in MODULI), (
    "R coincides with a root modulus; prod_erase_lt_of_gap would then apply "
    "directly, and the general free-q form would not be needed"
)
assert M_UP < R < MU, "R must lie strictly between the packet and the remainder"


# ---------------------------------------------------------------------------
# (4) No single radius serves a whole compact parameter set
# ---------------------------------------------------------------------------

# packet modulus M(z) = 1 + z, remainder modulus mu(z) = 2 + z, on z in [0,1]
def Mz(z):
    return 1 + z


def muz(z):
    return 2 + z


grid = [mp.mpf(j) / 64 for j in range(65)]
assert all(Mz(z) < muz(z) for z in grid), (
    "the pointwise gap must hold at every parameter of the sample"
)
sup_M = max(Mz(z) for z in grid)
inf_mu = min(muz(z) for z in grid)
assert sup_M >= inf_mu, (
    f"sup M = {sup_M} should meet inf mu = {inf_mu}; the counterexample is not one"
)
# so no R can work for all z: it would need R > M(1) = 2 and R < mu(0) = 2
assert not any(all(Mz(z) < Rc < muz(z) for z in grid)
               for Rc in (mp.mpf(j) / 32 for j in range(1, 129))), (
    "some radius separates at every parameter; the counterexample fails and a "
    "single global radius would be available after all"
)

# whereas at each single parameter a radius exists, which is what
# GapDischarge.exists_radius_separating provides
for z in grid:
    Rz = (Mz(z) + muz(z)) / 2
    assert Mz(z) < Rz < muz(z), f"no radius at the single parameter z={z}"

print("verify_lean_gap_bridge.py: PASS")
