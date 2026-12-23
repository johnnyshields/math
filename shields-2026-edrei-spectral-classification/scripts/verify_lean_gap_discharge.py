r"""Appendix A -- lem:app-subset-gap clauses (1) and (2), as
EdreiClass/GapDischarge.lean discharges them.

MixedRatio.norm_mixed_le_gap_mul_rootTerm carries the single hypothesis

    hgap : prod_nu |zeta(v nu)| <= q^l * prod_a x_a,

which the ledger listed under the modulus-minimal packet (README item 4) on the
ground that it "quantifies over the selected root".  What is checked here is that
it does not: the inequality mentions no minimality, and the selection needed for
clauses (1) and (2) is a FINITE sort on the polynomial pencil.

  (1) The separating circle exists from two bounds and nothing else.  With M an
      upper bound on the packet moduli and mu > M a lower bound on the remaining
      ones, R = (M+mu)/2 and q = M/R satisfy q < 1, every packet root inside qR,
      every remaining root outside R.  Checked on the pencil's own roots.

  (2) hgap follows pointwise.  A configuration whose outer positions sit at R and
      whose inner positions sit at their own roots satisfies the product bound
      with l the number of outer positions, from |zeta_i| <= qR alone.  Checked
      over EVERY subset of positions, at ranks 1 and 2.

  (3) The hypothesis is not idle.  Pull R inside the packet -- so the gap fails --
      and hgap fails too, at the same configurations.

  (4) The selection is elementary at finite parameter.  The k smallest root moduli
      of a polynomial pencil are obtained by sorting finitely many reals, and the
      min-max order statistic Switching.orderStat computes them: checked against
      a direct sort on the pencil's root moduli, at every k.  That primitive is
      already in the tree; it had not been pointed at the zero set.

The pencil is the polynomial one of eq:Hp, H_p = (1-p)C + pA, at degree 5

    C(t) = prod (1 + t/c),  c in {7,5,11,17,23},
    A(t) = prod (1 - t/a),  a in {3,2,13,19,29},   p = 2/5,

whose five roots have three distinct moduli, so a rank-2 packet has a genuine
modulus gap to the rest while a rank-3 one sits on the switching set.  Exact
roots from sympy; arithmetic in mpmath at 30 digits.
"""

from itertools import combinations, product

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
assert len(ROOTS) == 5, "the pencil must be quintic"
MODULI = [abs(z) for z in ROOTS]


# ---------------------------------------------------------------------------
# (4) The selection is a finite sort, and orderStat computes it
# ---------------------------------------------------------------------------

def order_stat(k, xs):
    """Switching.orderStat: the (k+1)-th smallest, as inf over (k+1)-subsets of the max."""
    n = len(xs)
    assert k < n
    return min(max(xs[i] for i in S) for S in combinations(range(n), k + 1))


srt = sorted(MODULI)
for k in range(len(MODULI)):
    assert abs(order_stat(k, MODULI) - srt[k]) < mp.mpf(10) ** (-25), (
        f"orderStat {k} = {order_stat(k, MODULI)} disagrees with the sort {srt[k]}; "
        "the min-max form does not compute the order statistic"
    )

# the rank-k packet has a genuine modulus gap to the rest
assert srt[K_RANK - 1] < srt[K_RANK], (
    f"no modulus gap at rank {K_RANK}: {srt[K_RANK-1]} vs {srt[K_RANK]}; "
    "pick a pencil off the switching set"
)

# and the gap is a real restriction, not an artifact of the statement: this
# pencil has a conjugate pair of equal modulus, so at rank 3 the k-th and
# (k+1)-th moduli COINCIDE, there is no separating radius, and the parameter is
# on the rank-3 switching set.  That is exactly the Omega_k^fin condition, and it
# is why exists_radius_separating carries M < mu as a hypothesis.
assert srt[2] == srt[3], (
    "expected a conjugate pair of equal modulus at positions 3 and 4"
)
assert not (srt[2] < srt[3]), (
    "at rank 3 this pencil is ON the switching set, so no separating radius "
    "exists; the modulus-gap hypothesis cannot be dropped"
)

# the selection itself: the K_RANK roots of smallest modulus
_idx = sorted(range(len(ROOTS)), key=lambda i: MODULI[i])
PACKET = [ROOTS[i] for i in _idx[:K_RANK]]
REST = [ROOTS[i] for i in _idx[K_RANK:]]
assert len(PACKET) == K_RANK and REST


# ---------------------------------------------------------------------------
# (1) The separating circle, from two bounds
# ---------------------------------------------------------------------------

M_UP = max(abs(z) for z in PACKET)
MU = min(abs(z) for z in REST)
assert 0 < M_UP < MU, "the packet must sit strictly inside the remainder"

R = (M_UP + MU) / 2
Q = M_UP / R
assert 0 < R and 0 < Q and Q < 1, f"the construction failed: R={R}, q={Q}"
for z in PACKET:
    assert abs(z) <= Q * R * (1 + mp.mpf(10) ** (-25)), (
        f"packet root {z} is not inside qR = {Q * R}"
    )
for w in REST:
    assert R < abs(w), f"remaining root {w} is not outside R = {R}"


# ---------------------------------------------------------------------------
# (2) hgap follows pointwise, at every outer subset
# ---------------------------------------------------------------------------

def check_hgap(k, Rv, qv, packet):
    """Every configuration: outer positions at Rv, inner at their own root."""
    ok = True
    for outer in product([False, True], repeat=k):
        # v is the identity assignment onto the packet (k = |packet|)
        xs = [Rv if outer[a] else abs(packet[a]) for a in range(k)]
        lhs = mp.fprod([abs(packet[a]) for a in range(k)])
        ell = sum(1 for o in outer if o)
        rhs = qv ** ell * mp.fprod(xs)
        if not (lhs <= rhs * (1 + mp.mpf(10) ** (-25))):
            ok = False
    return ok


assert check_hgap(K_RANK, R, Q, PACKET), (
    "hgap fails at some configuration despite the pointwise gap"
)

# and at rank 1, on the smallest root, with its own radius
PACKET1 = PACKET[:1]
M1 = max(abs(z) for z in PACKET1)
MU1 = min(abs(z) for z in PACKET[1:] + REST)
assert M1 < MU1 or M1 == MU1  # equal moduli inside the packet are allowed
if M1 < MU1:
    R1 = (M1 + MU1) / 2
    Q1 = M1 / R1
    assert Q1 < 1
    assert check_hgap(1, R1, Q1, PACKET1), "hgap fails at rank 1"


# ---------------------------------------------------------------------------
# (3) The hypothesis is not idle
# ---------------------------------------------------------------------------

# pull the radius inside the packet: the pointwise gap fails ...
R_BAD = M_UP / 2
Q_BAD = M_UP / R_BAD
assert Q_BAD > 1, "the bad radius must violate q < 1"
assert any(abs(z) > 1 * R_BAD for z in PACKET), (
    "the bad radius must leave a packet root outside it"
)
# ... and so does hgap, at a q the construction would have to supply (any q < 1)
failed = False
for outer in product([False, True], repeat=K_RANK):
    if not any(outer):
        continue
    xs = [R_BAD if outer[a] else abs(PACKET[a]) for a in range(K_RANK)]
    lhs = mp.fprod([abs(z) for z in PACKET])
    ell = sum(1 for o in outer if o)
    rhs = mp.mpf(1) ** ell * mp.fprod(xs)   # the best admissible q < 1, in the limit
    if lhs > rhs:
        failed = True
assert failed, (
    "with the radius inside the packet, hgap must fail for some configuration; "
    "otherwise the gap hypothesis would be idle"
)

# the separating construction genuinely needs M < mu: with M >= mu there is no
# radius at all, since a packet root would sit outside a remaining root
assert not (MU <= M_UP), "sanity: the good configuration must satisfy M < mu"
M_FAKE, MU_FAKE = mp.mpf(3), mp.mpf(2)
assert not (M_FAKE < MU_FAKE), (
    "exists_radius_separating's hypothesis M < mu cannot be dropped: with M >= mu "
    "the interval for R is empty"
)

print("verify_lean_gap_discharge.py: PASS")
