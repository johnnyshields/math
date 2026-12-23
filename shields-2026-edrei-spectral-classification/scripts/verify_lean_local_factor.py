r"""Appendix A -- the local Weierstrass factorization and the residue at a simple
pole, as EdreiClass/LocalFactor.lean proves them.

lem:app-root-convergence is stated in the Lean development against a FACTORED
form of the pencil,

    H(t) = prod_j (t - a_j) * U(t),   |a_j| < r,   U entire,  U != 0 on |t| <= r,

which EdreiClass/RootConvergence.lean carries as data.  LocalFactor.lean proves
that structure exists for any entire H that is not identically zero and has no
zero on the contour |t| = r.  The route is not the paper's Weierstrass product:
it divides out one zero at a time through Mathlib's dslope, and the induction
terminates on the total multiplicity carried by the zeros in the closed disc.
What is checked here is that route, and the two hypotheses it cannot drop:

  (1) the divided function: with H(a) = 0, the difference quotient
      g(t) = H(t)/(t - a) extends across t = a with value H'(a), and
      H = (t - a) * g exactly;
  (2) the order bookkeeping the induction runs on: ord_a(H) = 1 + ord_a(g), and
      ord_b(g) = ord_b(H) at every b != a, so the total multiplicity in the disc
      drops by exactly one per division and the recursion terminates;
  (3) the contour hypothesis is load-bearing: a zero ON |t| = r cannot be listed
      inside the packet, and the cofactor of the strictly-interior packet then
      vanishes on the closed disc, which is exactly the field cofactor_ne_zero
      of PacketFactor;
  (4) the nonvanishing hypothesis is load-bearing: for H identically zero every
      order is infinite, so no finite packet exists;
  (5) the residue theorem for one simple pole on a small circle about itself,
      circleIntegral_of_simplePole, which is the bridge between the residues
      Deformation.lean produces and the small circles eq:app-packet-extraction is
      written in -- with its own failure mode, a second pole inside the circle;
  (6) the rank-one instance the Lean development proves outright: the small
      circle about a simple zero of H_p evaluates the Andreief integrand to
      2 pi i zeta^{-n-1}/(p f'(zeta)), residue cancellation included;
  (7) the k! of eq:app-andreief: a term vanishing on repeated assignments and
      invariant under permuting the variables sums over all N^k assignments to
      k! times its sum over the increasing ones.

Test functions are entire and non-elementary enough that the zeros have to be
found rather than read off: H(t) = cos(t) - 3/4 for (1)-(3), and a rational
function with prescribed simple poles for (5) and the rational pencil
H_p = (1-p)C + pA with A = 1 - t/3, C = 1 + t/7, p = 2/5 for (6).  Numerical
work is mpmath at 40 digits; the combinatorial identity (7) is exact rational
arithmetic.
"""

from fractions import Fraction
from itertools import combinations, product

import mpmath as mp
import sympy as sp

mp.mp.dps = 40

TOL = mp.mpf(10) ** (-25)


# ---------------------------------------------------------------------------
# The test function and its packet
# ---------------------------------------------------------------------------

def H(t):
    """Entire, H(0) = 1/4 != 0, zeros at +-arccos(3/4) + 2 pi Z."""
    return mp.cos(t) - mp.mpf(3) / 4


def dH(t):
    return -mp.sin(t)


R_CONTOUR = mp.mpf(3)  # |t| = 3 encloses exactly the two zeros +-arccos(3/4)


def contour_count(f, df, radius, centre=mp.mpc(0, 0)):
    """(2 pi i)^{-1} * oint f'/f, the argument-principle count."""
    integrand = lambda th: (
        df(centre + radius * mp.expj(th)) / f(centre + radius * mp.expj(th))
        * mp.mpc(0, 1) * radius * mp.expj(th)
    )
    return mp.quad(integrand, [0, 2 * mp.pi]) / (2 * mp.pi * mp.mpc(0, 1))


def packet_roots():
    a = mp.acos(mp.mpf(3) / 4)
    return [a, -a]


ROOTS = packet_roots()

# (1) the zeros are where they are claimed, and strictly inside the contour.
for a in ROOTS:
    assert abs(H(a)) < TOL, f"H does not vanish at {a}"
    assert abs(a) < R_CONTOUR, "test root not strictly inside the contour"

count = contour_count(H, dH, R_CONTOUR)
assert abs(count - 2) < mp.mpf(10) ** (-12), f"argument principle count {count} != 2"


# ---------------------------------------------------------------------------
# (1) dividing out one zero: Mathlib's dslope
# ---------------------------------------------------------------------------

def dslope(f, df, a, t):
    """The difference quotient with the removable singularity filled in."""
    if abs(t - a) < mp.mpf(10) ** (-30):
        return df(a)
    return (f(t) - f(a)) / (t - a)


a0 = ROOTS[0]
g0 = lambda t: dslope(H, dH, a0, t)

# H(t) = (t - a0) * g0(t) at every sample point, the root included.
samples = [mp.mpc(2, 1), mp.mpc(-1, mp.mpf(1) / 2), mp.mpc(0, 0), a0, ROOTS[1],
           mp.mpc(mp.mpf(1) / 3, -2)]
for t in samples:
    assert abs(H(t) - (t - a0) * g0(t)) < TOL, f"H != (t - a) * dslope at {t}"

# The filled value is H'(a0): approach it and compare.
for h in [mp.mpf(10) ** (-4), mp.mpf(10) ** (-6), mp.mpf(10) ** (-8)]:
    approach = (H(a0 + h) - H(a0)) / h
    assert abs(approach - dH(a0)) < 10 * h, "dslope does not extend by H'(a)"

# g0 has no zero at a0 (the zero was simple), so the packet loses that root.
assert abs(g0(a0)) > mp.mpf(1) / 10, "the divided function still vanishes at a"
assert abs(g0(ROOTS[1])) < TOL, "the other root of the packet was lost"


# ---------------------------------------------------------------------------
# (2) the order bookkeeping the induction terminates on
# ---------------------------------------------------------------------------

def sym_order(expr, point, max_order=10):
    """Vanishing order of a symbolic expression at a point."""
    for m in range(max_order + 1):
        c = sp.simplify(sp.diff(expr, T, m).subs(T, point))
        if sp.simplify(c) != 0:
            return m
    raise AssertionError("order exceeds max_order: the expression may vanish identically")


def sym_dslope(expr, point):
    """The difference quotient with the removable singularity filled in."""
    return sp.simplify(sp.cancel(sp.simplify((expr - expr.subs(T, point)) / (T - point))))


# A root of multiplicity three, to see the order drop one at a time.  Exact
# arithmetic: a numerically defined difference quotient loses the digits a
# Taylor coefficient of order three needs.
T = sp.symbols("T")
B = sp.Rational(1, 5)
F3 = (T - B) ** 3 * (sp.exp(T) + 2)

assert sym_order(F3, B) == 3, "test function does not have a triple root"

cur = F3
for expected in (3, 2, 1):
    assert sym_order(cur, B) == expected, "order bookkeeping drifted"
    prev = cur
    cur = sym_dslope(prev, B)
    # ord_a drops by exactly one
    assert sym_order(cur, B) == expected - 1, "ord_a(dslope f a) != ord_a(f) - 1"
    # and orders elsewhere are untouched: both are nonzero at the same points
    for c in [sp.Integer(1), sp.Rational(-2, 3), sp.I]:
        assert sym_order(prev, c) == sym_order(cur, c) == 0, "order moved at b != a"

assert sym_order(cur, B) == 0, "the packet was not exhausted after three divisions"

# The measure the Lean induction runs on: total multiplicity inside |t| = R.
# Both zeros of H are simple, so it is 2, and dividing out a0 leaves 1.
for a in ROOTS:
    assert abs(H(a)) < TOL and abs(dH(a)) > mp.mpf(1) / 10, "test zero is not simple"
assert abs(g0(a0)) > mp.mpf(1) / 10, "a0 is still a zero after division"
assert abs(g0(ROOTS[1])) < TOL, "a1 stopped being a zero"
assert abs(mp.diff(g0, ROOTS[1])) > mp.mpf(1) / 100, "a1 stopped being a simple zero"
# total multiplicity 2 before, 1 after: the induction measure drops by one.


# ---------------------------------------------------------------------------
# (3) a zero on the contour breaks the cofactor
# ---------------------------------------------------------------------------
# H_edge has a simple zero at t = 1, strictly inside, and one exactly on the
# contour |t| = R.  The packet of exists_packetFactor lists only the strictly
# interior zeros, so the cofactor keeps the edge zero and vanishes on the closed
# disc: the field cofactor_ne_zero of PacketFactor fails.

A_IN = mp.mpf(1)
H_edge = lambda t: (t - R_CONTOUR) * (t - A_IN)
W_in = lambda t: t - A_IN            # the packet with |a| < r
U_edge = lambda t: H_edge(t) / W_in(t)

for t in [mp.mpc(2, 1), mp.mpc(-1, mp.mpf(1) / 2), mp.mpc(0, 0)]:
    assert abs(H_edge(t) - W_in(t) * U_edge(t)) < TOL, "edge factorization is wrong"
assert abs(U_edge(R_CONTOUR)) < TOL, "the cofactor does not carry the edge zero"
assert abs(R_CONTOUR) <= R_CONTOUR, "the edge zero is in the closed disc"
# It is also the failure of ne_zero_of_norm_eq: H_edge vanishes on the contour.
grid = [R_CONTOUR * mp.expj(2 * mp.pi * j / 720) for j in range(720)]
assert min(abs(H_edge(t)) for t in grid) < mp.mpf(1) / 10, "no zero found on the contour"
# Enlarging the packet to swallow the edge zero is not open to the structure:
# root_mem_ball asks for |a| < r, which the edge zero fails.
assert not abs(R_CONTOUR) < R_CONTOUR


# ---------------------------------------------------------------------------
# (4) the identically zero function has no finite packet
# ---------------------------------------------------------------------------
# analyticOrderAt is infinite at every point, so no finite list of roots carries
# the zeros: this is the hypothesis f != 0 of exists_packetFactor.

try:
    sym_order(sp.Integer(0) * T, sp.Integer(0), max_order=12)
except AssertionError:
    pass
else:  # pragma: no cover -- reached only if a nonzero derivative is found
    raise AssertionError("the zero function reported a finite vanishing order")

# and the order IS finite for the test symbol at every point of the packet,
# which is what makes the induction measure a natural number.
for a in [sp.Integer(0), B, sp.Rational(3, 7)]:
    assert sym_order(F3, a) <= 3, "the test symbol has an unexpectedly high order"


# ---------------------------------------------------------------------------
# (5) the residue on a small circle about a simple pole
# ---------------------------------------------------------------------------

W_POLE = mp.mpc(mp.mpf(1) / 2, mp.mpf(1) / 3)
FAR_POLE = mp.mpc(-2, 1)
RES_NUM = lambda z: mp.exp(z) + 3


def g_pole(z):
    return RES_NUM(z) / ((z - W_POLE) * (z - FAR_POLE))


def circle_integral(f, centre, radius):
    integrand = lambda th: (
        f(centre + radius * mp.expj(th)) * mp.mpc(0, 1) * radius * mp.expj(th)
    )
    return mp.quad(integrand, [0, 2 * mp.pi])


residue = RES_NUM(W_POLE) / (W_POLE - FAR_POLE)
# the residue as the Lean hypothesis states it: lim (z - w) g(z)
for h in [mp.mpf(10) ** (-6), mp.mpf(10) ** (-9)]:
    approach = (W_POLE + h - W_POLE) * g_pole(W_POLE + h)
    assert abs(approach - residue) < 100 * h, "the pole is not simple with that residue"

for eps in [mp.mpf(1) / 10, mp.mpf(1) / 4, mp.mpf(1) / 2]:
    val = circle_integral(g_pole, W_POLE, eps)
    assert abs(val - 2 * mp.pi * mp.mpc(0, 1) * residue) < mp.mpf(10) ** (-20), (
        f"small circle of radius {eps} does not give 2 pi i * residue"
    )

# Failure mode: with a second pole inside the small circle the value is the sum,
# so the punctured-disc regularity hypothesis is load-bearing.
NEAR_POLE = W_POLE + mp.mpf(1) / 20
g_two = lambda z: RES_NUM(z) / ((z - W_POLE) * (z - NEAR_POLE))
res_w = RES_NUM(W_POLE) / (W_POLE - NEAR_POLE)
res_n = RES_NUM(NEAR_POLE) / (NEAR_POLE - W_POLE)
val_two = circle_integral(g_two, W_POLE, mp.mpf(1) / 4)
assert abs(val_two - 2 * mp.pi * mp.mpc(0, 1) * (res_w + res_n)) < mp.mpf(10) ** (-18)
assert abs(val_two - 2 * mp.pi * mp.mpc(0, 1) * res_w) > mp.mpf(1) / 10, (
    "a second pole inside the small circle must break the single-residue value"
)

# The deformation in the small-circle form DeformStep is written in:
#   oint_rho g = oint_R g - sum_i oint_{|z - a_i| = eps} g
RHO, RBIG, EPS = mp.mpf(1) / 4, mp.mpf(4), mp.mpf(1) / 8
POLES = [mp.mpc(1, 0), mp.mpc(-1, mp.mpf(1) / 2), mp.mpc(0, 2)]
g_many = lambda z: mp.exp(z) / mp.fprod([z - q for q in POLES])
for q in POLES:
    assert RHO < abs(q) < RBIG, "test pole is not inside the annulus"
lhs = circle_integral(g_many, mp.mpc(0, 0), RHO)
rhs = circle_integral(g_many, mp.mpc(0, 0), RBIG) - sum(
    circle_integral(g_many, q, EPS) for q in POLES
)
assert abs(lhs - rhs) < mp.mpf(10) ** (-18), "small-circle deformation identity failed"


# The rank-one instance the Lean development proves outright: the small circle
# about a simple zero zeta of H_p evaluates the Andreief integrand of
# eq:app-andreief, whose k = 1 Vandermonde factor is empty, to
#   2 pi i * zeta^{-n-1} / (p f'(zeta)),
# the residue cancellation eq:app-residue-cancellation having turned
# C(zeta)/H_p'(zeta) into 1/(p f'(zeta)).  A sign or a factor lost in that
# cancellation would show here.
P_PAR = mp.mpf(2) / 5
A_poly = lambda t: 1 - t / 3          # A(t), A(0) = 1
C_poly = lambda t: 1 + t / 7          # C(t), C(0) = 1
dA = lambda t: -mp.mpf(1) / 3
dC = lambda t: mp.mpf(1) / 7
Hp = lambda t: (1 - P_PAR) * C_poly(t) + P_PAR * A_poly(t)
dHp = lambda t: (1 - P_PAR) * dC(t) + P_PAR * dA(t)
ZETA_1 = mp.findroot(Hp, mp.mpf(5))
assert abs(Hp(ZETA_1)) < TOL and abs(ZETA_1) > 1, "rank-one test root is wrong"
assert abs(dHp(ZETA_1)) > mp.mpf(1) / 100, "rank-one test root is not simple"

N_EXP = 3
integrand_1 = lambda z: z ** (-N_EXP - 1) * (C_poly(z) / Hp(z))
# f = A/C and f' from the quotient rule
f_prime = lambda t: (dA(t) * C_poly(t) - A_poly(t) * dC(t)) / C_poly(t) ** 2
root_term_1 = ZETA_1 ** (-N_EXP - 1) / (P_PAR * f_prime(ZETA_1))
for eps in [mp.mpf(1) / 20, mp.mpf(1) / 8]:
    val = circle_integral(integrand_1, ZETA_1, eps)
    assert abs(val - 2 * mp.pi * mp.mpc(0, 1) * root_term_1) < mp.mpf(10) ** (-18), (
        "rank-one small circle does not evaluate to 2 pi i * rootTerm"
    )
# the cancellation itself, C(zeta)/H_p'(zeta) = 1/(p f'(zeta))
assert abs(C_poly(ZETA_1) / dHp(ZETA_1) - 1 / (P_PAR * f_prime(ZETA_1))) < TOL, (
    "eq:app-residue-cancellation failed on the test symbol"
)


# ---------------------------------------------------------------------------
# (6) the k! regrouping of the all-residue term
# ---------------------------------------------------------------------------

K, N = 3, 5
ZETA = [Fraction(2 + j, 3 + 2 * j) for j in range(N)]  # distinct, nonzero
WEIGHT = [Fraction(1 + j, 4 + j) for j in range(N)]


def vandermonde_sq(vals):
    out = Fraction(1)
    for i in range(len(vals)):
        for j in range(i + 1, len(vals)):
            out *= (vals[j] - vals[i]) ** 2
    return out


def root_term(v):
    """Vanishes on repeated assignments, invariant under permuting variables."""
    vals = [ZETA[i] for i in v]
    out = vandermonde_sq(vals)
    for i in v:
        out *= WEIGHT[i]
    return out


all_sum = sum(root_term(v) for v in product(range(N), repeat=K))
increasing_sum = sum(root_term(v) for v in combinations(range(N), K))
factorial = Fraction(6)  # 3!
assert all_sum == factorial * increasing_sum, (
    "sum over all assignments != k! * sum over increasing selections"
)

# The two facts that make the regrouping work, checked separately.
for v in product(range(N), repeat=K):
    if len(set(v)) < K:
        assert root_term(v) == 0, f"repeated assignment {v} did not vanish"
from itertools import permutations  # noqa: E402

for v in combinations(range(N), K):
    for w in permutations(v):
        assert root_term(w) == root_term(v), "the term is not permutation invariant"

print("verify_lean_local_factor.py: PASS")
