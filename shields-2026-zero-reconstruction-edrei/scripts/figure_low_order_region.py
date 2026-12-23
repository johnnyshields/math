r"""Paper section 4.5 (Low-order obstructions) -- subsec:scalar-loworder,
eq:first-Schur-obstruction, prop:app-automatic-block.  The figure itself,
fig:low-order-region, is drawn in app:spectral-tests.

Every claim the low-order region figure and its caption make.  In the
(m_1, m_2) plane the Hausdorff conditions on a probability measure on [0,1]
cut out the band

    m_1^2 <= m_2 <= m_1                                   (H)

(the left inequality is the variance inequality, the right is p^2 <= p), and
eq:first-Schur-obstruction adds the dual pair

    2 S_(3)   = 3 m_1^2 - m_2            >= 0             (S)
    2 S_(1^3) = 2 - 4 m_1 + 3 m_1^2 - m_2 >= 0            (S^vee)

This script verifies:

  (1) (S) and (S^vee) are exchanged by the Edrei reflection m_1 -> 1 - m_1,
      m_2 -> 1 - 2 m_1 + m_2, which is the moment action of
      (p -> 1-p)_# of cor:tau-duality;
  (2) (S) bites exactly on 0 < m_1 < 1/3 and (S^vee) exactly on 2/3 < m_1 < 1,
      the crossings being where 3 m_1^2 = m_1 and 2 - 4 m_1 + 3 m_1^2 = m_1;
  (3) the admissible region is nonempty for every m_1 in [0,1], so the figure
      shows two wedges removed from a band, not a disconnected set;
  (4) the removed wedges are genuinely nonempty -- a witness moment pair
      satisfying (H) but violating (S) exists, so the Hausdorff conditions
      alone do not cut out the spectral image;
  (5) the Bernoulli family mu_t = (1-t)delta_0 + t delta_1 of lem:app-Bernoulli
      traverses the lower boundary m_2 = m_1^2 ... it has m_j = t for all
      j >= 1, so it sits on m_2 = m_1, the *upper* boundary, and its
      S_(3) = t(3t-1)/2 changes sign at t = 1/3, which is exactly where (S)
      meets that boundary.

Emits the TikZ coordinates the figure draws.
"""
import sympy as sp

m1, m2, t = sp.symbols('m1 m2 t', real=True)

lower = m1 ** 2                                  # variance inequality
upper_H = m1                                     # p^2 <= p
S = 3 * m1 ** 2 - m2                             # 2 S_(3)
Sv = 2 - 4 * m1 + 3 * m1 ** 2 - m2               # 2 S_(1^3)

# (1) reflection duality -----------------------------------------------------
refl = {m1: 1 - m1, m2: 1 - 2 * m1 + m2}
assert sp.simplify(S.subs(refl, simultaneous=True) - Sv) == 0, \
    "reflection must carry S_(3) to S_(1^3)"
assert sp.simplify(Sv.subs(refl, simultaneous=True) - S) == 0, \
    "reflection must be an involution on the dual pair"
# the band (H) is reflection-invariant
assert sp.simplify((m2 - lower).subs(refl, simultaneous=True) - (m2 - lower)) == 0, \
    "the variance inequality must be reflection-invariant"
assert sp.simplify((upper_H - m2).subs(refl, simultaneous=True) - (upper_H - m2)) == 0, \
    "m_2 <= m_1 must be reflection-invariant"

# (2) where each cut bites ---------------------------------------------------
cross_S = sorted(sp.solve(sp.Eq(3 * m1 ** 2, m1), m1))
assert cross_S == [0, sp.Rational(1, 3)], f"S meets m_2=m_1 at 0,1/3; got {cross_S}"
cross_Sv = sorted(sp.solve(sp.Eq(2 - 4 * m1 + 3 * m1 ** 2, m1), m1))
assert cross_Sv == [sp.Rational(2, 3), 1], f"S^vee meets m_2=m_1 at 2/3,1; got {cross_Sv}"

def upper(x):
    """Least upper bound on m_2 at m_1 = x under (H), (S), (S^vee)."""
    return min(x, 3 * x ** 2, 2 - 4 * x + 3 * x ** 2)

for x in [sp.Rational(k, 24) for k in range(1, 24)]:
    u_, l_ = upper(x), x ** 2
    assert u_ >= l_, f"region empty at m_1={x}"                       # (3)
    if x < sp.Rational(1, 3):
        assert u_ == 3 * x ** 2, f"S must be the active bound at m_1={x}"
    elif x > sp.Rational(2, 3):
        assert u_ == 2 - 4 * x + 3 * x ** 2, f"S^vee must be active at m_1={x}"
    else:
        assert u_ == x, f"neither cut should bite at m_1={x}"

# (4) the removed wedge is nonempty ------------------------------------------
xw = sp.Rational(1, 5)
mid = (3 * xw ** 2 + xw) / 2                     # strictly between 3m_1^2 and m_1
assert xw ** 2 <= mid <= xw, "witness must satisfy the Hausdorff band"
assert S.subs({m1: xw, m2: mid}) < 0, "witness must violate the first Schur test"

# (5) the Bernoulli family sits on the upper boundary ------------------------
# lem:app-Bernoulli: mu_t has m_j = t for every j >= 1
S3_bern = sp.simplify((3 * t ** 2 - t) / 2)      # 2S_(3)/2 at m_1 = m_2 = t
assert sp.simplify(S3_bern - t * (3 * t - 1) / 2) == 0, \
    "Bernoulli S_(3) must be t(3t-1)/2 as in eq:app-Bernoulli-table"
assert sp.solve(sp.Eq(S3_bern, 0), t) == [0, sp.Rational(1, 3)], \
    "Bernoulli S_(3) must change sign exactly at t = 1/3"

print("ALL CHECKS PASS")
print()
# The lower boundary is a smooth parabola, so it is sampled finely.  The upper
# envelope is piecewise -- 3m^2, then m, then 2-4m+3m^2 -- and its junctions at
# 1/3 and 2/3 are genuine corners, verified above; they are hit exactly so that
# denser sampling removes the sampling cusps without rounding off the real ones.
def fm(x, y):
    return f"({float(x):.4f},{float(y):.4f})"

NLOW = 96
low = [fm(sp.Rational(i, NLOW), sp.Rational(i, NLOW) ** 2) for i in range(NLOW + 1)]

M = 32
third, twothird = sp.Rational(1, 3), sp.Rational(2, 3)
env = [fm(sp.Rational(i, 3 * M), 3 * sp.Rational(i, 3 * M) ** 2) for i in range(M + 1)]
assert env[-1] == fm(third, third), "left junction must land exactly on 1/3"
env += [fm(twothird, twothird)]
for i in range(1, M + 1):
    x = twothird + sp.Rational(i, 3 * M)
    env += [fm(x, 2 - 4 * x + 3 * x ** 2)]
assert env[-1] == fm(1, 1), "envelope must end at (1,1)"

print(f"lower boundary m_2 = m_1^2 ({len(low)} pts):")
print("  " + " ".join(low))
print()
print(f"upper envelope, corners at 1/3 and 2/3 ({len(env)} pts):")
print("  " + " ".join(env))
print()
print("Hausdorff upper m_2 = m_1: (0.0000,0.0000) (1.0000,1.0000)")
