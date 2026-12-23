"""Quantitative stability of the reconstructed germ in Wasserstein distance.

Paper section: §4 (`sec:scalar-characterization`), `subsec:scalar-topology`.
Result checked: `cor:W1-stability`, display \\eqref{eq:W1-stability},

    sup_{|u| <= r0} |f_mu(u) - f_nu(u)|  <=  (2/25) * W_1(mu, nu),      r0 < 1/12,

for probability measures mu, nu on [0,1], with the absolute constant 2/25 and
every r0 < 1/12.  Supporting displays: \\eqref{eq:absolute-radius} (the 11/25
univalence constant on |w| <= 1/6) and \\eqref{eq:Xi-mu} (Xi_nu = w exp L_nu).

Two independent routes:
  Route A rebuilds the analytic chain constant by constant --- the 11/25 radius
  constant, the Lipschitz-1/5 bound on p |-> -log(1-wp), the e^{|L|} <= 6/5
  segment bound, and the factor 2 from inverting Xi --- and confirms their
  product is 2/25.
  Route B ignores the chain and tests the inequality end to end on multi-atom
  measures, inverting Xi numerically by root-finding and computing W_1 from the
  CDF integral, so a wrong constant in Route A cannot hide behind it.

mpmath only, 40 digits.
"""
import mpmath as mp

mp.mp.dps = 40

r = mp.mpf(1) / 6          # radius on which Xi is univalent
r0 = mp.mpf(1) / 12        # bound for the target disk; r0 < 1/12 is the hypothesis
C = mp.mpf(2) / 25         # claimed absolute constant

TOL = mp.mpf(10) ** -30


def L(w, atoms):
    """Exponent of eq:Xi-mu: L_nu(w) = -int log(1-wp) dnu(p)."""
    return -sum(m * mp.log(1 - w * p) for p, m in atoms)


def Xi(w, atoms):
    """eq:Xi-mu."""
    return w * mp.exp(L(w, atoms))


def eta(u, atoms):
    """Compositional inverse of Xi at u, the branch with |eta| <= 1/6."""
    w = mp.findroot(lambda z: Xi(z, atoms) - u, u)
    assert abs(w) <= r + TOL, ("inverse left the univalence disk", w)
    # Pin eta to the actual inverse.  Without this the bound below is satisfied
    # by any map differing from eta by a small amount, so the test would not be
    # about f_mu = 1 - Xi_mu^{<-1>} at all.
    assert abs(Xi(w, atoms) - u) <= TOL * max(1, abs(u)), \
        ("Xi(eta(u)) != u", u, w, Xi(w, atoms))
    return w


def f_mu(u, atoms):
    """subsec:scalar-logderivative: f_mu = 1 - eta_mu."""
    return 1 - eta(u, atoms)


def W1(a, b):
    """Kantorovich-Rubinstein distance on [0,1] via int_0^1 |F_a - F_b| dx.

    Exact for atomic measures: the CDFs are piecewise constant, so the integral
    is a finite sum over the intervals cut out by the atom locations.
    """
    pts = sorted({p for p, _ in a} | {p for p, _ in b} | {mp.mpf(0), mp.mpf(1)})

    def cdf(atoms, x):
        return sum(m for p, m in atoms if p <= x)

    total = mp.mpf(0)
    for lo, hi in zip(pts, pts[1:]):
        mid = (lo + hi) / 2
        total += abs(cdf(a, mid) - cdf(b, mid)) * (hi - lo)
    return total


# ---------------------------------------------------------------- Route A
# 1. eq:absolute-radius: |Xi'(w) - 1| <= r/(1-r) + r/(1-r)^2 = 11/25 on |w| <= r.
radius_const = r / (1 - r) + r / (1 - r) ** 2
assert mp.almosteq(radius_const, mp.mpf(11) / 25, rel_eps=TOL), radius_const
assert radius_const < mp.mpf(1) / 2, "univalence needs 11/25 < 1/2"
# Re Xi' >= 1 - 11/25 = 14/25 > 1/2 is what supplies the factor 2 below.
assert 1 - radius_const > mp.mpf(1) / 2, "Re Xi' > 1/2 fails"

# 2. |Xi_nu(w) - w| <= 1/12 on |w| <= r, so the target disk is |u| < 1/12.
assert radius_const * r <= mp.mpf(1) / 12 + TOL

# 3. p |-> -log(1-wp) is complex-Lipschitz-1/5 in p on [0,1] for |w| <= r:
#    its p-derivative is w/(1-wp), of modulus at most r/(1-r) = 1/5.
lip_analytic = r / (1 - r)
assert mp.almosteq(lip_analytic, mp.mpf(1) / 5, rel_eps=TOL), lip_analytic
lip_sampled = max(
    abs(w / (1 - w * p))
    for w in (r * mp.exp(1j * mp.mpf(k) / 240 * 2 * mp.pi) for k in range(240))
    for p in (mp.mpf(k) / 60 for k in range(61))
)
assert lip_sampled <= lip_analytic + TOL, (lip_sampled, lip_analytic)

# 4. |L_nu| <= -log(1-r) = log(6/5), so the segment bound on exp is 6/5.
seg = mp.exp(-mp.log(1 - r))
assert mp.almosteq(seg, mp.mpf(6) / 5, rel_eps=TOL), seg
#    Check the |L_nu| bound itself against the measures used below, not just
#    against the geometric series that proves it.
for atoms in ([(mp.mpf(1), mp.mpf(1))], [(mp.mpf(1) / 2, mp.mpf(1))]):
    worst_L = max(
        abs(L(r * mp.exp(1j * mp.mpf(k) / 240 * 2 * mp.pi), atoms)) for k in range(240)
    )
    assert worst_L <= -mp.log(1 - r) + TOL, (worst_L, -mp.log(1 - r))

# 5. The chain: |w| * (6/5) * (1/5) at |w| <= r bounds sup|Xi_mu - Xi_nu| by
#    (1/25) W_1, and inverting Xi costs the factor 2.
chain = 2 * r * seg * lip_analytic
assert mp.almosteq(chain, C, rel_eps=TOL), (chain, C)
assert mp.almosteq(r * seg * lip_analytic, mp.mpf(1) / 25, rel_eps=TOL)
print("Route A: analytic constant =", mp.nstr(chain, 12), "= 2/25 =", mp.nstr(C, 12))

# ---------------------------------------------------------------- Route B
# End-to-end, on measures with several atoms.  r0 is taken at the boundary value
# 1/12 minus a margin, the worst admissible case.
r0_test = r0 - mp.mpf(1) / 10000

MEASURES = [
    [(mp.mpf(0), mp.mpf(1))],
    [(mp.mpf(1), mp.mpf(1))],
    [(mp.mpf(1) / 2, mp.mpf(1))],
    [(mp.mpf(0), mp.mpf(1) / 2), (mp.mpf(1), mp.mpf(1) / 2)],
    [(mp.mpf(1) / 4, mp.mpf(1) / 3), (mp.mpf(3) / 4, mp.mpf(2) / 3)],
    [(mp.mpf(k) / 4, mp.mpf(1) / 5) for k in range(5)],
    [(mp.mpf(1) / 10, mp.mpf(9) / 10), (mp.mpf(1), mp.mpf(1) / 10)],
]
for atoms in MEASURES:
    assert mp.almosteq(sum(m for _, m in atoms), 1, rel_eps=TOL), "not a probability measure"

worst_ratio = mp.mpf(0)
worst_pair = None
for i, a in enumerate(MEASURES):
    for b in MEASURES[i + 1:]:
        d = W1(a, b)
        assert d > 0, "distinct measures at distance zero"
        for k in range(120):
            u = r0_test * mp.exp(1j * mp.mpf(k) / 120 * 2 * mp.pi)
            gap = abs(f_mu(u, a) - f_mu(u, b))
            assert gap <= C * d + TOL, ("bound violated", gap, C * d, a, b)
            if gap / d > worst_ratio:
                worst_ratio, worst_pair = gap / d, (a, b)
print("Route B: worst |f_mu-f_nu|/W_1 over", len(MEASURES), "measures =",
      mp.nstr(worst_ratio, 12), "<= 2/25 =", mp.nstr(C, 12))
assert worst_ratio <= C

# Closed-form anchor for eta, so the tested map is the paper's and not merely
# some Lipschitz map.  For mu = delta_c the exponent is L(w) = -log(1-wc), so
# Xi(w) = w/(1-wc) and eta(u) = u/(1+uc) exactly.
for c in (mp.mpf(0), mp.mpf(1) / 3, mp.mpf(1)):
    atoms = [(c, mp.mpf(1))]
    for k in range(24):
        u = r0_test * mp.exp(1j * mp.mpf(k) / 24 * 2 * mp.pi)
        assert mp.almosteq(eta(u, atoms), u / (1 + u * c), rel_eps=mp.mpf(10) ** -25), \
            ("eta is not the compositional inverse", c, u)
        assert mp.almosteq(f_mu(u, atoms), 1 - u / (1 + u * c), rel_eps=mp.mpf(10) ** -25)
print("eta matches the closed-form inverse u/(1+uc) at three point masses")

# W_1 sanity: point masses are |c-c'| apart, and the CDF route must agree.
assert mp.almosteq(W1([(mp.mpf(1) / 4, mp.mpf(1))], [(mp.mpf(3) / 4, mp.mpf(1))]),
                   mp.mpf(1) / 2, rel_eps=TOL)
assert mp.almosteq(W1([(mp.mpf(0), mp.mpf(1))], [(mp.mpf(1), mp.mpf(1))]), 1, rel_eps=TOL)

# The constant is not attained: 2/25 is a bound, not an equality, so a script
# that silently reproduced the sup would be suspect.
assert worst_ratio < C, "worst observed ratio should be strictly below the bound"

print("PASS")
