r"""The germ stability bound is uniform on the whole open disk |u| < 1/12.

Paper section: 4 (`sec:scalar-characterization`), `subsec:scalar-topology`.
Results probed: `cor:topological-embedding` item (3) and its proof's
\eqref{eq:inverse-comparison}, and `cor:W1-stability` with
\eqref{eq:W1-stability}.

`verify_w1_stability.py` rebuilds the constant chain and tests
\eqref{eq:W1-stability} end to end at one radius, `1/12 - 10^{-4}`.  What is
not settled there is whether the bound is *uniform* as the radius rises to the
boundary or merely true at each fixed radius with a constant that degrades ---
which is exactly what the paper's "for every `r_0 < 1/12`" asserts, and what
the proof's "Fix once and for all an `r_0 < 1/12`" leaves looking like a
choice.  Three things are measured.

  A  The inverse branch survives to the boundary.  For radii `rho` rising
     geometrically to `1/12`, `eta_nu` is single-valued with `|eta_nu| <= 1/6`
     at every sampled point of `|u| = rho`.  Nothing in the construction
     depends on staying a fixed distance inside.

  B  \eqref{eq:inverse-comparison} carries no `r_0`.  The two-sided bound
     `|eta_nu(u) - eta_nu'(u)| <= 2 sup_{|w| <= 1/6} |Xi_nu - Xi_nu'|` is
     tested at every one of those radii; the ratio of the two sides is
     recorded per radius, so a bound that degraded toward the boundary would
     show as a ratio approaching or passing `1`.

  C  The constant `2/25` of \eqref{eq:W1-stability} does not degrade.  The
     worst observed `sup|f_mu - f_nu| / W_1` is recorded as a function of the
     radius; it increases with the radius, as a supremum over a growing disk
     must, and is asserted to stay below `2/25` at every radius including the
     last.  If it approached `2/25` the "for every `r_0`" form would be sharp
     rather than slack; it does not.

  D  Why `1/12` and not more.  The paper's Rouche step needs
     `|Xi_nu(w) - w| < |w - u|` on `|w| = 1/6`, and `|w - u| >= 1/6 - |u|`, so
     the stated bound `|Xi_nu(w) - w| <= 1/12` gives strict inequality exactly
     on `|u| < 1/6 - 1/12 = 1/12`: the open disk is what that constant buys and
     the closed one is not an oversight.  Recorded alongside: on `|w| <= 1/6`
     one has `|L_nu| <= log(6/5)` and hence
     `|Xi_nu(w) - w| = |w| |e^{L_nu} - 1| <= (1/6)(6/5 - 1) = 1/30`,
     which is measured here against the family and is a bound on the *same*
     quantity from data the paper already carries.  It is not asserted as a
     paper claim: it would move the absolute radius, and that is a change to
     the statement rather than a check of it.

mpmath only, 40 digits.
"""

import mpmath as mp

mp.mp.dps = 40

r = mp.mpf(1) / 6                 # univalence radius for Xi
R0 = mp.mpf(1) / 12               # the paper's absolute radius, the open bound
C = mp.mpf(2) / 25                # constant of eq:W1-stability
TOL = mp.mpf(10) ** -30

# Radii rising to 1/12: the last is within 10^{-9} of the boundary.
RADII = [R0 * (1 - mp.mpf(10) ** -m) for m in (1, 2, 3, 5, 7, 9)]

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
    assert mp.almosteq(sum(m for _, m in atoms), 1, rel_eps=TOL), atoms


def L(w, atoms):
    """eq:Xi-mu's exponent L_nu(w) = -int log(1-wp) dnu(p)."""
    return -sum(m * mp.log(1 - w * p) for p, m in atoms)


def Xi(w, atoms):
    return w * mp.exp(L(w, atoms))


def eta(u, atoms):
    """The inverse branch of Xi at u, pinned to the actual inverse."""
    w = mp.findroot(lambda z: Xi(z, atoms) - u, u)
    assert abs(w) <= r + TOL, ("inverse left the univalence disk", w)
    assert abs(Xi(w, atoms) - u) <= TOL * max(1, abs(u)), ("Xi(eta(u)) != u", u, w)
    return w


def f_mu(u, atoms):
    return 1 - eta(u, atoms)


def W1(a, b):
    """int_0^1 |F_a - F_b|, exact for atomic measures."""
    pts = sorted({p for p, _ in a} | {p for p, _ in b} | {mp.mpf(0), mp.mpf(1)})

    def cdf(atoms, x):
        return sum(m for p, m in atoms if p <= x)

    return sum(abs(cdf(a, (lo + hi) / 2) - cdf(b, (lo + hi) / 2)) * (hi - lo)
               for lo, hi in zip(pts, pts[1:]))


def sup_Xi_gap(a, b, samples=180):
    """sup_{|w| <= 1/6} |Xi_a - Xi_b|, on the circle where the max sits."""
    return max(abs(Xi(r * mp.exp(2j * mp.pi * mp.mpf(k) / samples), a)
                   - Xi(r * mp.exp(2j * mp.pi * mp.mpf(k) / samples), b))
               for k in range(samples))


# ------------------------------------------------------------------ A and B
print("A/B  the inverse branch and eq:inverse-comparison, radius by radius")
XI_GAPS = {}
for i, a in enumerate(MEASURES):
    for j, b in enumerate(MEASURES[i + 1:], start=i + 1):
        XI_GAPS[(i, j)] = sup_Xi_gap(a, b)

prev_worst_cmp = None
for rho in RADII:
    assert rho < R0, rho
    worst_eta = mp.mpf(0)
    worst_cmp = mp.mpf(0)
    for i, a in enumerate(MEASURES):
        for k in range(48):
            u = rho * mp.exp(2j * mp.pi * mp.mpf(k) / 48)
            w = eta(u, a)
            assert abs(w) <= r + TOL, ("|eta| exceeded 1/6", rho, i, k, abs(w))
            worst_eta = max(worst_eta, abs(w))
    for (i, j), gap in XI_GAPS.items():
        a, b = MEASURES[i], MEASURES[j]
        for k in range(48):
            u = rho * mp.exp(2j * mp.pi * mp.mpf(k) / 48)
            lhs = abs(eta(u, a) - eta(u, b))
            assert lhs <= 2 * gap + TOL, ("eq:inverse-comparison failed",
                                          rho, i, j, lhs, 2 * gap)
            worst_cmp = max(worst_cmp, lhs / (2 * gap))
    print("     rho = 1/12 * (1 - %s):  max|eta| = %s <= 1/6,"
          "  worst LHS/RHS of eq:inverse-comparison = %s"
          % (mp.nstr(1 - rho / R0, 2), mp.nstr(worst_eta, 8),
             mp.nstr(worst_cmp, 8)))
    assert worst_cmp < 1, ("eq:inverse-comparison became sharp", rho, worst_cmp)
    prev_worst_cmp = worst_cmp

# ---------------------------------------------------------------------- C
print()
print("C  the constant 2/25 of eq:W1-stability, radius by radius")
ratios = []
for rho in RADII:
    worst = mp.mpf(0)
    for i, a in enumerate(MEASURES):
        for j, b in enumerate(MEASURES[i + 1:], start=i + 1):
            d = W1(a, b)
            assert d > 0, (i, j)
            for k in range(48):
                u = rho * mp.exp(2j * mp.pi * mp.mpf(k) / 48)
                gap = abs(f_mu(u, a) - f_mu(u, b))
                assert gap <= C * d + TOL, ("eq:W1-stability failed",
                                            rho, i, j, gap, C * d)
                worst = max(worst, gap / d)
    ratios.append(worst)
    print("     rho = 1/12 * (1 - %s):  worst |f_mu-f_nu|/W_1 = %s  <  2/25 = %s"
          % (mp.nstr(1 - rho / R0, 2), mp.nstr(worst, 12), mp.nstr(C, 12)))
    assert worst < C, ("constant degraded to the bound", rho, worst)

# A supremum over a growing disk is nondecreasing in the radius; the point is
# that it converges to something strictly below 2/25 rather than to 2/25.
for x, y in zip(ratios, ratios[1:]):
    assert y >= x - TOL, ("worst ratio fell as the disk grew", x, y)
assert ratios[-1] < C * mp.mpf("0.9"), \
    ("the bound is nearly attained at the boundary; 'every r_0' would be sharp",
     ratios[-1], C)
print("     nondecreasing in rho and bounded by %s * 2/25 at the boundary,"
      " so 2/25 does not degrade" % mp.nstr(ratios[-1] / C, 4))

# ---------------------------------------------------------------------- D
print()
print("D  why the disk is open at 1/12, and what the same data would give")
# The paper's Rouche margin: 1/6 - |u| against the stated bound 1/12.
assert mp.almosteq(r - R0, R0, rel_eps=TOL), (r - R0, R0)
print("     1/6 - 1/12 = 1/12 exactly, so |Xi_nu(w)-w| <= 1/12 gives the strict"
      " Rouche inequality on |u| < 1/12 and not on |u| = 1/12")
# |L_nu| <= log(6/5) on |w| <= 1/6, already used in cor:W1-stability's proof.
log_bound = -mp.log(1 - r)
assert mp.almosteq(mp.exp(log_bound), mp.mpf(6) / 5, rel_eps=TOL)
sharper = r * (mp.exp(log_bound) - 1)
assert mp.almosteq(sharper, mp.mpf(1) / 30, rel_eps=TOL), sharper
measured = mp.mpf(0)
worst_L = mp.mpf(0)
for atoms in MEASURES:
    for k in range(360):
        w = r * mp.exp(2j * mp.pi * mp.mpf(k) / 360)
        worst_L = max(worst_L, abs(L(w, atoms)))
        measured = max(measured, abs(Xi(w, atoms) - w))
assert worst_L <= log_bound + TOL, (worst_L, log_bound)
assert measured <= sharper + TOL, (measured, sharper)
assert sharper < mp.mpf(11) / 150 < R0, (sharper,)
print("     measured max|L_nu| on |w| = 1/6 = %s <= log(6/5) = %s"
      % (mp.nstr(worst_L, 10), mp.nstr(log_bound, 10)))
print("     measured max|Xi_nu(w)-w| = %s <= (1/6)(6/5-1) = 1/30 = %s < 1/12"
      % (mp.nstr(measured, 10), mp.nstr(sharper, 10)))
print("     recorded only: 1/30 in place of 1/12 would move the absolute radius"
      " to 1/6 - 1/30 = 2/15; that is an edit to the statement, not checked here")

print()
print("PASS")
