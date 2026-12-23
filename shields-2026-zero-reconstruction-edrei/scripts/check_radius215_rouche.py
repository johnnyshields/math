r"""The absolute radius the written estimates deliver is 2/15, not 1/12.

Paper section: 4 (`sec:scalar-characterization`), `subsec:scalar-topology`.
Results probed: the first paragraph of the proof of `cor:topological-embedding`
-- \eqref{eq:absolute-radius}, the drift bound `|Xi_nu(w) - w|` read off it, the
Rouche step, and \eqref{eq:inverse-comparison} -- together with
`cor:W1-stability` and its constant in \eqref{eq:W1-stability}.

Three radii sit on the same page, and this file separates them.

  1/12  = 0.08333   the stated absolute radius;
  7/75  = 0.09333   what \eqref{eq:absolute-radius} alone delivers, by
                    integrating `|Xi_nu' - 1| <= 11/25` along the radius:
                    `|Xi_nu(w) - w| <= 11/150` and `1/6 - 11/150 = 7/75`;
  2/15  = 0.13333   what the bound `|L_nu| <= log(6/5)` of the same paragraph
                    delivers directly: `|Xi_nu(w) - w| = |w| |e^{L_nu} - 1|
                    <= (1/6)(6/5 - 1) = 1/30` and `1/6 - 1/30 = 2/15`.

The stated radius is therefore strictly below what either route gives, and
`1/30` is sharp: it is attained at `nu = delta_1`, `w = 1/6`, which makes `2/15`
the exact Rouche limit for this family of estimates rather than merely a better
bound.

What is measured, over a family of probability measures on `[0,1]`:

  A  the three arithmetic chains, and the ordering `1/12 < 7/75 < 2/15`;
  B  `|Xi_nu(w) - w| <= 1/30` on `|w| <= 1/6`, never violated, and attained to
     full precision at `nu = delta_1`, `w = 1/6`;
  C  the Rouche margin `min_{|w| = 1/6} (|w - u| - |Xi_nu(w) - w|)` as `|u|`
     rises to `2/15`.  It stays positive and equals the floor `2/15 - |u|`, so
     the *open* disk `|u| < 2/15` is available and the margin vanishes exactly
     at the endpoint;
  D  the endpoint `|u| = 2/15`.  The margin is `0` there -- at `nu = delta_1`,
     `u = 2/15`, `w = 1/6` -- so Rouche's strict hypothesis fails, while the
     solution `w = 2/17` still exists.  The endpoint is lost to the method, not
     shown to be false;
  E  the self-map step of the contraction route, which needs no strictness:
     `|u - (Xi_nu(w) - w)| <= 2/15 + 1/30 = 1/6` on `|w| <= 1/6` for every
     `|u| <= 2/15`, non-strict and attained, so the *closed* disk `|u| <= 2/15`
     is available to a fixed-point argument on the closed ball of radius `1/6`;
  F  the inverse branch on that closed disk: `Xi_nu(eta_nu(u)) = u`,
     `|eta_nu| <= 1/6`, the lower bound `|Xi_nu(w_1) - Xi_nu(w_2)| >=
     (14/25)|w_1 - w_2|` that makes it single-valued, and `|f_nu| >= 5/6`;
  G  the constant `2/25` of \eqref{eq:W1-stability} at `r_0 = 2/15`, which does
     not degrade over the enlarged disk.

Nothing here proves a paper claim: a sweep confirms a constant, it does not
prove an estimate.  The arithmetic of A and the sharpness witness of B are what
the conclusion rests on; the rest is corroboration over a family.

mpmath only, 40 digits.
"""

import mpmath as mp

mp.mp.dps = 40

R = mp.mpf(1) / 6                    # univalence radius for Xi
DRIFT_SHARP = mp.mpf(1) / 30         # sharp bound on |Xi_nu(w) - w|
DRIFT_DERIV = mp.mpf(11) / 150       # what integrating 11/25 along the radius gives
R_STATED = mp.mpf(1) / 12            # the radius the paper states
R_DERIV = mp.mpf(7) / 75             # 1/6 - 11/150
R_SHARP = mp.mpf(2) / 15             # 1/6 - 1/30
C_W1 = mp.mpf(2) / 25                # constant of eq:W1-stability
LIP_LOW = mp.mpf(14) / 25            # lower Lipschitz constant for Xi
TOL = mp.mpf(10) ** -30

# Probability measures on [0,1] as lists of (mass, point).  delta_1 is the
# extremal one for every bound below; the rest are there to be beaten by it.
MEASURES = [
    [(mp.mpf(1), mp.mpf(1))],                                        # delta_1
    [(mp.mpf(1), mp.mpf(0))],                                        # delta_0
    [(mp.mpf(1), mp.mpf(1) / 2)],
    [(mp.mpf(1), mp.mpf(9) / 10)],
    [(mp.mpf(1) / 2, mp.mpf(0)), (mp.mpf(1) / 2, mp.mpf(1))],
    [(mp.mpf(1) / 3, mp.mpf(1) / 4), (mp.mpf(2) / 3, mp.mpf(1))],
    [(mp.mpf(1) / 10, mp.mpf(j) / 9) for j in range(10)],            # discrete uniform
    [(mp.mpf(1) / 10, 1 - (mp.mpf(j) / 9) ** 2) for j in range(10)], # massed near 1
]


def L(w, nu):
    """The exponent L_nu(w) = -int log(1 - wp) dnu(p) of eq:Xi-mu."""
    return -sum(m * mp.log(1 - w * p) for m, p in nu)


def Xi(w, nu):
    """The Kerov transform Xi_nu(w) = w exp(L_nu(w))."""
    return w * mp.exp(L(w, nu))


def dXi(w, nu):
    """Xi_nu'(w) = e^{L}(1 + w L'), with L'(w) = int p/(1-wp) dnu(p)."""
    dL = sum(m * p / (1 - w * p) for m, p in nu)
    return mp.exp(L(w, nu)) * (1 + w * dL)


def circle(rho, n):
    return [rho * mp.exp(2j * mp.pi * mp.mpf(k) / n) for k in range(n)]


def disk(n_ang, n_rad):
    """Sample points of |w| <= 1/6, boundary included."""
    pts = [mp.mpc(0)]
    for i in range(1, n_rad + 1):
        pts.extend(circle(R * mp.mpf(i) / n_rad, n_ang))
    return pts


def W1(nu1, nu2):
    """W_1(nu1, nu2) = int_0^1 |F_1 - F_2| for measures on [0,1]."""
    pts = sorted({p for _, p in nu1} | {p for _, p in nu2} | {mp.mpf(0), mp.mpf(1)})
    total = mp.mpf(0)
    for a, b in zip(pts, pts[1:]):
        f1 = sum(m for m, p in nu1 if p <= a)
        f2 = sum(m for m, p in nu2 if p <= a)
        total += abs(f1 - f2) * (b - a)
    return total


def eta(u, nu):
    """The Banach iterate w <- u - (Xi_nu(w) - w); its fixed point solves Xi_nu(w) = u."""
    w = mp.mpc(0)
    for _ in range(400):
        w_next = u - (Xi(w, nu) - w)
        if abs(w_next - w) < mp.mpf(10) ** -35:
            return w_next
        w = w_next
    raise AssertionError(("the Banach iteration did not converge", u, nu))


# ------------------------------------------------------------------------ A
print("A  the three radii on the page")

log65 = -mp.log(1 - R)
assert mp.almosteq(log65, mp.log(mp.mpf(6) / 5), rel_eps=TOL), log65
assert mp.almosteq(mp.exp(log65) - 1, mp.mpf(1) / 5, rel_eps=TOL)
assert mp.almosteq(R * (mp.exp(log65) - 1), DRIFT_SHARP, rel_eps=TOL)
assert mp.almosteq(R - DRIFT_SHARP, R_SHARP, rel_eps=TOL)
print("     |L_nu| <= -log(1-1/6) = log(6/5) = %s" % mp.nstr(log65, 12))
print("     |e^L - 1| <= e^{log(6/5)} - 1 = 1/5, so |Xi_nu(w)-w| <= (1/6)(1/5)"
      " = 1/30 = %s" % mp.nstr(DRIFT_SHARP, 12))
print("     Rouche limit 1/6 - 1/30 = 2/15 = %s" % mp.nstr(R_SHARP, 12))

assert mp.almosteq(R * mp.mpf(11) / 25, DRIFT_DERIV, rel_eps=TOL)
assert mp.almosteq(R - DRIFT_DERIV, R_DERIV, rel_eps=TOL)
print("     derivative route: (11/25)(1/6) = 11/150 and 1/6 - 11/150 = 7/75 ="
      " %s" % mp.nstr(R_DERIV, 12))

assert R_STATED < R_DERIV < R_SHARP, (R_STATED, R_DERIV, R_SHARP)
assert mp.almosteq(R - R_STATED, R_STATED, rel_eps=TOL)
assert DRIFT_SHARP < DRIFT_DERIV < R_STATED, (DRIFT_SHARP, DRIFT_DERIV)
print("     1/12 < 7/75 < 2/15: the stated radius is below both routes, and"
      " 1/6 - 1/12 = 1/12 is what fixes it")
print("     ratio 2/15 : 1/12 = %s" % mp.nstr(R_SHARP / R_STATED, 8))

# ------------------------------------------------------------------------ B
print()
print("B  |Xi_nu(w) - w| <= 1/30 on |w| <= 1/6, and 1/30 is attained")

worst_drift = mp.mpf(0)
worst_L = mp.mpf(0)
worst_at = None
for nu in MEASURES:
    for w in disk(180, 4):
        worst_L = max(worst_L, abs(L(w, nu)))
        d = abs(Xi(w, nu) - w)
        if d > worst_drift:
            worst_drift, worst_at = d, w
assert worst_L <= log65 + TOL, (worst_L, log65)
assert worst_drift <= DRIFT_SHARP + TOL, (worst_drift, DRIFT_SHARP)
print("     max|L_nu| over the family = %s <= log(6/5)" % mp.nstr(worst_L, 14))
print("     max|Xi_nu(w)-w|           = %s <= 1/30" % mp.nstr(worst_drift, 14))
assert mp.almosteq(worst_drift, DRIFT_SHARP, rel_eps=mp.mpf(10) ** -25), worst_drift
assert worst_at.real > 0 and abs(worst_at.imag) < TOL, worst_at

# the witness on its own, exactly: Xi_{delta_1}(w) = w/(1-w)
delta1 = MEASURES[0]
w_star = mp.mpc(R)
assert mp.almosteq(Xi(w_star, delta1), w_star / (1 - w_star), rel_eps=TOL)
assert mp.almosteq(abs(Xi(w_star, delta1) - w_star), DRIFT_SHARP, rel_eps=TOL)
print("     attained at nu = delta_1, w = 1/6, where Xi = 1/5 and |Xi - w| ="
      " 1/5 - 1/6 = 1/30 exactly, so the bound is sharp")

# ------------------------------------------------------------------------ C
print()
print("C  the Rouche margin as |u| rises to 2/15")

# The extremal w sits at angle 0 and the u grid divides the w grid, so the
# discrete minimum below is attained at the exact extremal configuration.
CIRC = [(w, [abs(Xi(w, nu) - w) for nu in MEASURES]) for w in circle(R, 120)]

for rho in [R_SHARP * (1 - mp.mpf(10) ** -m) for m in (1, 2, 4, 8)]:
    margin = None
    for u in circle(rho, 24):
        for w, drifts in CIRC:
            gap = abs(w - u)
            for d in drifts:
                if margin is None or gap - d < margin:
                    margin = gap - d
    floor = R_SHARP - rho
    assert margin > 0, ("the margin vanished strictly inside 2/15", rho, margin)
    assert margin >= floor - TOL, (margin, floor)
    assert margin <= floor + mp.mpf(10) ** -20, (margin, floor)
    print("     |u| = 2/15(1 - %s):  min margin = %s   (floor 2/15 - |u| = %s)"
          % (mp.nstr(1 - rho / R_SHARP, 2), mp.nstr(margin, 10), mp.nstr(floor, 10)))
print("     the margin is exactly 2/15 - |u|, positive throughout the open disk")

# ------------------------------------------------------------------------ D
print()
print("D  the endpoint |u| = 2/15")

u_end = mp.mpc(R_SHARP)
assert mp.almosteq(abs(w_star - u_end), DRIFT_SHARP, rel_eps=TOL)
margin_end = abs(w_star - u_end) - abs(Xi(w_star, delta1) - w_star)
assert abs(margin_end) < TOL, margin_end
print("     nu = delta_1, u = 2/15, w = 1/6:  |w - u| = 1/30 = |Xi_nu(w) - w|,"
      " margin = %s" % mp.nstr(margin_end, 6))
print("     Rouche needs strict inequality, so the closed endpoint is not"
      " available to that argument")

worst_end = None
for u in circle(R_SHARP, 24):
    for w, drifts in CIRC:
        gap = abs(w - u)
        for d in drifts:
            if worst_end is None or gap - d < worst_end:
                worst_end = gap - d
assert worst_end >= -TOL, ("the drift exceeded |w-u| at the endpoint", worst_end)
print("     no configuration on |u| = 2/15 gives a negative margin: min = %s,"
      " so the failure is equality, not reversal" % mp.nstr(worst_end, 6))

w_end = mp.mpf(2) / 17
assert mp.almosteq(Xi(mp.mpc(w_end), delta1), u_end, rel_eps=TOL)
assert w_end < R, (w_end, R)
print("     yet Xi_{delta_1}(2/17) = 2/15 with 2/17 = %s < 1/6, so the endpoint"
      " is lost to the method and not to the conclusion" % mp.nstr(w_end, 10))

# ------------------------------------------------------------------------ E
print()
print("E  the self-map step on the closed disk |u| <= 2/15")

U_END = circle(R_SHARP, 24)
worst_self = mp.mpf(0)
for w, _ in CIRC:
    for i, nu in enumerate(MEASURES):
        drift = Xi(w, nu) - w
        for u in U_END:
            worst_self = max(worst_self, abs(u - drift))
assert worst_self <= R + TOL, ("the closed ball is not preserved", worst_self, R)
print("     max|u - (Xi_nu(w) - w)| over |u| <= 2/15, |w| = 1/6 = %s <= 1/6"
      % mp.nstr(worst_self, 14))

drift_star = Xi(w_star, delta1) - w_star
assert mp.almosteq(abs(-R_SHARP - drift_star), R, rel_eps=TOL)
assert mp.almosteq(R_SHARP + DRIFT_SHARP, R, rel_eps=TOL)
print("     attained: u = -2/15 against Xi_{delta_1}(1/6) - 1/6 = 1/30 gives"
      " 2/15 + 1/30 = 1/6 exactly")
print("     a self-map of the CLOSED ball of radius 1/6 asks for exactly that"
      " non-strict inequality, so |u| <= 2/15 is available to a fixed point")

worst_dXi = mp.mpf(0)
for nu in MEASURES:
    for w in disk(120, 3):
        worst_dXi = max(worst_dXi, abs(dXi(w, nu) - 1))
assert worst_dXi <= mp.mpf(11) / 25 + TOL, (worst_dXi,)
assert worst_dXi < mp.mpf(1) / 2, worst_dXi
print("     max|Xi_nu'(w) - 1| = %s <= 11/25 < 1/2, unchanged: neither the"
      " contraction constant nor Re Xi_nu' > 1/2 involves u"
      % mp.nstr(worst_dXi, 14))

# ------------------------------------------------------------------------ F
print()
print("F  the inverse branch on the closed disk |u| <= 2/15")

U_SAMPLE = U_END + circle(R_SHARP / 2, 12) + [mp.mpc(0)]
BRANCH = {}
worst_eta = mp.mpf(0)
worst_res = mp.mpf(0)
worst_germ = mp.mpf(2)
for i, nu in enumerate(MEASURES):
    for u in U_SAMPLE:
        w = eta(u, nu)
        BRANCH[(i, u)] = w
        worst_eta = max(worst_eta, abs(w))
        worst_res = max(worst_res, abs(Xi(w, nu) - u))
        worst_germ = min(worst_germ, abs(1 - w))
assert worst_res < mp.mpf(10) ** -30, ("the branch did not solve Xi(w) = u", worst_res)
assert worst_eta <= R + TOL, (worst_eta, R)
assert worst_germ >= mp.mpf(5) / 6 - TOL, (worst_germ,)
print("     max residual |Xi_nu(eta_nu(u)) - u| = %s" % mp.nstr(worst_res, 6))
print("     max|eta_nu| = %s <= 1/6, so |eta_nu| <= 1/6 survives the enlarged"
      " disk" % mp.nstr(worst_eta, 14))
print("     min|f_nu| = min|1 - eta_nu| = %s >= 5/6, so the |f| >= 5/6 bound is"
      " unchanged" % mp.nstr(worst_germ, 14))

worst_ratio = mp.mpf(10)
for nu in MEASURES:
    pts = disk(16, 3)
    for a in pts:
        for b in pts:
            if abs(a - b) > TOL:
                worst_ratio = min(worst_ratio, abs(Xi(a, nu) - Xi(b, nu)) / abs(a - b))
assert worst_ratio >= LIP_LOW - TOL, (worst_ratio, LIP_LOW)
assert worst_ratio >= mp.mpf(1) / 2, worst_ratio
print("     min|Xi_nu(a)-Xi_nu(b)|/|a-b| on |w| <= 1/6 = %s >= 14/25 > 1/2, so"
      " Xi_nu stays injective there and the branch is single valued"
      % mp.nstr(worst_ratio, 14))

# ------------------------------------------------------------------------ G
print()
print("G  the constant 2/25 of eq:W1-stability at r_0 = 2/15")

worst_c = mp.mpf(0)
for i in range(len(MEASURES)):
    for j in range(i + 1, len(MEASURES)):
        d = W1(MEASURES[i], MEASURES[j])
        if d < TOL:
            continue
        gap = mp.mpf(0)
        for u in U_SAMPLE:
            gap = max(gap, abs(BRANCH[(i, u)] - BRANCH[(j, u)]))
        worst_c = max(worst_c, gap / d)
assert worst_c <= C_W1 + TOL, ("2/25 degraded on the enlarged disk", worst_c, C_W1)
print("     worst sup_{|u| <= 2/15}|f_mu - f_nu| / W_1 = %s <= 2/25 = %s"
      % (mp.nstr(worst_c, 12), mp.nstr(C_W1, 12)))
print("     that is %s of the constant, so 2/25 does not degrade over the"
      " enlarged disk" % mp.nstr(worst_c / C_W1, 4))

print()
print("PASS")
