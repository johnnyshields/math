r"""Lemma 9 (`lem:circular-rigidity`, section 4): the modulus form, and that it is stronger.

The lemma's displayed content is a statement about `|f|`: `theta -> |f(R e^{i theta})|` is
strictly increasing on `[0, pi]`.  Its concluding clause is stated for equal VALUES,

    f(z) = f(z') != 0,  |z| = |z'|  ==>  z' = z or z' = conj z,      eq:equal-level-equal-radius

whereas strict increase plus conjugate symmetry gives injectivity of `|f|` on the closed upper
semicircle, hence the same conclusion from the weaker hypothesis

    |f(z)| = |f(z')|,   |z| = |z'|  ==>  z' = z or z' = conj z.

`lean/ExtSinc/CircularRigidity.lean`'s `eq_or_eq_conj_of_norm_eq` is that form, with no
nonvanishing guard.  This script measures the gap between the two hypotheses.

Covers three papers, whose statements of the lemma differ:

  * exterior-sinc-hierarchies, `lem:circular-rigidity` -- the pole-free class
    `eq:product-intro`, `f(t) = e^{-gamma t} prod (1 - t/x_nu)`.
  * edrei-spectral-classification, `lem:circular-rigidity` -- the meromorphic class
    `eq:fAC`, `f(t) = e^{-gamma t} prod(1 - alpha_i t) / prod(1 + beta_j t)`, which carries
    poles on the negative axis.
  * toeplitz-newton-boundary, `lem:circular-rigidity` -- the same statement, imported.

Neither of the other two trees has a circular-rigidity script; the meromorphic class is the
one no script here reached before.

What is asserted, per sample symbol.  Every claim is asserted, not printed; mpmath only.

  (1) `theta -> |f(R e^{i theta})|` is strictly increasing on `(0, pi)`, at a generic radius,
      at a radius carrying a zero, and -- for the meromorphic class -- at a radius carrying a
      pole, where the value at `theta = pi` is infinite.  `check_circular_rigidity_zero_radius.py`
      and `verify_geometry.py` already cover this for the pole-free class; it is re-asserted
      here only as the premise the steps below consume, and it is new for the meromorphic one.
  (2) `|f|` is even in `theta`, so (1) makes the level set of `|f|` on `|z| = R` exactly
      `{z, conj z}`: the modulus-form conclusion.  Asserted as a quantitative separation --
      every off-pair point of a fine grid differs in `|f|` from the pair by a margin.
  (3) THE WITNESS, which needs no search.  The conclusion forces `z' = z` or
      `z' = conj z`, so the conjugate pair is the only candidate and it is asserted
      directly, in a pole-free and a with-poles sample alike.  The pair `z, conj z` at
      nonreal `z` has `|z| = |conj z|` and
      `|f(z)| = |f(conj z)|` while `f(z) != f(conj z)`, the gap being `2|Im f(z)|`.  On that
      pair the value form's hypothesis FAILS and it concludes nothing, while the modulus
      form's hypothesis holds and its conclusion is true.  So the two forms do not coincide
      on either class, and the strengthening is not decorative.  Three gaps are pinned to
      four figures in the meromorphic class, so a later edit to the evaluation is caught by
      a number rather than only by an inequality.  The classification tree proves the
      companion fact -- that the second disjunct is not padding -- as
      `PickEdrei.eq_or_conj_of_norm_eq_sharp`, which asserts the equal moduli and the
      distinctness but not the unequal values; the unequal values are what is added here.
  (4) The extremum reading the proofs actually appeal to: `min_{|z|=R} |f| = |f(R)|`, attained
      only at `z = R`, and for the meromorphic class `max_{|z|=R} |f| = |f(-R)|`.  This is
      `cor:radial-min` in exterior-sinc-hierarchies; in the other two it is re-derived inside
      `lem:radial-rank`'s proof rather than stated.  `lem:staircase-boundary-pair`'s proof
      appeals to `cor:radial-min` for exactly this reading -- "so
      `|f(R)| > |c| = |f(zeta_r(p))|`, against Corollary 10" -- which the value form does not
      supply, since `f(R) != c` there.

Computational, not proved: this supports the widened statements, it does not establish them.
The proof is the strict increase displayed in each paper together with conjugate symmetry.
"""

import mpmath as mp

mp.mp.dps = 50

TOL = mp.mpf(10) ** (-30)


# ---------------------------------------------------------------------------
# The sample symbols
# ---------------------------------------------------------------------------
def bessel_zeros(n):
    """Zeros of f(t) = J_0(2 sqrt t): x_nu = (j_{0,nu}/2)^2."""
    return [(mp.besseljzero(0, nu) / 2) ** 2 for nu in range(1, n + 1)]


BESSEL_X = bessel_zeros(6)


def f_bessel(t):
    """eq:product-intro with gamma = 0 and x_nu = (j_{0,nu}/2)^2: the entire limit."""
    return mp.besselj(0, 2 * mp.sqrt(mp.mpc(t)))


FINITE_X = [mp.mpf(1), mp.mpf(2), mp.mpf("3.5"), mp.mpf(7)]
FINITE_GAMMA = mp.mpf("0.3")


def f_finite(t):
    """eq:product-intro, finitely many zeros and gamma > 0."""
    t = mp.mpc(t)
    acc = mp.e ** (-FINITE_GAMMA * t)
    for x in FINITE_X:
        acc *= 1 - t / x
    return acc


MERO_X = [mp.mpf(1), mp.mpf(2), mp.mpf("3.5")]        # zeros, positive axis
MERO_Y = [mp.mpf("1.5"), mp.mpf("2.5"), mp.mpf(6)]    # poles at -y_j
MERO_GAMMA = mp.mpf("0.4")


def f_mero(t):
    """eq:fAC: e^{-gamma t} prod(1 - t/x_i) / prod(1 + t/y_j), poles on the negative axis."""
    t = mp.mpc(t)
    acc = mp.e ** (-MERO_GAMMA * t)
    for x in MERO_X:
        acc *= 1 - t / x
    for y in MERO_Y:
        acc /= 1 + t / y
    return acc


GEOM_N = 70
GEOM_X = [mp.mpf(2) ** i for i in range(GEOM_N)]
GEOM_Y = [mp.mpf(2) ** j for j in range(GEOM_N)]


def f_geom(t):
    """The infinite meromorphic family: gamma = 1, x_i = y_j = 2^i.  Both reciprocal sums
    are 2, so the products converge; this is the family the classification's Lean tree uses
    as its non-vacuity witness."""
    t = mp.mpc(t)
    acc = mp.e ** (-t)
    for x in GEOM_X:
        acc *= 1 - t / x
    for y in GEOM_Y:
        acc /= 1 + t / y
    return acc


SAMPLES = [
    ("pole-free, Bessel limit", f_bessel, BESSEL_X, []),
    ("pole-free, finite with gamma>0", f_finite, FINITE_X, []),
    ("meromorphic, finite", f_mero, MERO_X, MERO_Y),
    ("meromorphic, infinite geometric", f_geom, GEOM_X[:12], GEOM_Y[:12]),
]


def on_circle(f, R, theta):
    return f(mp.mpf(R) * mp.e ** (mp.mpc(0, 1) * mp.mpf(theta)))


def mod_on_circle(f, R, theta):
    return abs(on_circle(f, R, theta))


# ---------------------------------------------------------------------------
# (1) strict increase on (0, pi), and (2) evenness, hence the modulus form
# ---------------------------------------------------------------------------
NGRID = 240

for name, f, xs, ys in SAMPLES:
    radii = [mp.mpf("0.37"), mp.mpf("2.9"), mp.mpf("11.3")]
    radii += [xs[0], xs[2] if len(xs) > 2 else xs[-1]]      # radii carrying a zero
    radii += ys[:2]                                         # radii carrying a pole
    for R in radii:
        R = mp.mpf(R)
        thetas = [mp.pi * mp.mpf(k) / NGRID for k in range(NGRID + 1)]
        vals = []
        for th in thetas:
            near_pole = any(abs(R - y) < mp.mpf(10) ** (-20) for y in ys) and \
                abs(th - mp.pi) < mp.mpf(10) ** (-20)
            if near_pole:
                vals.append(None)          # |f| = infinity at a pole
                continue
            vals.append(mod_on_circle(f, R, th))
        # (1) strict increase wherever both values are finite
        for a, b in zip(vals, vals[1:]):
            if b is None:
                assert a is not None
                continue
            assert a is not None
            assert b > a, (name, "not strictly increasing on [0, pi]", R, a, b)
        if vals[-1] is None:
            # the pole radius: |f| blows up toward theta = pi
            assert mod_on_circle(f, R, mp.pi - mp.mpf(10) ** (-6)) > mp.mpf(10) ** 5, (
                name, "pole radius does not blow up", R,
            )
        # (2) evenness in theta
        for th in [mp.mpf("0.31"), mp.mpf("1.27"), mp.pi - mp.mpf("0.44")]:
            up = mod_on_circle(f, R, th)
            dn = mod_on_circle(f, R, -th)
            assert abs(up - dn) < TOL * max(1, up), (name, "not even in theta", R, th)
        # (2) the level set of |f| on |z| = R is exactly {z, conj z}: a quantitative
        # separation from every off-pair grid point
        th0 = mp.mpf("1.05")
        target = mod_on_circle(f, R, th0)
        for th in thetas:
            if abs(th - th0) < mp.pi / NGRID:
                continue
            assert abs(mod_on_circle(f, R, th) - target) > mp.mpf(10) ** (-12) * max(
                1, target
            ), (name, "modulus level set is not {z, conj z}", R, th)


# ---------------------------------------------------------------------------
# (3) THE WITNESS: the modulus form applies where the value form does not
# ---------------------------------------------------------------------------
witnesses = 0
for name, f, xs, ys in SAMPLES:
    for R, th in [(mp.mpf("2.9"), mp.mpf("1.05")), (mp.mpf("0.83"), mp.mpf("2.1")),
                  (mp.mpf("7.4"), mp.mpf("0.6"))]:
        z = R * mp.e ** (mp.mpc(0, 1) * th)
        zc = mp.conj(z)
        fz, fzc = f(z), f(zc)
        # the two hypotheses, side by side
        assert abs(abs(z) - abs(zc)) < TOL, (name, "|z| != |z'|")
        assert abs(abs(fz) - abs(fzc)) < TOL * max(1, abs(fz)), (
            name, "moduli differ on the conjugate pair", R, th,
        )
        gap = abs(fz - fzc)
        assert abs(gap - 2 * abs(mp.im(fz))) < TOL * max(1, gap), (name, "gap identity")
        assert gap > mp.mpf(10) ** (-8) * max(1, abs(fz)), (
            name, "no witness here -- the two forms coincide on this pair", R, th, gap,
        )
        # the value form's hypothesis fails on this pair, so it concludes nothing
        assert fz != fzc, (name, "value form applies after all")
        # the modulus form's hypothesis holds, and its conclusion -- z' = z or z' = conj z --
        # is satisfied by the second disjunct and not by the first, so both disjuncts are
        # needed and the conclusion is not vacuous
        assert abs(zc - z) > mp.mpf(10) ** (-8), (name, "pair is not distinct")
        witnesses += 1
assert witnesses == 12, witnesses


# A pinned instance in the meromorphic class `eq:fAC`, so a later edit that silently changes
# the evaluation is caught by a number and not only by an inequality.  gamma = 1/5,
# alpha = (1, 1/3), beta = (1/2, 1/7) -- zeros at 1 and 3, poles at -2 and -7 -- at r = 3/2.
PINNED_G = mp.mpf(1) / 5
PINNED_AL = [mp.mpf(1), mp.mpf(1) / 3]
PINNED_BE = [mp.mpf(1) / 2, mp.mpf(1) / 7]


def f_pinned(t):
    t = mp.mpc(t)
    acc = mp.e ** (-PINNED_G * t)
    for al in PINNED_AL:
        acc *= 1 - al * t
    for be in PINNED_BE:
        acc /= 1 + be * t
    return acc


PINNED = [
    (mp.pi / 4, mp.mpf("0.22236")),
    (mp.pi / 3, mp.mpf("0.41790")),
    (2 * mp.pi / 5, mp.mpf("0.70979")),
]
for th, want_gap in PINNED:
    z = (mp.mpf(3) / 2) * mp.e ** (mp.mpc(0, 1) * th)
    zc = mp.conj(z)
    fz, fzc = f_pinned(z), f_pinned(zc)
    assert abs(abs(fz) - abs(fzc)) < TOL * max(1, abs(fz)), ("pinned moduli differ", th)
    gap = abs(fz - fzc)
    assert abs(gap - want_gap) < mp.mpf("5e-5"), ("pinned gap moved", th, gap, want_gap)
    assert abs(gap - 2 * abs(mp.im(fz))) < TOL * max(1, gap), ("pinned gap identity", th)


# ---------------------------------------------------------------------------
# (4) the extremum reading the proofs appeal to
# ---------------------------------------------------------------------------
for name, f, xs, ys in SAMPLES:
    for R in [mp.mpf("0.37"), mp.mpf("2.9"), mp.mpf("11.3"), xs[0]]:
        R = mp.mpf(R)
        base = mod_on_circle(f, R, 0)
        for k in range(1, NGRID + 1):
            th = mp.pi * mp.mpf(k) / NGRID
            assert mod_on_circle(f, R, th) > base, (
                name, "min on the circle is not at z = R", R, th,
            )
        if ys:
            top = mod_on_circle(f, R, mp.pi)
            for k in range(NGRID):
                th = mp.pi * mp.mpf(k) / NGRID
                assert mod_on_circle(f, R, th) < top, (
                    name, "max on the circle is not at z = -R", R, th,
                )

# The step lem:staircase-boundary-pair takes: at a negative level c, a real point strictly
# between the two crossings of a negative lobe has |f| above |c|, while the conjugate pair
# zeta carrying the value c sits at a radius where the real point is BELOW |c|.  The appeal is
# a modulus comparison; the value form does not reach it, since f is not c at either real
# point involved.

# the negative lobe of f_finite between its first two zeros, and its minimum
tau = mp.findroot(lambda t: mp.diff(lambda s: mp.re(f_finite(s)), t),
                  (FINITE_X[0] + FINITE_X[1]) / 2)
assert FINITE_X[0] < tau < FINITE_X[1], ("critical point outside the lobe", tau)
lobe_min = mp.re(f_finite(tau))
assert lobe_min < 0, ("lobe minimum not negative", lobe_min)

# a level strictly between the lobe minimum and 0, and its two real crossings
c = lobe_min / 2
xi_lo = mp.findroot(lambda t: mp.re(f_finite(t)) - c, (FINITE_X[0] + tau) / 2)
xi_hi = mp.findroot(lambda t: mp.re(f_finite(t)) - c, (tau + FINITE_X[1]) / 2)
assert FINITE_X[0] < xi_lo < tau < xi_hi < FINITE_X[1], ("crossings", xi_lo, xi_hi)
# every real point strictly between them has |f| strictly above |c|
for lam in [mp.mpf(1) / 8, mp.mpf(1) / 2, mp.mpf(7) / 8]:
    Rp = xi_lo + lam * (xi_hi - xi_lo)
    assert abs(f_finite(Rp)) > abs(c) * (1 + mp.mpf(10) ** (-12)), (
        "inside the crossings the modulus does not exceed the level", Rp,
    )

# a genuine conjugate pair carrying the same value c, off the real axis.  f_finite has
# gamma > 0 and four zeros, so it is entire of order one and f = c has infinitely many
# solutions; the nonreal ones sit far out, where e^{-gamma t} balances the quartic.
zeta = None
for re0 in [-6, 0, 6, 20, 36, 52]:
    for im0 in [3, 8, 14, 22]:
        try:
            w = mp.findroot(lambda z: f_finite(z) - c, mp.mpc(re0, im0), maxsteps=300)
        except Exception:
            continue
        if abs(mp.im(w)) > mp.mpf("0.05") and abs(f_finite(w) - c) < mp.mpf(10) ** (-25):
            zeta = w
            break
    if zeta is not None:
        break
assert zeta is not None, "no nonreal level point found -- the step has no instance here"
assert abs(f_finite(zeta) - c) < mp.mpf(10) ** (-25), ("pair level", f_finite(zeta))
assert abs(f_finite(mp.conj(zeta)) - c) < mp.mpf(10) ** (-25), "conjugate carries it too"
Rpair = abs(zeta)
# the pair's radius is therefore NOT strictly between the crossings -- which is what
# lem:circular-rigidity is invoked for, in the modulus reading
assert not (xi_lo < Rpair < xi_hi), ("the appeal has no content here", Rpair)
assert abs(f_finite(Rpair)) < abs(c), (
    "min_{|z|=R} |f| = |f(R)| fails at the pair radius", Rpair,
)
# and the value form gives nothing at that radius: f(Rpair) is not the level
assert abs(f_finite(Rpair) - c) > mp.mpf(10) ** (-6), (
    "f(Rpair) = c -- then the value form would already close the step", Rpair,
)

print("check_circular_modulus_form.py: ALL PASS")
