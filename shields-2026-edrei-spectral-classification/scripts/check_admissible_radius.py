"""Which radii the angular-monotonicity display of `lem:circular-rigidity` excludes.

Section: §7 (`subsec:asymptotic-rigidity`), `lem:circular-rigidity` and
\\eqref{eq:angular-monotone}.  The statement block is byte-identical in
edrei-spectral-classification and toeplitz-newton-boundary, so everything checked here
covers both papers.  Lean:
`_lean_shared/Shields/Analysis/Complex/PickRigidity.lean` (`numerSq_mul_denomSq_lt`,
`circular_rigidity`) and `EdreiClass/PickInfinite.lean` (`eq_or_conj_of_norm_eq`).

With \\eqref{eq:fAC} in the zero/pole coordinates x_i = 1/alpha_i > 0 and -y_j = -1/beta_j < 0,

    log|f(r e^{i t})| = -gamma r cos t
                        + sum_i (1/2) log|1 - r e^{i t}/x_i|^2
                        - sum_j (1/2) log|1 + r e^{i t}/y_j|^2,

    |1 - r e^{i t}/x|^2 = (1 - r/x)^2 + 2 (r/x) (1 - cos t),
    |1 + r e^{i t}/y|^2 = (1 + r/y)^2 - 2 (r/y) (1 - cos t),

and differentiating in t term by term gives the closed form

    d/dt log|f(r e^{i t})| = gamma r sin t
                             + sum_i (r/x_i) sin t / |1 - r e^{i t}/x_i|^2
                             + sum_j (r/y_j) sin t / |1 + r e^{i t}/y_j|^2.       (D)

The second coordinate form is what makes a radius sitting exactly on a zero or a pole
representable: r/x_i is then the mpf 1 exactly, so (1 - r/x)^2 vanishes exactly and the
factor's squared modulus is 2(1 - cos t), zero only at t = 0.

What is checked:

  * Every term of (D) is nonnegative on 0 < t < pi, and every factor term is strictly
    positive there, at EVERY r > 0 -- including r exactly equal to a zero x_i, r exactly
    equal to a pole modulus y_j, r between consecutive zeros, r = 1e-9 and r = 1e9.  So
    the display excludes no radius.  Verified against an independent route: mpmath's
    numerical derivative of the log-modulus assembled from the factors.
  * The reading "admissible = r avoids {x_i} and {y_j}" excludes exactly the radii at
    which the display is checked here to hold, so it excludes nothing the display needs.
    At r = x_i the derivative diverges to +infinity as t -> 0+ (it is (1/2)cot(t/2) from
    that factor), which is the strict increase, not a failure of it.
  * The conclusion of the "Hence" clause at those same radii: t |-> log|f(r e^{i t})| is
    strictly increasing on the CLOSED grid over [0, pi], with the value -infinity at
    t = 0 when r = x_i and +infinity at t = pi when r = y_j, so the modulus is injective
    on the grid and an equal-modulus pair off the real axis is conjugate.  (The analytic
    endpoint step is not this script's claim; the paper proves the display on the open
    arc.)
  * The minimum of |f| on |t| = r is at t = 0 and the maximum at t = pi, for every r
    tested -- the form in which `lem:radial-rank` consumes the display.
  * The nondegeneracy hypothesis is not padding: with gamma = 0 and no factors at all,
    D is constant and (D) vanishes identically, so "at least one Schoenberg--Edrei factor
    is present" cannot be dropped.  With gamma > 0 and no factors, the exponential alone
    gives strict positivity, so that case rests on gamma r sin t > 0 and not on any
    factor term.
  * At an infinite family x_i = y_i = 2^i the truncations of (D) increase and converge,
    so no radius is excluded by a convergence failure either.

All positivity is asserted, not printed.  mpmath at 50 digits.
"""

from mpmath import mp

mp.dps = 50

PI = mp.pi


def logmod(gamma, xs, ys, r, t):
    """log|f(r e^{i t})|, with -inf at a zero and +inf at a pole."""
    total = -gamma * r * mp.cos(t)
    one_minus_cos = 1 - mp.cos(t)
    for x in xs:
        u = r / x
        s = (1 - u) ** 2 + 2 * u * one_minus_cos
        if s == 0:
            return mp.mpf("-inf")
        total += mp.log(s) / 2
    for y in ys:
        u = r / y
        s = (1 + u) ** 2 - 2 * u * one_minus_cos
        if s == 0:
            return mp.mpf("+inf")
        total -= mp.log(s) / 2
    return total


def dlogmod_terms(gamma, xs, ys, r, t):
    """The individual terms of (D): the exponential one first, then zeros, then poles."""
    one_minus_cos = 1 - mp.cos(t)
    sin_t = mp.sin(t)
    terms = [gamma * r * sin_t]
    for x in xs:
        u = r / x
        terms.append(u * sin_t / ((1 - u) ** 2 + 2 * u * one_minus_cos))
    for y in ys:
        u = r / y
        terms.append(u * sin_t / ((1 + u) ** 2 - 2 * u * one_minus_cos))
    return terms


def dlogmod(gamma, xs, ys, r, t):
    return sum(dlogmod_terms(gamma, xs, ys, r, t))


# --- families -----------------------------------------------------------------
# (name, gamma, zeros x_i, pole moduli y_j)
MIXED = ("mixed, gamma = 0", mp.mpf(0), [mp.mpf(1), mp.mpf(2), mp.mpf(3)],
         [mp.mpf(1) / 2, mp.mpf(5)])
MIXED_G = ("mixed, gamma = 7/10", mp.mpf(7) / 10, [mp.mpf(1)], [mp.mpf(3)])
ZEROS_ONLY = ("zeros only", mp.mpf(0), [mp.mpf(1), mp.mpf(4)], [])
POLES_ONLY = ("poles only", mp.mpf(0), [], [mp.mpf(1), mp.mpf(4)])
EXP_ONLY = ("pure exponential", mp.mpf(13) / 10, [], [])

FAMILIES = [MIXED, MIXED_G, ZEROS_ONLY, POLES_ONLY, EXP_ONLY]

# t values strictly inside (0, pi), pushed hard against both ends
THETAS = [mp.mpf(10) ** -9, mp.mpf(10) ** -6, mp.mpf(10) ** -3, mp.mpf(1) / 10,
          PI / 4, PI / 2, mp.mpf(2), PI - mp.mpf(1) / 10, PI - mp.mpf(10) ** -3,
          PI - mp.mpf(10) ** -6, PI - mp.mpf(10) ** -9]


def radii(xs, ys):
    """Radii to test: every zero, every pole modulus, midpoints, and both extremes."""
    out = [mp.mpf(10) ** -9, mp.mpf(10) ** 9, mp.mpf(3) / 4, mp.mpf(1)]
    out += list(xs) + list(ys)
    marks = sorted(list(xs) + list(ys))
    out += [(marks[i] + marks[i + 1]) / 2 for i in range(len(marks) - 1)]
    return out


# --- 1. the display holds at every radius, by two routes ----------------------
print("1. d/dt log|f| > 0 on 0 < t < pi, at every radius tested")
worst = {}
for name, gamma, xs, ys in FAMILIES:
    if not xs and not ys and gamma == 0:
        continue
    least = None
    for r in radii(xs, ys):
        for t in THETAS:
            terms = dlogmod_terms(gamma, xs, ys, r, t)
            # the exponential term is only nonnegative; every factor term is strict
            assert terms[0] >= 0, (name, r, t, terms[0])
            for k, term in enumerate(terms[1:], start=1):
                assert term > 0, (name, r, t, k, term)
            d = sum(terms)
            assert d > 0, (name, r, t, d)
            # independent route: numerical derivative of the log-modulus
            num = mp.diff(lambda s: logmod(gamma, xs, ys, r, s), t)
            assert num > 0, (name, r, t, num)
            rel = abs(num - d) / d
            assert rel < mp.mpf(10) ** -20, (name, r, t, rel)
            if least is None or d < least[0]:
                least = (d, r, t)
    worst[name] = least
    print("   %-22s smallest derivative %s at r = %s, t = %s"
          % (name, mp.nstr(least[0], 8), mp.nstr(least[1], 5), mp.nstr(least[2], 5)))

# --- 2. the excluded-radius readings exclude nothing --------------------------
print("2. at a radius sitting exactly on a zero or a pole")
name, gamma, xs, ys = MIXED
for x in xs:
    d = dlogmod(gamma, xs, ys, x, mp.mpf(10) ** -9)
    # that factor alone contributes (1/2)cot(t/2), which diverges
    t = mp.mpf(10) ** -9
    assert d > mp.mpf(10) ** 8, (x, d)
    assert abs(d) < mp.inf
    assert logmod(gamma, xs, ys, x, mp.mpf(0)) == mp.mpf("-inf")
    print("   r = x = %s: derivative at t = 1e-9 is %s, log|f| at t = 0 is -inf"
          % (mp.nstr(x, 5), mp.nstr(d, 8)))
for y in ys:
    t = PI - mp.mpf(10) ** -9
    d = dlogmod(gamma, xs, ys, y, t)
    assert d > mp.mpf(10) ** 8, (y, d)
    assert logmod(gamma, xs, ys, y, PI) == mp.mpf("+inf")
    print("   r = y = %s: derivative at t = pi - 1e-9 is %s, log|f| at t = pi is +inf"
          % (mp.nstr(y, 5), mp.nstr(d, 8)))

# --- 3. the "Hence" clause at those radii ------------------------------------
print("3. strict increase on the closed grid over [0, pi], endpoints included")
GRID = [PI * mp.mpf(i) / 400 for i in range(401)]
for name, gamma, xs, ys in FAMILIES:
    if not xs and not ys and gamma == 0:
        continue
    for r in radii(xs, ys):
        vals = [logmod(gamma, xs, ys, r, t) for t in GRID]
        for i in range(len(vals) - 1):
            assert vals[i] < vals[i + 1], (name, r, i, vals[i], vals[i + 1])
        # min at t = 0 and max at t = pi, the form lem:radial-rank consumes
        assert vals[0] == min(vals) and vals[-1] == max(vals), (name, r)
        assert vals.count(vals[0]) == 1 and vals.count(vals[-1]) == 1, (name, r)
    print("   %-22s injective on the 401-point grid at every radius" % name)

print("   at r = x_1 = 1 the grid value at t = 0 is %s"
      % logmod(MIXED[1], MIXED[2], MIXED[3], mp.mpf(1), mp.mpf(0)))
print("   at r = y_1 = 1/2 the grid value at t = pi is %s"
      % logmod(MIXED[1], MIXED[2], MIXED[3], mp.mpf(1) / 2, PI))

# --- 4. the nondegeneracy hypothesis is load-bearing -------------------------
print("4. the nondegeneracy hypothesis")
for r in [mp.mpf(1) / 3, mp.mpf(1), mp.mpf(17)]:
    for t in THETAS:
        assert dlogmod(mp.mpf(0), [], [], r, t) == 0
print("   gamma = 0 with no factors: (D) vanishes identically, so the hypothesis")
print("   'at least one Schoenberg--Edrei factor is present' cannot be dropped")
name, gamma, xs, ys = EXP_ONLY
for r in [mp.mpf(1) / 3, mp.mpf(1), mp.mpf(17)]:
    for t in THETAS:
        terms = dlogmod_terms(gamma, xs, ys, r, t)
        assert len(terms) == 1 and terms[0] > 0, (r, t, terms)
print("   gamma = 13/10 with no factors: strict positivity is gamma r sin t alone,")
print("   so the pure-exponential case rests on that term being strict, not >= 0")

# --- 5. an infinite family: truncations converge, at every radius -------------
print("5. infinite family x_i = y_i = 2^i, truncated")
r_marks = [mp.mpf(1), mp.mpf(2), mp.mpf(1024), mp.mpf(3) / 2, mp.mpf(10) ** -9,
           mp.mpf(10) ** 9]
for r in r_marks:
    for t in [mp.mpf(10) ** -6, PI / 3, PI / 2, PI - mp.mpf(10) ** -6]:
        prev = None
        for N in [10, 20, 40, 80, 160]:
            xs = [mp.mpf(2) ** i for i in range(N)]
            ys = [mp.mpf(2) ** j for j in range(N)]
            d = dlogmod(mp.mpf(0), xs, ys, r, t)
            assert d > 0, (r, t, N, d)
            if prev is not None:
                assert d >= prev, (r, t, N, d, prev)  # every term is positive
            prev = d
        xs = [mp.mpf(2) ** i for i in range(320)]
        ys = [mp.mpf(2) ** j for j in range(320)]
        d320 = dlogmod(mp.mpf(0), xs, ys, r, t)
        assert abs(d320 - prev) / d320 < mp.mpf(10) ** -30, (r, t, d320, prev)
    print("   r = %-12s converged and strictly positive at every t tested"
          % mp.nstr(r, 6))

print()
print("PASS: check_admissible_radius.py")
