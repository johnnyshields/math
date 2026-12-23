r"""Paper section 7 (Meromorphic exterior asymptotics) -- lem:rank-critical-points,
eq:pkpm; section 9 (Generic bi-infinite bands) -- thm:principal-pair,
eq:sigma-band; section 6 (Rational strata) -- cor:atomic-compactification.

lem:rank-critical-points is printed under

    a >= k+1,  b >= k+1,  x_k < x_{k+1},  y_k < y_{k+1},

which places tau_{k,+} in the FINITE gap (x_k, x_{k+1}) and tau_{k,-} in
(-y_{k+1}, -y_k).  This script tests the one-sided widening

    (T_k)   min(a,b) >= k,  k < R = max(a,b),
            x_k < x_{k+1} whenever a >= k+1,
            y_k < y_{k+1} whenever b >= k+1,

whose genuinely new configuration is the OUTER TAIL: a = k < b, where there is no
x_{k+1} and the rank-k gap on the positive axis is the unbounded (x_k, infinity);
and dually b = k < a, where it is (-infinity, -y_k) on the negative axis.  Under
(T_k) the two cases cannot occur at once, since a = b = k would give R = k.

Four things are settled separately, one per sub-result:

  (1) EXISTENCE AND UNIQUENESS in the terminal interval.  R = -z f'/f of
      eq:PickR is strictly increasing by eq:Rprime, R(x_k^+) = -infinity, and
      R(t) -> b - a = b - k > 0 as t -> +infinity when gamma = 0 with b finite
      (and to +infinity when gamma > 0 or b = infinity).  So R has exactly one
      zero there.  Checked as: the sign at x_k^+, strict monotonicity on a
      geometric grid out to 10^6, the limit against b - a, one sign change, and
      the gap-by-gap uniqueness clause of lem:rank-critical-points on both axes.

  (2) THE RADIAL COUNT.  lem:radial-rank assigns modulus ranks k and k+1 to the
      double level root at tau_{k,+}, i.e. exactly k-1 level roots of strictly
      smaller modulus.  In the finite-gap case the two colliding roots are the
      two solutions of f = c' in (x_k, x_{k+1}); in the terminal case they are
      the two solutions in (x_k, infinity), f tending to 0 from below there.
      Both the count and that two-real-solutions mechanism are checked exactly.

  (3) DISTINCT CRITICAL VALUES, f(tau_{k,+}) != f(tau_{k,-}), which is
      lem:rank-critical-distinct.  Its proof needs only the two radial counts of
      (2) plus lem:circular-rigidity, and neither uses a finite gap; the counts
      are re-verified at both endpoints and the separation |p_{k,+} - p_{k,-}|
      is asserted with a margin over a sweep.

  (4) THE DUAL CASE b = k < a, through f^vee(t) = 1/f(-t), which swaps a with b
      and the x's with the y's and negates the variable.  Since
      R^{f^vee}(z) = -R^f(-z), the critical points are exactly negated, so
      tau^{f^vee}_{k,+} = -tau^f_{k,-} and eq:pkpm gives
      p^{f^vee}_{k,+} = 1 - p^f_{k,-}.  Each dual witness is built explicitly by
      swapping the parameter lists, run through the same battery on its own, and
      then matched against its partner to 30 digits.

Also checked: the new identity R'(tau) = -tau f''(tau)/f(tau) at a critical
point, which is what converts eq:Rprime into the second-derivative signs when no
Rolle argument is available; the endpoint-atom arithmetic of
cor:atomic-compactification, which gives theta_0 = theta_1 = 0 from
min(a,b) >= k alone; and two sharpness witnesses, a = b = k where R(+-infinity)
= 0 leaves no tail zero at all, and min(a,b) < k where the rank-k critical point
is absent on one axis and an endpoint atom survives.

Every witness is rational with gamma = 0, so H_p = (1-p)C + pA is a polynomial
and its level roots are exact: no truncation, no tail bound, no float64.  The
machinery is shared with check_stratum_widen.py, whose W8 and R3 already cover
the outer tail at k = 1; this script adds k = 3 and k = 5, the dual side, and
the three steps above that W8 and R3 assert the conclusion of but not the step.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import check_stratum_widen as S
from check_stratum_widen import (mp, ok, bisect_R, exact_level_roots,
                                level_degree, make_rational,
                                radial_rank_at_endpoint, run_rational_witness)

BIG = mp.mpf(10) ** 6
TINY = mp.mpf(10) ** (-40)


# ------------------------------------------------------------------ witnesses

def witness(name, xs, ys, k):
    sym = make_rational(name, xs, ys, k)
    aa, bb = sym.a_finite, sym.b_finite
    ok(min(aa, bb) >= k, "%s: min(a,b) = %d < k = %d" % (name, min(aa, bb), k))
    ok(k < max(aa, bb), "%s: k = %d is not below R = %d" % (name, k, max(aa, bb)))
    if aa >= k + 1:
        ok(sym.xs[k - 1] < sym.xs[k], "%s: x_k < x_{k+1} fails" % name)
    if bb >= k + 1:
        ok(sym.ys[k - 1] < sym.ys[k], "%s: y_k < y_{k+1} fails" % name)
    ok(not (aa == k and bb == k), "%s: a = b = k, excluded by k < R" % name)
    return sym


def gaps_for(sym, k):
    """The two brackets lem:rank-critical-points names, terminal where the
    factor list stops at k."""
    aa, bb = sym.a_finite, sym.b_finite
    gap_plus = ((sym.xs[k - 1], sym.xs[k]) if aa >= k + 1
                else (sym.xs[k - 1], BIG))
    gap_minus = ((-sym.ys[k], -sym.ys[k - 1]) if bb >= k + 1
                 else (-BIG, -sym.ys[k - 1]))
    return gap_plus, gap_minus


# -------------------------------------------- (1) the terminal interval alone

def terminal_interval(sym, k, side):
    """Sub-result 1: on the unbounded rank-k gap, R runs monotonically from
    -infinity (side +1, at x_k^+) or to -infinity (side -1, at -infinity) and
    crosses zero exactly once.  R -> b - a at both ends of the real axis."""
    aa, bb = sym.a_finite, sym.b_finite
    lim = bb - aa
    if side > 0:
        ok(aa == k, "%s: a = %d != k, not the terminal positive tail" % (sym.name, aa))
        ok(lim > 0, "%s: b - a = %d is not positive, so the tail has no zero"
           % (sym.name, lim))
        edge = sym.xs[k - 1]
        pts = [edge * (1 + mp.mpf(10) ** (-e)) for e in range(1, 7)]
        far = [edge + mp.mpf(10) ** e for e in range(0, 7)]
    else:
        ok(bb == k, "%s: b = %d != k, not the terminal negative tail" % (sym.name, bb))
        ok(lim < 0, "%s: b - a = %d is not negative, so the tail has no zero"
           % (sym.name, lim))
        edge = -sym.ys[k - 1]
        pts = [edge * (1 + mp.mpf(10) ** (-e)) for e in range(1, 7)]
        far = [edge - mp.mpf(10) ** e for e in range(0, 7)]

    # the vertical asymptote at the finite end, and its sign
    prev = None
    for z in pts:
        val = sym.R(z)
        ok(mp.sign(val) == -side,
           "%s: R(%s) = %s has the wrong sign at the finite end"
           % (sym.name, mp.nstr(z, 8), mp.nstr(val, 8)))
        if prev is not None:
            ok(abs(val) > abs(prev),
               "%s: |R| not blowing up at the finite end" % sym.name)
        prev = val
    ok(abs(prev) > mp.mpf(10) ** 4,
       "%s: |R| only reached %s at the finite end" % (sym.name, mp.nstr(prev, 8)))

    # strict monotonicity outward, and the limit b - a
    # R increases in t by eq:Rprime, and `far` walks outward, so the sequence
    # rises on the positive tail and falls on the negative one
    vals = [sym.R(z) for z in far]
    for u, v in zip(vals, vals[1:]):
        ok(mp.sign(v - u) == side,
           "%s: R is not strictly monotone outward (%s then %s)"
           % (sym.name, mp.nstr(u, 8), mp.nstr(v, 8)))
    for z in (BIG, BIG * 100):
        w = z if side > 0 else -z
        ok(abs(sym.R(w) - lim) < mp.mpf(10) ** (-4),
           "%s: R(%s) = %s, expected b - a = %d"
           % (sym.name, mp.nstr(w, 4), mp.nstr(sym.R(w), 10), lim))

    # exactly one sign change on a geometric grid covering the whole tail
    grid = [edge * (1 + mp.mpf(10) ** (-6))]
    grid += [edge + mp.mpf(side) * mp.mpf(10) ** (mp.mpf(j) / 4)
             for j in range(-20, 29)] if side > 0 else \
            [edge - mp.mpf(10) ** (mp.mpf(j) / 4) for j in range(-20, 29)]
    grid = sorted(grid) if side > 0 else sorted(grid, reverse=True)
    changes = sum(1 for u, v in zip(grid, grid[1:])
                  if mp.sign(sym.R(u)) != mp.sign(sym.R(v)))
    ok(changes == 1, "%s: %d sign changes of R on the terminal tail, expected 1"
       % (sym.name, changes))
    print("  terminal tail: R runs from %sinfinity at the finite end to b - a = "
          "%d, strictly increasing, one zero" % ("-" if side > 0 else "+", lim))


def rprime_at_critical(sym, tau):
    """The new identity R'(tau) = -tau f''(tau)/f(tau) at a critical point, and
    the second-derivative sign it delivers."""
    lhs = mp.diff(sym.R, tau)
    rhs = -tau * sym.f2(tau) / sym.f(tau)
    ok(abs(lhs - rhs) < mp.mpf(10) ** (-18) * max(abs(rhs), 1),
       "%s: R'(tau) = %s != -tau f''/f = %s" % (sym.name, lhs, rhs))
    ok(lhs > 0, "%s: R'(tau) = %s is not positive, against eq:Rprime"
       % (sym.name, lhs))
    ok(mp.sign(sym.f2(tau)) == mp.sign(tau),
       "%s: f''(tau) and tau have different signs at tau = %s"
       % (sym.name, mp.nstr(tau, 10)))


# ------------------------------------------------- (2) the radial count itself

def unique_rank_k_gap(sym, k, side):
    """lem:rank-critical-points' uniqueness clause, with the UNBOUNDED terminal
    gap included, which is what the printed version has no need of.  On the
    positive axis the gaps between consecutive zeros carry radial ranks
    0, 1, ..., a in order, the last being (x_a, infinity); on the negative axis
    the pole gaps carry 0, 1, ..., b, the last being (-infinity, -y_b).  By
    eq:radial-signs sgn f = (-1)^j on the gap of rank j, so a negative critical
    value occurs only at odd j, and lem:radial-rank gives such a point radial
    rank j.  Exactly one gap therefore has rank k, and for a = k (respectively
    b = k) it is the terminal one."""
    params = sym.xs if side > 0 else sym.ys
    n = sym.a_finite if side > 0 else sym.b_finite
    hits = []
    for j in range(0, n + 1):
        lo = mp.mpf(0) if j == 0 else params[j - 1]
        if j < n:
            hi = params[j]
            if hi - lo < mp.mpf(10) ** (-20):
                continue                          # degenerate gap: repetition
            probes = [(lo + hi) / 2]
        else:
            probes = [lo * mp.mpf("1.001"), lo * 2, lo * 100, BIG, BIG * 100]
        for z in probes:
            sgn = mp.sign(sym.f(z if side > 0 else -z))
            ok(sgn == (-1) ** j,
               "%s: sgn f = %s on the gap of radial rank %d, eq:radial-signs "
               "predicts %d" % (sym.name, sgn, j, (-1) ** j))
        if (-1) ** j < 0:
            hits.append(j)
    ok(hits.count(k) == 1,
       "%s: radial rank k = %d occurs %d times among the negative-value gaps %s"
       % (sym.name, k, hits.count(k), hits))
    ok(k <= n, "%s: no gap of radial rank k = %d exists at all" % (sym.name, k))
    print("  %s axis: negative-value gaps by radial rank %s; rank k = %d is %s"
          % ("positive" if side > 0 else "negative", hits, k,
             "the terminal unbounded one" if k == n else "a finite one"))


def gap_grid_left(lo, tau, n=240):
    """Points ascending from just inside lo to just below tau, geometric in the
    distance to lo so that a gap end at 10^6 is resolved as well as one at 1."""
    return [lo + (tau - lo) * mp.mpf(10) ** (mp.mpf(-12) + mp.mpf(12) * i / n)
            for i in range(n + 1)]


def two_real_solutions_in_gap(sym, k, tau, side, nlev=5):
    """The step lem:radial-rank's proof takes, and the only place the finite gap
    was used: on the rank-k gap f runs from a common limit at both ends to the
    single interior extremum at tau, so every level c' strictly between carries
    exactly TWO solutions, which coalesce at tau.  The limit is 0 on the
    positive axis (a zero of A at each finite end, and f -> 0^- at +infinity when
    a = k) and -infinity on the negative axis (a pole of f at each finite end,
    and |f| -> infinity at -infinity when b = k, the numerator degree being the
    larger).  So the terminal case has the same shape as the finite one, and the
    two solutions are produced by strict monotonicity on each side rather than by
    Rolle between two zeros."""
    c = sym.f(tau)
    ok(c < 0, "%s: f(tau) = %s is not negative" % (sym.name, c))
    aa, bb = sym.a_finite, sym.b_finite
    terminal = (aa == k) if side > 0 else (bb == k)
    if side > 0:
        lo = sym.xs[k - 1]
        hi = None if terminal else sym.xs[k]
        levels = [c * mp.mpf(j) / (nlev + 1) for j in range(1, nlev + 1)]
        sense = -1                                # f decreases into the minimum
    else:
        hi = -sym.ys[k - 1]
        lo = None if terminal else -sym.ys[k]
        levels = [c * (1 + mp.mpf(j) / nlev) for j in range(1, nlev + 1)]
        sense = +1                                # f increases into the maximum

    # the two end limits, and that they are the SAME limit
    if side > 0:
        ends = ([sym.xs[k - 1] * (1 + mp.mpf(10) ** (-e)) for e in (6, 9, 12)]
                + ([BIG, BIG * 100, BIG * 10000] if terminal
                   else [sym.xs[k] * (1 - mp.mpf(10) ** (-e)) for e in (6, 9, 12)]))
        for z in ends:
            ok(sym.f(z) < 0, "%s: f(%s) is not negative on the rank-k gap"
               % (sym.name, mp.nstr(z, 8)))
            ok(abs(sym.f(z)) < abs(c),
               "%s: |f(%s)| = %s does not fall below |c| = %s toward the gap end"
               % (sym.name, mp.nstr(z, 8), mp.nstr(abs(sym.f(z)), 8),
                  mp.nstr(abs(c), 8)))
        print("  both ends of the rank-k gap carry f -> 0^-%s"
              % (" (the open end being +infinity)" if terminal else ""))
    else:
        ends = ([-sym.ys[k - 1] * (1 + mp.mpf(10) ** (-e)) for e in (6, 9, 12)]
                + ([-BIG, -BIG * 100, -BIG * 10000] if terminal
                   else [-sym.ys[k] * (1 - mp.mpf(10) ** (-e)) for e in (6, 9, 12)]))
        for z in ends:
            ok(sym.f(z) < 0, "%s: f(%s) is not negative on the rank-k gap"
               % (sym.name, mp.nstr(z, 8)))
            ok(abs(sym.f(z)) > abs(c),
               "%s: |f(%s)| = %s does not exceed |c| = %s toward the gap end"
               % (sym.name, mp.nstr(z, 8), mp.nstr(abs(sym.f(z)), 8),
                  mp.nstr(abs(c), 8)))
        print("  both ends of the rank-k gap carry f -> -infinity%s"
              % (" (the open end being -infinity)" if terminal else ""))

    # strict monotonicity on each side of tau, which is eq:Rprime read through
    # R = -z f'/f: f' vanishes only at tau in this gap
    if side > 0:
        left = gap_grid_left(sym.xs[k - 1], tau)
        right = ([tau + mp.mpf(10) ** (mp.mpf(-12) + mp.mpf(25) * i / 240)
                  for i in range(241)] if terminal
                 else list(reversed(gap_grid_left(sym.xs[k], tau))))
    else:
        left = ([tau - mp.mpf(10) ** (mp.mpf(-12) + mp.mpf(25) * i / 240)
                 for i in range(241)][::-1] if terminal
                else gap_grid_left(-sym.ys[k], tau))
        right = list(reversed(gap_grid_left(-sym.ys[k - 1], tau)))
    for grid, want in ((left, sense), (right, -sense)):
        vals = [sym.f(z) for z in grid]
        for u, v in zip(vals, vals[1:]):
            ok(mp.sign(v - u) == want or abs(v - u) < TINY,
               "%s: f is not strictly monotone on one side of tau (%s then %s)"
               % (sym.name, mp.nstr(u, 10), mp.nstr(v, 10)))
    print("  f is strictly monotone on each side of tau over %d + %d points"
          % (len(left), len(right)))

    # and the two solutions, exhibited by bisection at each level
    for cc in levels:
        roots = []
        for grid in (left, right):
            vals = [sym.f(z) - cc for z in grid]
            found = None
            for i in range(len(grid) - 1):
                if mp.sign(vals[i]) != mp.sign(vals[i + 1]):
                    u, v = grid[i], grid[i + 1]
                    for _ in range(200):
                        m = (u + v) / 2
                        if mp.sign(sym.f(m) - cc) == mp.sign(vals[i]):
                            u = m
                        else:
                            v = m
                    found = (u + v) / 2
                    break
            ok(found is not None,
               "%s: no solution of f = %s on one side of tau"
               % (sym.name, mp.nstr(cc, 8)))
            roots.append(found)
        ok(abs(roots[0] - roots[1]) > mp.mpf(10) ** (-15) * abs(tau),
           "%s: the two solutions of f = %s coincide" % (sym.name, mp.nstr(cc, 8)))
        ok(min(roots) < tau < max(roots),
           "%s: the two solutions of f = %s do not bracket tau"
           % (sym.name, mp.nstr(cc, 8)))
    print("  exactly two solutions of f = c' in the rank-k gap, bracketing tau, "
          "at each of %d levels between c and the common end limit" % nlev)


def radial_count(sym, k, tau, p_star):
    """lem:radial-rank at the endpoint, and the count the distinctness argument
    consumes: exactly k-1 level roots of strictly smaller modulus than |tau|,
    and exactly two on |t| = |tau|."""
    radial_rank_at_endpoint(sym, k, tau, p_star)
    rs = exact_level_roots(sym, p_star)
    inner = sum(1 for t in rs if abs(t) < abs(tau) * (1 - mp.mpf(10) ** (-8)))
    onc = sum(1 for t in rs if abs(abs(t) - abs(tau)) < mp.mpf(10) ** (-8) * abs(tau))
    ok(inner == k - 1, "%s: %d level roots inside |tau|, expected k-1 = %d"
       % (sym.name, inner, k - 1))
    ok(onc == 2, "%s: %d level roots on |tau|, expected the double one"
       % (sym.name, onc))
    return inner, onc


# ------------------------------------------- (3) distinct critical values

def distinct_critical_values(sym, k, tp, tm):
    """lem:rank-critical-distinct.  The proof: each tau_{k,pm} carries exactly
    k-1 level roots of smaller modulus at its OWN level, so a strict inequality
    between the moduli would put k+1 roots inside the larger circle; hence the
    moduli agree, and lem:circular-rigidity then identifies two points that are
    real and on opposite half-axes.  Checked here as the conclusion plus the two
    counts and the modulus separation the counts forbid being an equality."""
    cp, cm = sym.f(tp), sym.f(tm)
    ok(cp < 0 and cm < 0, "%s: a critical value is not negative" % sym.name)
    ok(abs(cp - cm) > mp.mpf(10) ** (-20) * max(abs(cp), abs(cm)),
       "%s: f(tau_+) = %s and f(tau_-) = %s coincide"
       % (sym.name, mp.nstr(cp, 20), mp.nstr(cm, 20)))
    ok(abs(abs(tp) - abs(tm)) > mp.mpf(10) ** (-20) * abs(tp),
       "%s: |tau_+| = |tau_-| = %s, which the radial counts forbid"
       % (sym.name, mp.nstr(abs(tp), 20)))
    # the two counts, each at its own level, are what collide under equality
    for tau in (tp, tm):
        c = sym.f(tau)
        p_star = 1 / (1 - c)
        rs = exact_level_roots(sym, p_star)
        inner = sum(1 for t in rs if abs(t) < abs(tau) * (1 - mp.mpf(10) ** (-8)))
        ok(inner == k - 1, "%s: %d roots inside |tau| = %s, expected k-1 = %d"
           % (sym.name, inner, mp.nstr(abs(tau), 8), k - 1))
    # lem:circular-rigidity, in the form the proof uses: on |t| = r the only
    # points carrying |f| = |f(r)| are r itself, so a negative real point and a
    # positive one never share a modulus AND a value.
    r = abs(tp)
    ok(abs(sym.f(-r)) > abs(sym.f(r)) * (1 + mp.mpf(10) ** (-12)),
       "%s: |f(-r)| does not exceed |f(r)| at r = %s, against "
       "lem:circular-rigidity" % (sym.name, mp.nstr(r, 10)))
    pp, pm = 1 / (1 - cp), 1 / (1 - cm)
    ok(0 < pm < pp < 1, "%s: 0 < p_{k,-} < p_{k,+} < 1 fails (%s, %s)"
       % (sym.name, mp.nstr(pm, 12), mp.nstr(pp, 12)))
    print("  f(tau_{k,+}) = %s != %s = f(tau_{k,-}); band width p_{k,+} - "
          "p_{k,-} = %s" % (mp.nstr(cp, 12), mp.nstr(cm, 12), mp.nstr(pp - pm, 12)))
    return pm, pp


# ------------------------------------------------------- (4) the involution

def dual_involution(sym, dual, k):
    """f^vee(t) = 1/f(-t) swaps a with b and the x's with the y's, and
    R^{f^vee}(z) = -R^f(-z), so the critical points are exactly negated.  The
    outer-tail case a = k < b for f is the case b = k < a for f^vee, which is
    how the dual half of lem:rank-critical-points is delivered."""
    ok(sym.a_finite == dual.b_finite and sym.b_finite == dual.a_finite,
       "%s: the dual does not swap a with b" % sym.name)
    for x, y in zip(sym.xs, dual.ys):
        ok(abs(x - y) < TINY, "%s: the dual does not swap x with y" % sym.name)
    for z in (mp.mpf("0.3"), mp.mpf("2.2"), mp.mpf("6.1"), mp.mpf("-0.3")):
        ok(abs(dual.R(z) + sym.R(-z)) < mp.mpf(10) ** (-30) * max(abs(sym.R(-z)), 1),
           "%s: R^vee(z) != -R(-z) at z = %s" % (sym.name, z))
        ok(abs(dual.f(z) - 1 / sym.f(-z)) < mp.mpf(10) ** (-30) * abs(dual.f(z)),
           "%s: f^vee(z) != 1/f(-z) at z = %s" % (sym.name, z))
    gp, gm = gaps_for(sym, k)
    dgp, dgm = gaps_for(dual, k)
    tp, tm = bisect_R(sym, *gp), bisect_R(sym, *gm)
    dtp, dtm = bisect_R(dual, *dgp), bisect_R(dual, *dgm)
    ok(abs(dtp + tm) < mp.mpf(10) ** (-30) * abs(tm),
       "%s: tau^vee_{k,+} = %s != -tau_{k,-} = %s"
       % (sym.name, mp.nstr(dtp, 20), mp.nstr(-tm, 20)))
    ok(abs(dtm + tp) < mp.mpf(10) ** (-30) * abs(tp),
       "%s: tau^vee_{k,-} = %s != -tau_{k,+} = %s"
       % (sym.name, mp.nstr(dtm, 20), mp.nstr(-tp, 20)))
    pm, pp = 1 / (1 - sym.f(tm)), 1 / (1 - sym.f(tp))
    dpm, dpp = 1 / (1 - dual.f(dtm)), 1 / (1 - dual.f(dtp))
    ok(abs(dpp - (1 - pm)) < mp.mpf(10) ** (-30),
       "%s: p^vee_{k,+} = %s != 1 - p_{k,-} = %s"
       % (sym.name, mp.nstr(dpp, 25), mp.nstr(1 - pm, 25)))
    ok(abs(dpm - (1 - pp)) < mp.mpf(10) ** (-30),
       "%s: p^vee_{k,-} = %s != 1 - p_{k,+} = %s"
       % (sym.name, mp.nstr(dpm, 25), mp.nstr(1 - pp, 25)))
    print("  duality: tau^vee_{k,pm} = -tau_{k,mp} and p^vee_{k,pm} = "
          "1 - p_{k,mp}, to 30 digits")


# ------------------------------------------------------------- the batteries

def run_outer_tail(sym, k):
    """The whole of (T_k) on one witness, terminal side detected from a and b."""
    print("\n%s" % sym.name)
    aa, bb = sym.a_finite, sym.b_finite
    side = +1 if aa == k else (-1 if bb == k else 0)
    ok(side != 0, "%s: neither a nor b equals k, so this is not a new case"
       % sym.name)
    terminal_interval(sym, k, side)
    gp, gm = gaps_for(sym, k)
    tp, tm = bisect_R(sym, *gp), bisect_R(sym, *gm)
    rprime_at_critical(sym, tp)
    rprime_at_critical(sym, tm)
    print("  R'(tau) = -tau f''(tau)/f(tau) at both critical points, giving "
          "f''(tau_+) > 0 > f''(tau_-)")
    unique_rank_k_gap(sym, k, +1)
    unique_rank_k_gap(sym, k, -1)
    two_real_solutions_in_gap(sym, k, tp, +1)
    two_real_solutions_in_gap(sym, k, tm, -1)
    pm, pp = distinct_critical_values(sym, k, tp, tm)
    radial_count(sym, k, tp, pp)
    radial_count(sym, k, tm, pm)
    print("  lem:radial-rank confirmed at both endpoints: k-1 = %d level roots "
          "inside and a double one on the circle" % (k - 1))
    return tp, tm, pp, pm


# ------------------------------------------------------------- the arithmetic

def theta(a, b, k):
    """cor:atomic-compactification's endpoint masses."""
    t0 = mp.mpf(k - b) / (a - b) if (a > b and k > b) else mp.mpf(0)
    t1 = mp.mpf(k - a) / (b - a) if (b > a and k > a) else mp.mpf(0)
    return t0, t1


def atom_arithmetic():
    """cor:rational-band's first conclusion is pure arithmetic: min(a,b) >= k
    kills both endpoint atoms of cor:atomic-compactification, so omega_k = 1 and
    mu_{f,k} = mu^cont_{f,k}.  Also: k = R together with min(a,b) >= k forces
    a = b = k, which is what sends the terminal rank to thm:terminal-rank's
    balanced case.  Swept over every (a,b,k) in range."""
    print("\ncor:atomic-compactification arithmetic under min(a,b) >= k")
    inside = outside = 0
    for a in range(0, 14):
        for b in range(0, 14):
            for k in range(1, 14, 2):
                t0, t1 = theta(a, b, k)
                if min(a, b) >= k:
                    ok(t0 == 0 and t1 == 0,
                       "min(a,b) = %d >= k = %d but (theta_0, theta_1) = (%s, %s)"
                       % (min(a, b), k, t0, t1))
                    if k == max(a, b):
                        ok(a == b == k, "k = R = %d with min >= k but a=%d, b=%d"
                           % (k, a, b))
                    else:
                        # exactly one of the two terminal cases, never both
                        ok(not (a == k and b == k),
                           "a = b = k = %d yet k < R" % k)
                    inside += 1
                elif k < max(a, b) and min(a, b) < k:
                    ok(t0 > 0 or t1 > 0,
                       "min(a,b) = %d < k = %d < R = %d yet both atoms vanish"
                       % (min(a, b), k, max(a, b)))
                    ok(a != b, "a = b = %d with min(a,b) < k = %d < R" % (a, k))
                    outside += 1
    print("  theta_0 = theta_1 = 0 at all %d admissible (a,b,k); an atom "
          "survives at all %d with min(a,b) < k < R, so below the hook an "
          "endpoint atom is present exactly when k > min(a,b)"
          % (inside, outside))


# ------------------------------------------------------------- the sharpness

def sharpness_balanced_terminal():
    """a = b = k, so min(a,b) >= k holds but k < R fails.  Then R(+-infinity)
    = b - a = 0 and R is strictly increasing on each terminal tail, so R < 0 on
    the positive tail and R > 0 on the negative one: NEITHER critical point
    exists.  deg H_p = k as well, so rank k+1 is absent and the conclusion is
    unstatable, not merely unproved."""
    print("\nSharpness of k < R: the balanced terminal case a = b = k")
    for xs, ys, k in (([1], [mp.mpf("0.5")], 1),
                      ([1, mp.mpf("1.5"), 3], [mp.mpf("0.5"), 2, 4], 3)):
        sym = make_rational("  a = b = k = %d" % k, xs, ys, k)
        ok(sym.a_finite == k == sym.b_finite, "not the balanced terminal case")
        for z in (BIG, BIG * 100):
            ok(sym.R(z) < 0, "R(%s) = %s is not negative on the positive tail"
               % (mp.nstr(z, 4), sym.R(z)))
            ok(sym.R(-z) > 0, "R(%s) = %s is not positive on the negative tail"
               % (mp.nstr(-z, 4), sym.R(-z)))
        for t in (xs[-1] * mp.mpf("1.001"), xs[-1] * 2, xs[-1] * 100):
            ok(sym.R(t) < 0, "R(%s) = %s is not negative in the positive tail"
               % (mp.nstr(t, 6), sym.R(t)))
        for t in (ys[-1] * mp.mpf("1.001"), ys[-1] * 2, ys[-1] * 100):
            ok(sym.R(-t) > 0, "R(%s) = %s is not positive in the negative tail"
               % (mp.nstr(-t, 6), sym.R(-t)))
        for i in range(1, 20):
            ok(level_degree(sym, mp.mpf(i) / 20) <= k,
               "deg H_p exceeds k = %d, so rank k+1 would exist" % k)
        print("    a = b = k = %d: R -> b - a = 0 monotonically on both tails, "
              "so neither tau_{k,pm} exists, and deg H_p <= k leaves no rank "
              "k+1" % k)


def sharpness_min_below_k():
    """min(a,b) < k < R.  Here rank k+1 exists, so the statement is not vacuous,
    yet the rank-k critical point is absent on the short side and
    cor:atomic-compactification leaves an endpoint atom: both conclusions of
    cor:rational-band fail."""
    print("\nSharpness of min(a,b) >= k: the short side a = 2 < k = 3 < R = 5")
    xs = [1, mp.mpf("1.5")]
    ys = [mp.mpf("0.5"), mp.mpf("1.5"), mp.mpf("2.5"), mp.mpf("3.5"), mp.mpf("4.5")]
    k = 3
    sym = make_rational("  a = 2, b = 5, k = 3", xs, ys, k)
    aa, bb = sym.a_finite, sym.b_finite
    ok(min(aa, bb) < k < max(aa, bb), "not the case under test")
    for i in range(1, 20):
        ok(level_degree(sym, mp.mpf(i) / 20) == 5,
           "deg H_p != R = 5, so the statement would be vacuous")
    # gap-by-gap on the positive axis: ranks 0 and 1 only, then the tail of
    # rank a = 2 < k, so nothing of radial rank 3 is there
    ok(sym.f(xs[0] / 2) > 0, "f is not positive on (0, x_1)")
    ok(sym.f((xs[0] + xs[1]) / 2) < 0, "f is not negative on (x_1, x_2)")
    for t in (xs[-1] * mp.mpf("1.001"), xs[-1] * 2, xs[-1] * 100, BIG):
        ok(sym.f(t) > 0, "f(%s) is not positive on the tail of rank a = 2"
           % mp.nstr(t, 6))
    # the tail does carry a critical point, since R -> b - a = 3 > 0 there, but
    # its critical value is POSITIVE, which eq:radial-signs excludes: the
    # largest radial rank available on the positive axis is a = 2 < k = 3
    ok(sym.R(BIG) > 0, "R(+infinity) is not positive")
    tail = bisect_R(sym, xs[-1], BIG)
    ok(sym.f(tail) > 0, "the tail critical value f(%s) = %s is not positive"
       % (mp.nstr(tail, 8), mp.nstr(sym.f(tail), 8)))
    ok(aa < k, "a = %d is not below k = %d" % (aa, k))
    t0, t1 = theta(aa, bb, k)
    ok(t0 == 0 and t1 == mp.mpf(1) / 3,
       "endpoint atoms are (%s, %s), expected (0, 1/3)" % (t0, t1))
    print("    a = 2 < k = 3: the positive axis carries radial ranks 0, 1 and "
          "the tail of rank a = 2, and the tail critical value is positive, so "
          "no rank-3 negative-value critical point exists and tau_{3,+} is "
          "undefined; theta_1 = 1/3 > 0 keeps an atom at 1, so both conclusions "
          "of cor:rational-band fail")


# -------------------------------------------------------------------- driver

def main():
    print(__doc__)

    # ---- a = k < b: the new positive-axis configuration
    T1 = witness("T1  rational, a = 1 = k, b = 4, k = 1 (outer tail, k = 1)",
                 [1], [mp.mpf("0.5"), mp.mpf("1.5"), mp.mpf("2.5"), mp.mpf("3.5")], 1)
    T2 = witness("T2  rational, a = 3 = k, b = 5, k = 3 (outer tail, k = 3)",
                 [1, mp.mpf("1.5"), 3],
                 [mp.mpf("0.5"), mp.mpf("1.5"), mp.mpf("2.5"), mp.mpf("3.5"),
                  mp.mpf("4.5")], 3)
    T3 = witness("T3  rational, a = 5 = k, b = 7, k = 5 (outer tail, k = 5)",
                 [1, mp.mpf("1.5"), 3, 4, 5],
                 [mp.mpf("0.5"), mp.mpf("1.5"), mp.mpf("2.5"), mp.mpf("3.5"),
                  mp.mpf("4.5"), mp.mpf("5.5"), mp.mpf("6.5")], 5)

    # ---- b = k < a: the dual, built by swapping the parameter lists
    T4 = witness("T4  rational, a = 4, b = 1 = k, k = 1 (dual of T1)",
                 [mp.mpf("0.5"), mp.mpf("1.5"), mp.mpf("2.5"), mp.mpf("3.5")], [1], 1)
    T5 = witness("T5  rational, a = 5, b = 3 = k, k = 3 (dual of T2)",
                 [mp.mpf("0.5"), mp.mpf("1.5"), mp.mpf("2.5"), mp.mpf("3.5"),
                  mp.mpf("4.5")], [1, mp.mpf("1.5"), 3], 3)
    T6 = witness("T6  rational, a = 7, b = 5 = k, k = 5 (dual of T3)",
                 [mp.mpf("0.5"), mp.mpf("1.5"), mp.mpf("2.5"), mp.mpf("3.5"),
                  mp.mpf("4.5"), mp.mpf("5.5"), mp.mpf("6.5")],
                 [1, mp.mpf("1.5"), 3, 4, 5], 5)

    for sym, k in ((T1, 1), (T2, 3), (T3, 5), (T4, 1), (T5, 3), (T6, 5)):
        run_outer_tail(sym, k)

    # the full thm:principal-pair battery, eq:sigma-band included
    for sym, k in ((T1, 1), (T2, 3), (T3, 5), (T4, 1), (T5, 3), (T6, 5)):
        gp, gm = gaps_for(sym, k)
        run_rational_witness(sym, k, gp, gm)

    print("\nThe involution f -> f^vee, matching each witness to its dual")
    for sym, dual, k in ((T1, T4, 1), (T2, T5, 3), (T3, T6, 5)):
        dual_involution(sym, dual, k)

    atom_arithmetic()
    sharpness_balanced_terminal()
    sharpness_min_below_k()

    print("\nALL PASS -- %d assertions" % S.CHECKS[0])


if __name__ == "__main__":
    main()
