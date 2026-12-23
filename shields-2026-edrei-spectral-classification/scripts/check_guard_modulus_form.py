"""Whether the nonvanishing guard on the modulus form of `lem:circular-rigidity` is needed.

Section: §7 (`subsec:asymptotic-rigidity`), `lem:circular-rigidity`,
\\eqref{eq:angular-monotone}, and `lem:radial-rank`.  The lemma's statement block is
byte-identical in edrei-spectral-classification and toeplitz-newton-boundary, so what is
settled here settles both.  Lean:
`_lean_shared/Shields/Analysis/Complex/PickRigidity.lean` (`numerSq_mul_denomSq_lt`,
`circular_rigidity`), `EdreiClass/PickInfinite.lean` (`eq_or_conj_of_norm_eq`), and the
guard-free pole-free version in `ExtSinc/CircularRigidity.lean`
(`norm_lpSymbol_lt_of_re_lt`, `eq_or_eq_conj_of_norm_eq`).

The lemma states the log-derivative display on the OPEN arc 0 < t < pi and then draws the
modulus conclusion under the guard f(z) != 0, infinity.  Two separate questions are settled
here, and they are not the same question.

  (Q1) Can the display itself be restated on the CLOSED arc [0, pi]?  NO.  Writing
       u = r/x and v = r/y, every term of

         d/dt log|f(r e^{i t})| = gamma r sin t
             + sum_i u_i sin t / ((1 - u_i)^2 + 2 u_i (1 - cos t))
             + sum_j v_j sin t / ((1 + v_j)^2 - 2 v_j (1 - cos t))        (D)

       carries the factor sin t, so at a radius avoiding every x_i and every y_j the
       derivative VANISHES at t = 0 and at t = pi.  A patch extending the display to the
       closed arc would therefore be false.  The endpoint step has to be about the
       FUNCTION -- continuity into [0, infinity] -- and not about its derivative.

  (Q2) Is the guard on the modulus conclusion load-bearing at any radius?  NO, and the
       reason is structural rather than analytic: every zero of f is a positive real x_i
       and every pole a negative real -y_j, so the circle |t| = r carries at most one zero
       (t = r, when r is some x_i) and at most one pole (t = -r, when r is some y_j), and
       those two points are distinct.  An equal-modulus pair at value 0 is therefore
       {r, r} and one at value infinity is {-r, -r}; the remaining pairs are exactly the
       ones the guarded statement already covers.

The configurations that make the endpoints live are constructed, not sampled.  With
gamma = 0, zeros {1, 2} and one pole at -y, the critical-point equation
1/(t - 1) + 1/(t - 2) = 1/(t + y) has a root tau in (1, 2), and tau = y exactly when
3 y^2 - 3 y - 2 = 0, i.e. y = (3 + sqrt(33))/6.  At that symbol the real critical point
tau of `lem:radial-rank`(1) sits at a radius whose t = pi point is a POLE, so the lemma's
"strictly increasing on [0, pi]" is being read at an infinite endpoint.  The reciprocal
symbol -- one zero at x, poles at -1 and -2 -- satisfies the same quadratic and puts the
negative critical point of `lem:radial-rank`(2) at a radius whose t = 0 point is a ZERO.

What is checked:
  1. (D) is positive on the open arc and vanishes at both endpoints at a generic radius:
     the display is sharp as stated and does not extend to [0, pi].
  2. The two tuned symbols really do have tau = y (resp. tau = -x) as a critical point
     with f(tau) < 0, so the endpoint cases are not vacuous.
  3. At those radii t |-> |f(r e^{i t})| is strictly increasing on the closed grid over
     [0, pi] into [0, infinity], and |f(tau)| is the strict minimum (resp. maximum) of
     |f| on the whole circle -- the form `lem:radial-rank` consumes.
  4. The guard-free modulus conclusion holds at those radii, and at the coincident radius
     of the Moebius symbol f(t) = (1 - t)/(1 + t), where r = 1 is at once a zero radius
     and a pole radius: |f| runs from 0 at t = 0 to infinity at t = pi and is injective.
  5. Every value taken off the real axis is finite and nonzero, so no circle carries a
     second zero or a second pole: the structural route of (Q2), sampled.

All claims are asserted.  mpmath at 60 digits.
"""

from mpmath import mp

mp.dps = 60

PI = mp.pi
INF = mp.mpf("+inf")


def logmod(gamma, xs, ys, r, t):
    """log|f(r e^{i t})| in [-inf, +inf], exact at a zero or a pole radius."""
    total = -gamma * r * mp.cos(t)
    omc = 1 - mp.cos(t)
    for x in xs:
        u = r / x
        s = (1 - u) ** 2 + 2 * u * omc
        if s == 0:
            return -INF
        total += mp.log(s) / 2
    for y in ys:
        v = r / y
        s = (1 + v) ** 2 - 2 * v * omc
        if s == 0:
            return INF
        total -= mp.log(s) / 2
    return total


def dlogmod_bracket(gamma, xs, ys, r, t):
    """(D) divided by sin t: the bracket is bounded at t = 0 and t = pi whenever the
    radius avoids every zero and every pole modulus, which is what makes (D) vanish
    there."""
    omc = 1 - mp.cos(t)
    total = gamma * r
    for x in xs:
        u = r / x
        total += u / ((1 - u) ** 2 + 2 * u * omc)
    for y in ys:
        v = r / y
        total += v / ((1 + v) ** 2 - 2 * v * omc)
    return total


def dlogmod(gamma, xs, ys, r, t):
    """The closed form (D)."""
    return mp.sin(t) * dlogmod_bracket(gamma, xs, ys, r, t)


def fval(gamma, xs, ys, z):
    """f(z) = e^{-gamma z} prod (1 - z/x_i) / prod (1 + z/y_j), by complex arithmetic."""
    num = mp.exp(-gamma * z)
    for x in xs:
        num *= 1 - z / x
    den = mp.mpc(1)
    for y in ys:
        den *= 1 + z / y
    return num / den


def pickR(gamma, xs, ys, t):
    """R(t) = -t f'(t)/f(t) of \\eqref{eq:PickR}; its zeros are the critical points."""
    total = gamma * t
    for x in xs:
        total -= t / (t - x)
    for y in ys:
        total += t / (t + y)
    return total


# --- the two tuned symbols ----------------------------------------------------
# 3 y^2 - 3 y - 2 = 0 puts the critical point exactly on the pole modulus.
Y_STAR = (3 + mp.sqrt(33)) / 6

# lem:radial-rank(1): tau > 0, and t = pi on |t| = tau is the pole -y.
POLE_END = (mp.mpf(0), [mp.mpf(1), mp.mpf(2)], [Y_STAR])
# lem:radial-rank(2): tau < 0, and t = 0 on |t| = |tau| is the zero x.
ZERO_END = (mp.mpf(0), [Y_STAR], [mp.mpf(1), mp.mpf(2)])
# both endpoints live at once: r = 1 is a zero radius and a pole radius.
COINCIDENT = (mp.mpf(0), [mp.mpf(1)], [mp.mpf(1)])

GENERIC = (mp.mpf(0), [mp.mpf(1), mp.mpf(2), mp.mpf(3)], [mp.mpf(1) / 2, mp.mpf(5)])

print("1. the display is sharp on the open arc and false on the closed one")
gamma, xs, ys = GENERIC
for r in [mp.mpf(3) / 4, mp.mpf(3) / 2, mp.mpf(4), mp.mpf(10) ** 3]:
    for t in [mp.mpf(10) ** -8, mp.mpf(1) / 10, PI / 3, PI / 2,
              PI - mp.mpf(1) / 10, PI - mp.mpf(10) ** -8]:
        assert dlogmod(gamma, xs, ys, r, t) > 0, (r, t)
    # neither endpoint is a zero or a pole radius here, so the bracket stays bounded
    # and (D) = sin t * bracket vanishes at both ends
    assert min(abs(r - x) for x in xs) > 0 and min(abs(r - y) for y in ys) > 0
    for t in [mp.mpf(0), PI]:
        br = dlogmod_bracket(gamma, xs, ys, r, t)
        assert 0 < br < mp.mpf(10) ** 8, (r, t, br)
    assert dlogmod(gamma, xs, ys, r, mp.mpf(0)) == 0, r
    # mp.pi is not an exact rational, so sin(PI) is at the working precision, not 0
    assert abs(dlogmod(gamma, xs, ys, r, PI)) < mp.mpf(10) ** -55, r
print("   r = 3/4, 3/2, 4, 1000:  (D) > 0 on 0 < t < pi, bracket bounded at both ends,")
print("   (D) = 0 at t = 0 and at working precision at t = pi, so")
print("   \\eqref{eq:angular-monotone} cannot be restated on the closed arc")

print("2. the tuned symbols put a critical point on a zero/pole radius")
gamma, xs, ys = POLE_END
tau_p = Y_STAR
assert abs(pickR(gamma, xs, ys, tau_p)) < mp.mpf(10) ** -50, pickR(gamma, xs, ys, tau_p)
assert xs[0] < tau_p < xs[1], tau_p
f_p = fval(gamma, xs, ys, mp.mpc(tau_p))
assert abs(f_p.imag) < mp.mpf(10) ** -50 and f_p.real < 0, f_p
assert min(abs(tau_p - y) for y in ys) == 0
print("   tau_+ = %s: R(tau_+) = %s, f(tau_+) = %s, and |tau_+| is the pole modulus"
      % (mp.nstr(tau_p, 12), mp.nstr(pickR(gamma, xs, ys, tau_p), 3),
         mp.nstr(f_p.real, 12)))

gamma, xs, ys = ZERO_END
tau_m = -Y_STAR
assert abs(pickR(gamma, xs, ys, tau_m)) < mp.mpf(10) ** -50, pickR(gamma, xs, ys, tau_m)
assert -ys[1] < tau_m < -ys[0], tau_m
f_m = fval(gamma, xs, ys, mp.mpc(tau_m))
assert abs(f_m.imag) < mp.mpf(10) ** -50 and f_m.real < 0, f_m
assert min(abs(abs(tau_m) - x) for x in xs) == 0
print("   tau_- = %s: R(tau_-) = %s, f(tau_-) = %s, and |tau_-| is a zero"
      % (mp.nstr(tau_m, 12), mp.nstr(pickR(gamma, xs, ys, tau_m), 3),
         mp.nstr(f_m.real, 12)))

print("3. strict increase into [0, inf] on the closed arc, at exactly those radii")
GRID = [PI * mp.mpf(i) / 600 for i in range(601)]
CASES = [("pole endpoint", POLE_END, tau_p),
         ("zero endpoint", ZERO_END, abs(tau_m)),
         ("coincident", COINCIDENT, mp.mpf(1))]
for name, (gamma, xs, ys), r in CASES:
    vals = [logmod(gamma, xs, ys, r, t) for t in GRID]
    for i in range(len(vals) - 1):
        assert vals[i] < vals[i + 1], (name, i, vals[i], vals[i + 1])
    assert vals[0] == min(vals) and vals[-1] == max(vals), name
    assert vals.count(vals[0]) == 1 and vals.count(vals[-1]) == 1, name
    print("   %-14s r = %s: log|f| runs %s -> %s, strictly, on 601 points"
          % (name, mp.nstr(r, 10), mp.nstr(vals[0], 6), mp.nstr(vals[-1], 6)))

# lem:radial-rank's own consumption: the extremum is at the critical point and nowhere else
gamma, xs, ys = POLE_END
base = logmod(gamma, xs, ys, tau_p, mp.mpf(0))
# cross-route: the same value from complex arithmetic rather than the factor form
assert abs(base - mp.log(abs(fval(gamma, xs, ys, mp.mpc(tau_p))))) < mp.mpf(10) ** -50
for t in GRID[1:]:
    assert logmod(gamma, xs, ys, tau_p, t) > base, t
print("   lem:radial-rank(1): |f(tau_+)| is the strict minimum of |f| on |t| = tau_+")

gamma, xs, ys = ZERO_END
top = logmod(gamma, xs, ys, abs(tau_m), PI)
for t in GRID[:-1]:
    assert logmod(gamma, xs, ys, abs(tau_m), t) < top, t
print("   lem:radial-rank(2): |f(tau_-)| is the strict maximum of |f| on |t| = |tau_-|")

print("4. the guard-free modulus conclusion at those radii")
for name, (gamma, xs, ys), r in CASES:
    # the only point of the circle at value 0 is t = 0, and at value infinity is t = pi
    zeros_on = [t for t in GRID if logmod(gamma, xs, ys, r, t) == -INF]
    poles_on = [t for t in GRID if logmod(gamma, xs, ys, r, t) == INF]
    assert zeros_on in ([], [mp.mpf(0)]), (name, zeros_on)
    assert poles_on in ([], [PI]), (name, poles_on)
    # injectivity on [0, pi] in extended values, hence w = z or w = conj z on the circle
    vals = [logmod(gamma, xs, ys, r, t) for t in GRID]
    for i in range(len(vals)):
        for j in range(i + 1, len(vals)):
            assert vals[i] < vals[j], (name, i, j)
        if i:
            assert vals[i] != vals[0] and vals[i] != vals[-1] or i == len(vals) - 1
    print("   %-14s value 0 only at t = 0 (%d pt), value inf only at t = pi (%d pt),"
          " and |f| injective on [0, pi]" % (name, len(zeros_on), len(poles_on)))

print("5. off the real axis f is finite and nonzero, so no circle carries a second"
      " zero or pole")
for name, (gamma, xs, ys), _ in CASES + [("generic", GENERIC, None)]:
    for r in [mp.mpf(1) / 3, mp.mpf(1), Y_STAR, mp.mpf(2), mp.mpf(7)]:
        for t in [mp.mpf(10) ** -12, mp.mpf(1) / 5, PI / 2, 3 * PI / 4,
                  PI - mp.mpf(10) ** -12]:
            v = fval(gamma, xs, ys, r * mp.exp(mp.mpc(0, 1) * t))
            assert abs(v) > 0 and abs(v) < INF, (name, r, t, v)
print("   every sampled nonreal point has 0 < |f| < inf")

print("ALL PASS")
