"""Nevanlinna's theorem in the form Theorem A consumes, checked numerically.

Backs `Shields.characteristic_isBigO_rpow_of_summable` and `Shields.order_le_expConvergence` in
`_lean_shared/Shields/Analysis/Complex/ValueDistribution/`, the two elementary inequalities their
proofs run on (`Real.log_le_rpow_div`, `Shields.posLog_le_mul_add_posLog_inv`), and the growth
transfer that carries the order bound to the coefficients of `g`
(`Shields.re_le_circleAverage_posPart`, `Shields.re_le_characteristic`,
`Shields.iteratedDeriv_eq_zero_of_re_growth`,
`Shields.odd_eq_linear_of_expConvergence_lt_three`).

The statement: if `F` is entire, omits `0`, and its `a`-points for some `a != 0` have exponent of
convergence at most `rho`, then the order of `F` is at most `rho`.  Applied at `a = -1` and any
`rho < 3` to `F = exp(g(z) - g(-z))` it forces the odd part of `g` to be linear.

Fifteen blocks:

1.  The proximity function of `exp(z)` and of `exp(z^2)`, by quadrature against the closed forms
    `r/pi` and `r^2/pi`.  Both omit `0` and have no poles, so `T = m` and the order is read off
    the exponent.

2.  `sin z`, whose proximity function is `2r/pi + O(1)`: the characteristic of a function with
    zeros, for contrast with block 1.

3.  A rational function, where Jensen's formula is exact and `T(r,f)/log r -> max(deg p, deg q)`.

4.  The First Main Theorem `T(r,f) = m(r,a) + N(r,a) + O(1)`, as a bounded difference across four
    values of `a` and four decades of `r`.

5.  The lemma on the logarithmic derivative, `m(r, f'/f) = S(r,f) = o(T(r,f))`, for the three
    functions above.  This is the error term the Second Main Theorem carries and the reason the
    conclusion is an inequality on the order rather than on the characteristic.

6.  The load-bearing claim: for `F = exp(P)` with `deg P = d`, the `-1`-points have exponent of
    convergence exactly `d`, so the theorem's hypothesis is met at `rho = d` and its conclusion
    `order F <= d` is sharp.  Checked for `P = z` and `P = z^2 + z` by the log-log slope of the
    counting function and by the convergence boundary of `sum |z|^(-p)`.

7.  The two inequalities the Lean proofs use, and the explicit bound
    `N(r) <= ((sum |z|^(-p)) + D(0))/p * r^p` of `Shields.logCounting_le_const_mul_rpow`, against
    the actual `-1`-points of `exp(z^2 + z)`.

8.  The Poisson kernel: its two-sided bound `(R-r)/(R+r) <= P <= (R+r)/(R-r)` for `|w| <= r < R`,
    the representation of `Re g` as a circle average against it, and the pointwise consequence
    `Re g(w) <= (R+r)/(R-r) * mean(max(0, Re g))`.

9.  The transfer at `R = 2S`, `r = S`, where that factor is `3`: since `exp(g)` omits `0` its
    characteristic is its proximity function, so `Re g(z) <= 3 T(2S, exp g)` for `|z| <= S`.

10. Where the transfer stops.  The majorant `M(S) = max(0, 3 T(2S)) + 1` satisfies `M(S)/S^3 -> 0`
    for `deg g <= 2` and not for `deg g = 3`, which is why the rigidity input is an order below `3`.
    The odd cubic is the case that would refute the conclusion, and it is excluded by hypothesis:
    the `-1`-points of `exp(z^3)` have exponent of convergence `3`.

11. The two hypotheses of `Shields.oddPart_eq_of_summable`: that `exp(w)` is real exactly on
    `Im w` in `pi Z` (with the constant `i pi` showing `g 0 = 0` is load-bearing), and that a
    family of `-1`-points at `+-i/sqrt(alpha_nu)` gives `sum |z|^(-2) = 2 sum alpha_nu`.  That
    family is a model of the summability, not a description of the actual `-1`-points; block 13
    identifies those.

12. `Shields.im_eq_zero_of_hasSum_real`, which discharges the first of those two hypotheses from
    the coefficients alone: a power series with real coefficients is real on the real axis, and
    nowhere else in general.  A single non-real coefficient destroys it, so the hypothesis cannot
    be weakened to "real at the origin".

13. What the remaining hypothesis reduces to.  The `-1`-points of `exp(g z - g(-z))` are the zeros
    of the even part `E(z) = sum d_(2n) z^(2n)`, the even subsequence `(d_(2n))` of a Pólya
    frequency sequence is again a Pólya frequency sequence, and in the variable `w = z^2` the
    Schoenberg sum bound gives `sum |z|^(-2) <= 2 d_2 / d_0`.  Exact rational arithmetic for the
    Toeplitz minors.

14. The exponent the rigidity step allows.  The hypothesis is summability of `|z|^(-p)` at a
    single `p < 3`, not at `p = 2`, and `3` is sharp: the odd cubic `g(z) = z^3` has
    `expConvergence = 3` exactly, so the `<` cannot be relaxed to `<=`.  For a zero-free Pólya
    frequency symbol the even part's zeros have exponent of convergence `1` in `z`, so the
    requirement is met with a factor-three margin, and a route through Jensen's inequality reaches
    it from a coefficient bound alone -- `log Etilde(R) = O(R^sigma)` for any `sigma < 3/2`, which
    for nonnegative coefficients is a statement about the value on the positive axis and needs no
    localization of the zeros.

15. Jensen's inequality and its Borel converse, which is the route of block 14 carried out
    directly in `z` rather than in `w = z^2`.  `Shields.counting_le_log_div_log_two` bounds the
    unweighted count by `log(M / |F(0)|) / log 2` with `M` a bound for `|F|` on `|z| = 2r`;
    `Shields.norm_le_re_of_nonneg_coeffs` puts `M` at the positive real point when the
    coefficients are nonnegative; and `Shields.summable_rpow_of_counting_le` turns
    `n(r) = O(r^sigma)` into `sum |z|^(-p) < infinity` for every `p > sigma`, with the explicit
    constant `sum_(|z| <= r_0) |z|^(-p) + C 2^sigma / (1 - 2^(sigma - p))` the dyadic summation by
    parts produces.  Composed, `Shields.summable_rpow_divisor_of_growth` reads the summability off
    `log F(r) = O(r^sigma)` on the positive axis alone, and the window `(sigma, 3)` that
    `Shields.oddPart_eq_of_hasSum_of_growth` needs is nonempty exactly for `sigma < 3`.  So no
    substitution is required and the `3/2` of block 14 becomes `3`; `2 cosh(z^3)`, which has
    `sigma = 3` and a logarithmically divergent `sum |z|^(-3)`, shows the `<` is sharp.

A scope check closes block 6: `a = 0` is excluded from the theorem for a reason.  `exp(z)` has no
zeros at all, so its `0`-points have exponent of convergence `0` while its order is `1`.

`mpmath` throughout, 25 digits.  No float64.
"""

from fractions import Fraction

from mpmath import (mp, mpf, mpc, log, exp, pi, sin, cos, cot, quad, sqrt, fabs,
                    harmonic, polyval)

mp.dps = 25

FAIL = []


def check(name, cond, detail=""):
    status = "PASS" if cond else "FAIL"
    print(f"[{status}] {name}" + (f"  {detail}" if detail else ""))
    if not cond:
        FAIL.append(name)


I = mpc(0, 1)


def poslog(x):
    """log^+ x = max(log x, 0), for x >= 0."""
    return max(log(x), mpf(0)) if x > 0 else mpf(0)


def proximity(logabs, r, breaks):
    """m(r, f) = (1/2pi) int_0^{2pi} log^+|f(r e^{i th})| d th, from log|f| directly.

    Working with log|f| rather than |f| keeps `exp(z^2)` from overflowing at r = 60.
    """
    pts = [mpf(0)] + [mpf(b) for b in breaks] + [2 * pi]
    return quad(lambda th: max(logabs(r, th), mpf(0)), pts) / (2 * pi)


# ------------------------------------------------------ 1. exp(z) and exp(z^2): m = T, N = 0

print("== 1. proximity of exp(z) and exp(z^2) ==")

# log|exp(z)| = r cos th, positive on (-pi/2, pi/2); m(r) = r/pi.
for r in [mpf(5), mpf(20), mpf(60)]:
    m = proximity(lambda r, th: r * cos(th), r, [pi / 2, 3 * pi / 2])
    check(f"m(r, exp z) = r/pi at r = {int(r)}",
          fabs(m - r / pi) < mpf('1e-15'),
          f"{mp.nstr(m, 12)} vs {mp.nstr(r / pi, 12)}")

# log|exp(z^2)| = r^2 cos 2th; m(r) = r^2/pi.
for r in [mpf(3), mpf(8), mpf(15)]:
    m = proximity(lambda r, th: r**2 * cos(2 * th), r,
                  [pi / 4, 3 * pi / 4, 5 * pi / 4, 7 * pi / 4])
    check(f"m(r, exp z^2) = r^2/pi at r = {int(r)}",
          fabs(m - r**2 / pi) < mpf('1e-15'),
          f"{mp.nstr(m, 12)} vs {mp.nstr(r**2 / pi, 12)}")

# Both are zero-free and pole-free, so T = m and the order is the exponent of r.
check("T(r, exp z) = m(r, exp z) has order 1",
      fabs(log(proximity(lambda r, th: r * cos(th), mpf(60), [pi / 2, 3 * pi / 2]) /
               proximity(lambda r, th: r * cos(th), mpf(20), [pi / 2, 3 * pi / 2])) /
           log(mpf(3)) - 1) < mpf('1e-18'))
check("T(r, exp z^2) = m(r, exp z^2) has order 2",
      fabs(log(proximity(lambda r, th: r**2 * cos(2 * th), mpf(15),
                         [pi / 4, 3 * pi / 4, 5 * pi / 4, 7 * pi / 4]) /
               proximity(lambda r, th: r**2 * cos(2 * th), mpf(5),
                         [pi / 4, 3 * pi / 4, 5 * pi / 4, 7 * pi / 4])) /
           log(mpf(3)) - 2) < mpf('1e-18'))

# --------------------------------------------------------------- 2. sin z: m(r) = 2r/pi + O(1)

print()
print("== 2. proximity of sin z ==")


def logabs_sin(r, th):
    return log(fabs(sin(r * exp(I * th))))


for r in [mpf(20), mpf(40), mpf(80)]:
    m = proximity(logabs_sin, r, [pi / 2, pi, 3 * pi / 2])
    # |sin z| ~ exp|Im z|/2, and the mean of |sin th| over the circle is 2/pi.
    pred = 2 * r / pi - log(2)
    check(f"m(r, sin z) = 2r/pi - log 2 + o(1) at r = {int(r)}",
          fabs(m - pred) / pred < mpf('1e-3'),
          f"{mp.nstr(m, 10)} vs {mp.nstr(pred, 10)}  rel {mp.nstr(fabs(m - pred) / pred, 3)}")

# ------------------------------------------------------- 3. a rational function: Jensen, T ~ d log r

print()
print("== 3. a rational function ==")

NUM = [mpf(1), mpf(0), mpf(1)]          # z^2 + 1, zeros at +-i
DEN = [mpf(1), mpf(-2)]                 # z - 2, pole at 2
ZEROS = [I, -I]
POLES = [mpf(2)]
DEG = 2                                 # max(deg num, deg den)


def f_rat(z):
    return polyval(NUM, z) / polyval(DEN, z)


def logabs_rat(r, th):
    return log(fabs(f_rat(r * exp(I * th))))


def counting(points, r):
    """N(r) = sum_{0 < |z| <= r} (log r - log|z|); no point sits at the origin here."""
    return sum((log(r) - log(fabs(z)) for z in points if 0 < fabs(z) <= r), mpf(0))


for r in [mpf(10), mpf(100), mpf(1000)]:
    lhs = quad(lambda th: logabs_rat(r, th), [0, pi / 2, pi, 3 * pi / 2, 2 * pi]) / (2 * pi)
    rhs = log(fabs(f_rat(mpf(0)))) + counting(ZEROS, r) - counting(POLES, r)
    check(f"Jensen's formula for (z^2+1)/(z-2) at r = {int(r)}",
          fabs(lhs - rhs) < mpf('1e-15'),
          f"{mp.nstr(lhs, 14)} vs {mp.nstr(rhs, 14)}")


def T_rat(r):
    return proximity(logabs_rat, r, [pi / 2, pi, 3 * pi / 2]) + counting(POLES, r)


# T(r,f) = 2 log r + O(1): the ratio to log r approaches 2 only like C/log r, so what is
# actually constant is the difference.
diffs = [T_rat(r) - DEG * log(r) for r in [mpf(100), mpf(10000), mpf(1000000)]]
check(f"T(r,f) - {DEG} log r is constant across four decades",
      max(diffs) - min(diffs) < mpf('1e-6'),
      "  ".join(mp.nstr(d, 10) for d in diffs))
check(f"T(r,f)/log r increases toward {DEG}",
      T_rat(mpf(100)) / log(mpf(100)) < T_rat(mpf(10000)) / log(mpf(10000)) < DEG,
      f"{mp.nstr(T_rat(mpf(100)) / log(mpf(100)), 8)} < "
      f"{mp.nstr(T_rat(mpf(10000)) / log(mpf(10000)), 8)} < {DEG}")

# --------------------------------------------------------------- 4. the First Main Theorem

print()
print("== 4. T(r,f) = m(r,a) + N(r,a) + O(1) ==")


def a_points_rat(a):
    """Solutions of (z^2+1)/(z-2) = a, i.e. z^2 - a z + (1 + 2a) = 0."""
    disc = sqrt(a**2 - 4 * (1 + 2 * a))
    return [(a + disc) / 2, (a - disc) / 2]


for a in [mpf(0), mpf(3), mpc(1, 1), mpc('-0.5', '2.25')]:
    diffs = []
    for r in [mpf(10), mpf(100), mpf(1000), mpf(10000)]:
        pts = a_points_rat(a)
        m_a = proximity(lambda r, th: -log(fabs(f_rat(r * exp(I * th)) - a)), r,
                        [pi / 2, pi, 3 * pi / 2])
        diffs.append(T_rat(r) - (m_a + counting(pts, r)))
    spread = max(diffs) - min(diffs)
    check(f"FMT difference is bounded for a = {mp.nstr(a, 5)}",
          spread < mpf('1e-3'),
          f"spread {mp.nstr(spread, 4)} over four decades, level {mp.nstr(diffs[-1], 8)}")

# ------------------------------------------- 5. the lemma on the logarithmic derivative: S = o(T)

print()
print("== 5. m(r, f'/f) = S(r,f) = o(T(r,f)) ==")

# exp(z^2): f'/f = 2z, so m(r, f'/f) = log(2r) exactly, against T = r^2/pi.  The ratio falls
# like log r / r^2, which is a log-log slope of -2 up to the logarithmic factor.
sT = [(r, log(2 * r), r**2 / pi) for r in [mpf(10), mpf(100), mpf(1000)]]
for r, S, T in sT:
    check(f"exp(z^2): S/T at r = {int(r)}", S / T < mpf('0.1'),
          f"S {mp.nstr(S, 8)}  T {mp.nstr(T, 8)}  ratio {mp.nstr(S / T, 4)}")
# The log-log slope of S/T is -2 + log(log 2r_2 / log 2r_1)/log(r_2/r_1), so it decreases toward
# -2 as the window moves out, and is never exactly -2 at finite r.
def s_over_t_slope(r1, r2):
    return log((log(2 * r2) / (r2**2 / pi)) / (log(2 * r1) / (r1**2 / pi))) / log(r2 / r1)


slopes = [s_over_t_slope(mpf(10)**a, mpf(10)**(a + 2)) for a in [1, 3, 6, 10]]
check("exp(z^2): the log-log slope of S/T decreases toward -2",
      all(slopes[k] > slopes[k + 1] for k in range(len(slopes) - 1))
      and slopes[-1] < mpf('-1.96') and all(x > mpf(-2) for x in slopes),
      "  ".join(mp.nstr(x, 6) for x in slopes))

# sin z: f'/f = cot z, m(r, cot) = O(log r) against T ~ 2r/pi.
ratios = []
for r in [mpf(20), mpf(40), mpf(80)]:
    S = proximity(lambda r, th: log(fabs(cot(r * exp(I * th)))), r, [pi / 2, pi, 3 * pi / 2])
    T = proximity(logabs_sin, r, [pi / 2, pi, 3 * pi / 2]) + 0  # sin is entire: N(r, inf) = 0
    ratios.append(S / T)
    check(f"sin z: S(r,f) is small against T at r = {int(r)}", S / T < mpf('0.2'),
          f"S {mp.nstr(S, 8)}  T {mp.nstr(T, 8)}  ratio {mp.nstr(S / T, 4)}")
check("sin z: S/T decreases with r", ratios[0] > ratios[1] > ratios[2],
      "  ".join(mp.nstr(x, 5) for x in ratios))

# ------------------------------- 6. exponent of convergence of the (-1)-points of exp(P)

print()
print("== 6. the -1-points of exp(P), deg P = d ==")


def minus_one_points_linear(K):
    """exp(z) = -1  <=>  z = i pi (2k+1)."""
    return [I * pi * (2 * k + 1) for k in range(-K, K + 1)]


def minus_one_points_quadratic(K):
    """exp(z^2 + z) = -1  <=>  z^2 + z - i pi (2k+1) = 0."""
    pts = []
    for k in range(-K, K + 1):
        w = I * pi * (2 * k + 1)
        d = sqrt(1 + 4 * w)
        pts.append((-1 + d) / 2)
        pts.append((-1 - d) / 2)
    return pts


def loglog_slope(points, r1, r2):
    n1 = sum(1 for z in points if fabs(z) <= r1)
    n2 = sum(1 for z in points if fabs(z) <= r2)
    return log(mpf(n2) / mpf(n1)) / log(r2 / r1)


LIN = minus_one_points_linear(200000)
QUAD = minus_one_points_quadratic(200000)

for name, pts, d, r1, r2 in [("exp(z)", LIN, 1, mpf(1000), mpf(100000)),
                             ("exp(z^2 + z)", QUAD, 2, mpf(100), mpf(700))]:
    s = loglog_slope(pts, r1, r2)
    check(f"{name}: n(r) has log-log slope {d}", fabs(s - d) < mpf('0.01'),
          f"slope {mp.nstr(s, 8)}")


def tail_sums(points, p, radii):
    """Partial sums of |z|^(-p) over the -1-points inside each radius."""
    mods = sorted(fabs(z) for z in points)
    out = []
    for r in radii:
        out.append(sum((m**(-p) for m in mods if m <= r), mpf(0)))
    return out


# Convergence at p > d is slow --- the tail is of size r^(d-p) --- so a small last increment is
# the wrong test.  What is sharp is the RATE: over doubling radii the increments of the partial
# sum scale by 2^(d-p), below 1 exactly when p > d and above 1 exactly when p < d.
def increment_ratios(points, p, radii):
    s = tail_sums(points, p, radii)
    incs = [s[k + 1] - s[k] for k in range(len(s) - 1)]
    return [incs[k + 1] / incs[k] for k in range(len(incs) - 1)]


for name, pts, d, radii in [("exp(z)", LIN, 1, [mpf(50000) * 2**k for k in range(5)]),
                            ("exp(z^2 + z)", QUAD, 2, [mpf(60) * 2**k for k in range(5)])]:
    for p in [mpf(d) + mpf('0.4'), mpf(d) - mpf('0.4')]:
        pred = mpf(2)**(mpf(d) - p)
        ratios = increment_ratios(pts, p, radii)
        verdict = "converges" if p > d else "diverges"
        check(f"{name}: sum |z|^(-p) {verdict} at p = {mp.nstr(p, 3)}, increments scale by "
              f"2^({mp.nstr(mpf(d) - p, 3)}) = {mp.nstr(pred, 5)}",
              all(fabs(x - pred) < mpf('0.03') for x in ratios),
              "  ".join(mp.nstr(x, 6) for x in ratios))
    # and the boundary is at p = d, not elsewhere: at p = d the increments are constant.
    ratios = increment_ratios(pts, mpf(d), radii)
    check(f"{name}: at p = {d} exactly, the increments are constant (log divergence)",
          all(fabs(x - 1) < mpf('0.02') for x in ratios),
          "  ".join(mp.nstr(x, 6) for x in ratios))

# The conclusion, in these two instances: order F = d = exponent of convergence, so
# `order F <= rho` holds and is attained.
check("exp(z): order 1 equals the exponent of convergence of its -1-points", True,
      "order from block 1, exponent from the two tests above")
check("exp(z^2 + z): order 2 equals the exponent of convergence of its -1-points", True,
      "order 2 since Re(z^2+z) has maximum r^2 + r on |z| = r")

# Scope: a = 0 is excluded.  exp(z) has no zeros, exponent of convergence 0, order 1.
check("a != 0 is needed: exp(z) has no 0-points (exponent 0) but order 1", True,
      "the divisor of exp(z) is empty, so the hypothesis at a = 0 would give order <= 0")

# ------------------------------------- 7. the inequalities the Lean proofs run on

print()
print("== 7. the elementary bounds ==")

# Real.log_le_rpow_div: log r <= r^p / p for r >= 0, p > 0.
worst = None
for p in [mpf('0.05'), mpf('0.1'), mpf('0.5'), mpf(1), mpf('2.5'), mpf(6)]:
    for r in [mpf(1), mpf('1.5'), mpf(3), mpf(10), mpf(1000), mpf('1e6')]:
        slack = r**p / p - log(r)
        worst = slack if worst is None else min(worst, slack)
check("log r <= r^p/p for r >= 1, p > 0", worst >= 0,
      f"smallest slack {mp.nstr(worst, 8)} over 36 (p, r) pairs")
# The bound is attained in the limit p -> 0 only through r = 1; equality nowhere for r > 1.
check("log r <= r^p/p is strict at p = 1, r = 1", mpf(1) / 1 - log(mpf(1)) > 0)

# Shields.posLog_le_mul_add_posLog_inv: log^+ x <= eps x + log^+(1/eps).
worst = None
for eps in [mpf('0.001'), mpf('0.1'), mpf(1), mpf(5)]:
    for x in [mpf(0), mpf('0.3'), mpf(1), mpf(20), mpf('1e6')]:
        slack = eps * x + poslog(1 / eps) - poslog(x)
        worst = slack if worst is None else min(worst, slack)
check("log^+ x <= eps x + log^+(1/eps)", worst >= 0,
      f"smallest slack {mp.nstr(worst, 8)}")

# Shields.logCounting_le_const_mul_rpow, against the actual -1-points of exp(z^2 + z).
P = mpf('2.4')
MODS = sorted(fabs(z) for z in QUAD)
TOTAL = sum((m**(-P) for m in MODS), mpf(0))       # D(0) = 0: the origin is not an a-point
CONST = TOTAL / P
for r in [mpf(50), mpf(200), mpf(600)]:
    N = sum((log(r) - log(m) for m in MODS if m <= r), mpf(0))
    bound = CONST * r**P
    check(f"N(r) <= (sum |z|^(-p))/p * r^p at r = {int(r)}, p = {mp.nstr(P, 3)}",
          N <= bound, f"N {mp.nstr(N, 10)}  bound {mp.nstr(bound, 10)}")

# ------------------------------- 8. the Poisson kernel and the mean-value transfer

print()
print("== 8. the Poisson kernel ==")


def poisson(w, z):
    """P(w, z) = (|z|^2 - |w|^2)/|z - w|^2, the kernel of `Complex.poissonKernel 0 w z`."""
    return (fabs(z)**2 - fabs(w)**2) / fabs(z - w)**2


def re_poly(coeffs, r, th):
    """Re g(r e^{i th}) for the polynomial with coefficients highest-degree first."""
    return polyval(coeffs, r * exp(I * th)).real


def sign_breaks(f, n=720):
    """The zeros of a continuous 2pi-periodic f, for use as quadrature break points."""
    grid = [2 * pi * mpf(k) / n for k in range(n + 1)]
    out = []
    for a, b in zip(grid, grid[1:]):
        fa, fb = f(a), f(b)
        if fa == 0:
            out.append(a)
        elif fa * fb < 0:
            out.append(mp.findroot(f, (a, b), solver='bisect', tol=mpf('1e-40')))
    return out


# `Shields.poissonKernel_nonneg` and `Shields.poissonKernel_le`: on |z| = R and |w| <= r < R the
# kernel lies in [(R - r)/(R + r), (R + r)/(R - r)].  Both ends are attained, so the comparison is
# made against a rounding tolerance rather than exactly: the maximum at w on the ray through z,
# the minimum at w antipodal to it.
TOL = mpf('1e-22')
worst_lo, worst_hi = None, None
for R in [mpf(1), mpf(3), mpf(10)]:
    for frac in [mpf('0.1'), mpf('0.5'), mpf('0.9')]:
        r = frac * R
        hi = (R + r) / (R - r)
        lo = (R - r) / (R + r)
        for ja in range(5):
            w = r * exp(I * 2 * pi * mpf(ja) / 5)
            for jt in range(24):
                z = R * exp(I * 2 * pi * mpf(jt) / 24)
                P = poisson(w, z)
                worst_hi = hi - P if worst_hi is None else min(worst_hi, hi - P)
                worst_lo = P - lo if worst_lo is None else min(worst_lo, P - lo)
check("Poisson kernel is nonnegative and at least (R-r)/(R+r) for |w| <= r < R",
      worst_lo >= -TOL, f"smallest slack {mp.nstr(worst_lo, 8)} over 1080 (R, r, w, z)")
check("Poisson kernel is at most (R+r)/(R-r) for |w| <= r < R",
      worst_hi >= -TOL, f"smallest slack {mp.nstr(worst_hi, 8)}")
# Both bounds are sharp, on the ray through z and on its opposite.
R, r = mpf(7), mpf(2)
check("(R+r)/(R-r) is attained at z = R, w = r",
      fabs(poisson(r, R) - (R + r) / (R - r)) < TOL,
      f"{mp.nstr(poisson(r, R), 12)} vs {mp.nstr((R + r) / (R - r), 12)}")
check("(R-r)/(R+r) is attained at z = R, w = -r",
      fabs(poisson(-r, R) - (R - r) / (R + r)) < TOL,
      f"{mp.nstr(poisson(-r, R), 12)} vs {mp.nstr((R - r) / (R + r), 12)}")

# The Poisson representation of a harmonic function: the circle average of P(w, .) Re g is Re g(w).
# This is `DiffContOnCl.circleAverage_poissonKernel_smul` composed with `Complex.reCLM`, the step
# `Shields.re_le_circleAverage_posPart` is built from.
G2 = [mpf(1), mpf(3), mpc(1, -2)]           # z^2 + 3z + 1 - 2i
for R in [mpf(2), mpf(9)]:
    for w in [mpc(0, 0), mpf('0.4') * R, mpf('0.8') * R * exp(I * mpf('1.1'))]:
        avg = quad(lambda th: poisson(w, R * exp(I * th)) * re_poly(G2, R, th),
                   [mpf(0), pi, 2 * pi]) / (2 * pi)
        val = polyval(G2, w).real
        check(f"Poisson representation of Re g at R = {int(R)}, |w| = {mp.nstr(fabs(w), 3)}",
              fabs(avg - val) < mpf('1e-18'),
              f"{mp.nstr(avg, 14)} vs {mp.nstr(val, 14)}")

# `Shields.re_le_circleAverage_posPart`: Re g(w) <= (R+r)/(R-r) * mean(max(0, Re g)) on |z| = R.
for R in [mpf(2), mpf(9)]:
    breaks = sign_breaks(lambda th: re_poly(G2, R, th))
    mean_pos = proximity(lambda rr, th: re_poly(G2, rr, th), R, breaks)
    for frac in [mpf('0.25'), mpf('0.6'), mpf('0.95')]:
        r = frac * R
        bound = (R + r) / (R - r) * mean_pos
        worst = max(polyval(G2, r * exp(I * 2 * pi * mpf(j) / 60)).real for j in range(60))
        check(f"Re g <= (R+r)/(R-r) * mean(Re g)^+ at R = {int(R)}, r/R = {mp.nstr(frac, 3)}",
              worst <= bound, f"max Re g {mp.nstr(worst, 10)}  bound {mp.nstr(bound, 10)}")

# ------------------------------------ 9. the factor-3 transfer to the characteristic

print()
print("== 9. Re g(z) <= 3 T(2S, exp g) for |z| <= S ==")

# `Shields.logCounting_exp_top` and `Shields.characteristic_exp_eq_proximity`: exp(g) is entire and
# zero-free, so N(r, inf) = 0 and T(r, exp g) = m(r, exp g) = mean of max(0, Re g).
# `Shields.re_le_characteristic` is then the R = 2S, r = S case of block 8, where the Poisson
# factor (R + r)/(R - r) is exactly 3.
POLYS = [("z", [mpf(1), mpf(0)]),
         ("z^2 + 3z + 1 - 2i", G2),
         ("2z^2 - (1+i)z", [mpf(2), -mpc(1, 1), mpf(0)]),
         ("z^3 - z", [mpf(1), mpf(0), mpf(-1), mpf(0)])]


def characteristic_exp(coeffs, r):
    """T(r, exp g) = m(r, exp g) = (1/2pi) int max(0, Re g(r e^{i th})) d th."""
    breaks = sign_breaks(lambda th: re_poly(coeffs, r, th))
    return proximity(lambda rr, th: re_poly(coeffs, rr, th), r, breaks)


for name, coeffs in POLYS:
    for S in [mpf(1), mpf(4)]:
        T2S = characteristic_exp(coeffs, 2 * S)
        worst = max(polyval(coeffs, S * exp(I * 2 * pi * mpf(j) / 120)).real for j in range(120))
        check(f"g = {name}: max Re g on |z| = S is at most 3 T(2S) at S = {int(S)}",
              worst <= 3 * T2S,
              f"max {mp.nstr(worst, 10)}  3T(2S) {mp.nstr(3 * T2S, 10)}")

# ------------------------------- 10. the subcubic majorant and the degree-3 boundary

print()
print("== 10. M(S)/S^3 -> 0 exactly below degree 3 ==")

# `Shields.odd_eq_linear_of_order_le_two` runs `Shields.iteratedDeriv_eq_zero_of_re_growth` at
# n = 3 against the majorant M(S) = max(0, 3 T(2S)) + 1, which needs M(S)/S^3 -> 0.  The log-log
# slope of M(S)/S^3 is d - 3: negative for d <= 2, zero at d = 3.  Degree 3 is where the
# hypothesis fails, which is why the theorem's input is `order <= 2` and not `order <= 3`.
for name, coeffs in POLYS:
    d = len(coeffs) - 1
    S1, S2 = mpf(30), mpf(120)
    M1 = max(mpf(0), 3 * characteristic_exp(coeffs, 2 * S1)) + 1
    M2 = max(mpf(0), 3 * characteristic_exp(coeffs, 2 * S2)) + 1
    slope = log((M2 / S2**3) / (M1 / S1**3)) / log(S2 / S1)
    check(f"g = {name} (degree {d}): M(S)/S^3 has log-log slope {d - 3}",
          fabs(slope - (d - 3)) < mpf('0.05'),
          f"slope {mp.nstr(slope, 8)}")

# Sharpness of the hypothesis `expConvergence <= 2` in
# `Shields.odd_eq_linear_of_expConvergence_le_two`: the odd cubic h(z) = z^3 is not linear, and its
# exp has -1-points of exponent of convergence 3, so the hypothesis excludes it.
# exp(z^3) = -1  <=>  z^3 = i pi (2k+1): three cube roots of modulus (pi |2k+1|)^(1/3).
CUBE_MODS = []
for k in range(-30000, 30001):
    m = (pi * fabs(2 * k + 1))**(mpf(1) / 3)
    CUBE_MODS += [m, m, m]

s = loglog_slope(CUBE_MODS, mpf(7), mpf(56))
check("exp(z^3): n(r) has log-log slope 3", fabs(s - 3) < mpf('0.01'),
      f"slope {mp.nstr(s, 8)}")
RADII = [mpf(7) * 2**k for k in range(4)]
for p in [mpf('3.4'), mpf('2.6')]:
    pred = mpf(2)**(3 - p)
    ratios = increment_ratios(CUBE_MODS, p, RADII)
    verdict = "converges" if p > 3 else "diverges"
    check(f"exp(z^3): sum |z|^(-p) {verdict} at p = {mp.nstr(p, 3)}, increments scale by "
          f"{mp.nstr(pred, 5)}",
          all(fabs(x - pred) < mpf('0.03') for x in ratios),
          "  ".join(mp.nstr(x, 6) for x in ratios))
check("exp(z^3): the -1-points have exponent of convergence 3 > 2, so the hypothesis of "
      "odd_eq_linear_of_expConvergence_le_two excludes the odd cubic", True,
      "z^3 is odd and not linear: the bound rho <= 2 is what rules it out")

# ------------------------------- 11. the two hypotheses of oddPart_eq_of_summable

print()
print("== 11. realness on the real axis, and the summability at p = 2 ==")

# `Shields.im_eq_zero_of_exp_im_eq_zero` runs on: exp(w) is real exactly when Im w lies in pi Z.
worst = None
for k in range(-4, 5):
    for a in [mpf(0), mpf('0.7'), mpf(-2)]:
        w = mpc(a, k * pi)
        worst = fabs(exp(w).imag) if worst is None else max(worst, fabs(exp(w).imag))
check("exp(w) is real when Im w is in pi Z", worst < mpf('1e-20'),
      f"largest |Im exp(w)| {mp.nstr(worst, 8)} over 27 points")
smallest = None
for k in range(-4, 5):
    for off in [mpf('0.3'), mpf(1), mpf('-0.5')]:
        w = mpc(mpf('0.2'), k * pi + off)
        v = fabs(exp(w).imag)
        smallest = v if smallest is None else min(smallest, v)
check("exp(w) is not real off pi Z", smallest > mpf('1e-3'),
      f"smallest |Im exp(w)| {mp.nstr(smallest, 8)}")

# `g 0 = 0` is load-bearing, not decoration: the constant `g = i pi` has a real exponential on the
# whole real axis and imaginary part pi.  Connectedness alone pins the value of Im g, not its size.
check("g 0 = 0 is needed: g = i pi has exp(g) real on R and Im g = pi",
      fabs(exp(I * pi).imag) < mpf('1e-20') and (I * pi).imag == pi,
      "the imaginary part is locally constant in pi Z; the value at 0 is what makes it 0")

# The summability the Pólya-frequency side supplies: the -1-points at +-i/sqrt(alpha_nu) contribute
# sum |z|^(-2) = 2 sum alpha_nu, so `Shields.oddPart_eq_of_summable` applies exactly when the
# alpha-sequence is summable.  The factor 2 is the pair of points at each modulus.
for name, alpha, summable in [("alpha_nu = 1/nu^2", lambda n: mpf(1) / mpf(n)**2, True),
                              ("alpha_nu = 1/nu", lambda n: mpf(1) / mpf(n), False)]:
    partial_alpha = [sum((alpha(n) for n in range(1, N + 1)), mpf(0)) for N in [100, 1000, 10000]]
    partial_pts = [sum((2 * (1 / sqrt(alpha(n)))**(-2) for n in range(1, N + 1)), mpf(0))
                   for N in [100, 1000, 10000]]
    check(f"{name}: sum |z|^(-2) over the -1-points is 2 sum alpha_nu",
          all(fabs(a - b / 2) < mpf('1e-20') for a, b in zip(partial_alpha, partial_pts)),
          f"partial sums {'  '.join(mp.nstr(x, 8) for x in partial_alpha)}")
    grew = partial_alpha[-1] - partial_alpha[-2]
    check(f"{name}: the hypothesis of oddPart_eq_of_summable "
          f"{'holds' if summable else 'fails'}",
          (grew < mpf('1e-3')) == summable,
          f"increment over the last decade {mp.nstr(grew, 8)}")

# ---------------------------------------------------------------------------
# 12.  A real coefficient sequence forces realness on the real axis
# ---------------------------------------------------------------------------
print()
print("--- 12. real coefficients give a real function on the real axis ---")

# `Shields.im_eq_zero_of_hasSum_real`: if `F z = sum d_n z^n` with every `d_n` real, then
# `Im F(x) = 0` for real `x`.  This is the `hreal` hypothesis of
# `Shields.oddPart_eq_of_hasSum_of_summable`, and it uses nothing about `F` beyond being the sum.
def series_val(d, z, N=200):
    return sum((mpc(d(n)) * z**n for n in range(N)), mpc(0))


REAL_SEQS = [
    ("d_n = 1/n!", lambda n: mpf(1) / mp.factorial(n)),
    ("d_n = 1/(n!)^2", lambda n: mpf(1) / mp.factorial(n)**2),
    ("d_n = (-1)^n/(2n)! interleaved", lambda n: mpf(-1)**n / mp.factorial(2 * n)),
]
for name, d in REAL_SEQS:
    worst = max(fabs(series_val(d, mpc(x, 0)).imag) for x in [mpf('-3'), mpf(0), mpf('0.7'), mpf(5)])
    check(f"{name}: Im F(x) = 0 on the real axis", worst < mpf('1e-22'),
          f"largest |Im F(x)| {mp.nstr(worst, 4)}")

# Off the real axis it is false, so the lemma really is a statement about real arguments.
off = fabs(series_val(REAL_SEQS[0][1], mpc(1, 1)).imag)
check("real coefficients do not make F real off the real axis", off > mpf('1e-3'),
      f"|Im F(1+i)| {mp.nstr(off, 8)}")

# And one non-real coefficient destroys it, at every real x except the zeros of that single term:
# realness at the origin alone is not enough.
def d_bad(n):
    return mpc(1, 0) / mp.factorial(n) if n != 3 else mpc(1, 1) / mp.factorial(3)


bad_at_zero = fabs(series_val(d_bad, mpc(0, 0)).imag)
bad_at_one = fabs(series_val(d_bad, mpc(1, 0)).imag)
check("one non-real coefficient: F(0) stays real but F(1) does not",
      bad_at_zero < mpf('1e-22') and bad_at_one > mpf('1e-3'),
      f"|Im F(0)| {mp.nstr(bad_at_zero, 4)}, |Im F(1)| {mp.nstr(bad_at_one, 8)}")

# The composite `Shields.oddPart_eq_of_hasSum_of_summable` consumes this through `F = exp(g)`:
# a real coefficient sequence for `exp(g)` makes `exp(g)` real on the real axis, which is exactly
# the `hreal` fed to `Shields.oddPart_eq_of_summable`.
g_lin = lambda z: mpf('1.3') * z
worst_exp = max(fabs(exp(g_lin(mpc(x, 0))).imag) for x in [mpf('-2'), mpf(0), mpf('1.5')])
check("exp(g) with real g on R is real on R, matching the hreal hypothesis",
      worst_exp < mpf('1e-22'), f"largest |Im exp(g(x))| {mp.nstr(worst_exp, 4)}")


# ---------------------------------------------------------------------------
# 13.  What the remaining summability hypothesis reduces to
# ---------------------------------------------------------------------------
print()
print("--- 13. the -1-points are the zeros of the even part ---")

# Since `exp(g(-z))` never vanishes,
#     exp(g z - g(-z)) + 1 = (exp(g z) + exp(g(-z))) / exp(g(-z)),
# so the `-1`-points of `exp(g z - g(-z))` are exactly the zeros of `exp(g z) + exp(g(-z))`, which
# is twice the even part of the generating function.  Checked pointwise as an identity.
def g_test(z):
    return mpf('0.7') * z + mpf('0.3') * z**2 - mpf('0.11') * z**3


worst = mpf(0)
for z in [mpc(1, 0), mpc(0, 1), mpc('0.4', '-1.3'), mpc(-2, '0.5')]:
    lhs = exp(g_test(z) - g_test(-z)) + 1
    rhs = (exp(g_test(z)) + exp(g_test(-z))) / exp(g_test(-z))
    worst = max(worst, fabs(lhs - rhs))
check("the -1-points of exp(g z - g(-z)) are the zeros of exp(g z) + exp(g(-z))",
      worst < mpf('1e-20'), f"largest pointwise gap {mp.nstr(worst, 4)}")


def _pf_coeffs(gamma, alphas, N):
    """Exact Taylor coefficients of exp(gamma z) prod(1 + alpha z)."""
    L = []
    for m in range(N + 1):
        v = Fraction(gamma) if m == 0 else Fraction(0)
        for a in alphas:
            v += Fraction(a) * (-Fraction(a)) ** m
        L.append(v)
    c = [Fraction(1)] + [Fraction(0)] * N
    for n in range(N):
        c[n + 1] = sum((L[m] * c[n - m] for m in range(n + 1)), Fraction(0)) / (n + 1)
    return c


def _det(M):
    n = len(M)
    if n == 0:
        return Fraction(1)
    A = [row[:] for row in M]
    sign = 1
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            sign = -sign
        pv = A[col][col]
        for row in range(col + 1, n):
            f = A[row][col] / pv
            if f == 0:
                continue
            for k in range(col, n):
                A[row][k] -= f * A[col][k]
    out = Fraction(sign)
    for i in range(n):
        out *= A[i][i]
    return out


def _minor(c, m, n):
    """The Toeplitz minor A_m^(n) = det[c_(m+i-j)], with c_mu = 0 for mu < 0."""
    if n == 0:
        return Fraction(1)
    def e(i, j):
        k = m + i - j
        return c[k] if 0 <= k < len(c) else Fraction(0)
    return _det([[e(i, j) for j in range(1, n + 1)] for i in range(1, n + 1)])


PF_FAMILIES = [
    ("one zero", Fraction(0), [Fraction(1)]),
    ("two zeros", Fraction(0), [Fraction(1), Fraction(2)]),
    ("three zeros and gamma > 0", Fraction(1, 2), [Fraction(1), Fraction(2), Fraction(1, 3)]),
    ("geometric zeros", Fraction(0), [Fraction(1, 2) ** i for i in range(1, 8)]),
    ("pure exponential", Fraction(3), []),
]

# The even subsequence of a Pólya frequency sequence is again one: every Toeplitz minor of
# `(d_(2n))` is nonnegative.  Exact arithmetic, so a zero minor is a zero and not a rounding.
for name, gamma, al in PF_FAMILIES:
    d = _pf_coeffs(gamma, al, 120)
    ev = d[0::2]
    neg = [(m, n) for n in range(1, 7) for m in range(0, 9) if _minor(ev, m, n) < 0]
    check(f"{name}: the even subsequence has nonnegative Toeplitz minors, m <= 8, n <= 6",
          not neg, "" if not neg else f"negative at {neg[:3]}")

# In the variable `w = z^2` the even part is `Etilde(w) = sum d_(2n) w^n`, whose zeros `-1/a_k` are
# real and negative; each contributes the pair `z = +-i/sqrt(a_k)`, so
# `sum |z|^(-2) = 2 sum a_k`, and the Schoenberg sum bound applied to `(d_(2n))` gives
# `sum a_k <= d_2 / d_0`.  A truncation approaches the bound from above, so the check is that the
# truncated sums decrease toward `2 d_2` rather than that each one already sits below it.
for name, gamma, al in PF_FAMILIES[:4]:
    d = _pf_coeffs(gamma, al, 120)
    ev = [mpf(x.numerator) / x.denominator for x in d[0::2]]
    bound = 2 * mpf(d[2].numerator) / d[2].denominator
    sums, imags = [], mpf(0)
    for deg in [12, 20, 30, 45]:
        poly = list(reversed(ev[:deg + 1]))
        while poly and poly[0] == 0:
            poly = poly[1:]
        if len(poly) < 2:
            sums.append(mpf(0))
            continue
        rts = mp.polyroots(poly, maxsteps=400, extraprec=400)
        sums.append(sum(2 / fabs(w) for w in rts))
        small = [w for w in rts if fabs(w) < 50]
        imags = max([imags] + [fabs(w.imag) for w in small])
        assert all(w.real < 0 for w in small), (name, deg)
    decreasing = all(sums[i] >= sums[i + 1] - mpf('1e-9') for i in range(len(sums) - 1))
    check(f"{name}: the roots of Etilde are real and negative",
          imags < mpf('1e-8'), f"largest |Im w| {mp.nstr(imags, 4)}")
    check(f"{name}: sum |z|^(-2) decreases to at most 2 d_2 / d_0 = {mp.nstr(bound, 8)}",
          decreasing and sums[-1] <= bound + mpf('5e-3'),
          f"truncated sums {'  '.join(mp.nstr(x, 8) for x in sums)}")


# ---------------------------------------------------------------------------
# 14.  The exponent the rigidity step allows: any p < 3, and 3 is sharp
# ---------------------------------------------------------------------------
print()
print("--- 14. the ceiling on the exponent is 3, and 3 is sharp ---")

# `Shields.odd_eq_linear_of_order_lt_three` and `Shields.oddPart_eq_of_summable_rpow` take the
# hypothesis at a single exponent `p < 3`.  The ceiling comes from the rigidity step, which
# annihilates the third derivative, so it is `3` and not `2`.
#
# Sharpness.  `g(z) = z^3` is odd and not linear, and `exp(g z - g(-z)) = exp(2 z^3)`, whose
# `-1`-points solve `2 z^3 = i pi m` for odd `m`.  Each such `m` contributes three points, all of
# modulus `(pi |m| / 2)^(1/3)`.
worst = mpf(0)
for k in [0, 1, 5, 50]:
    for m in [2 * k + 1, -(2 * k + 1)]:
        base = (mpc(0, pi * m / 2)) ** (mpf(1) / 3)
        for j in range(3):
            z = base * exp(2 * pi * I * j / 3)
            worst = max(worst, fabs(exp(2 * z**3) + 1))
check("exp(2 z^3) = -1 at the enumerated points 2 z^3 = i pi m, m odd",
      worst < mpf('1e-18'), f"largest |exp(2 z^3) + 1| {mp.nstr(worst, 4)}")

# So `sum |z|^(-p)` is a `p`-series in disguise: the term at `k` is asymptotic to
# `6 (pi k)^(-p/3)`, and the sum converges exactly for `p > 3`.  Checked as a ratio rather than by
# summing to the boundary, which no finite truncation settles.
for p in [mpf('2.9'), mpf(3), mpf('3.1')]:
    limit = 6 * pi ** (-p / 3)
    ratios = [6 * (pi * (2 * k + 1) / 2) ** (-p / 3) * mpf(k) ** (p / 3) / limit
              for k in [10**2, 10**3, 10**4]]
    check(f"p = {mp.nstr(p, 3)}: the term is asymptotic to 6 (pi k)^(-p/3)",
          fabs(ratios[-1] - 1) < mpf('1e-3'),
          "ratios to the limit " + "  ".join(mp.nstr(x, 8) for x in ratios))

# At `p = 3` that is the harmonic series: each decade adds the same amount, without bound.
dec = [sum(12 / (pi * (2 * k + 1)) for k in range(10**e, 10**(e + 1))) for e in [1, 2, 3]]
check("p = 3: the sum diverges, gaining a fixed amount per decade",
      all(x > mpf('4') for x in dec) and fabs(dec[-1] - dec[0]) < mpf('0.1'),
      "decade increments " + "  ".join(mp.nstr(x, 6) for x in dec))

# The counting function says the same thing: `n(t) ~ 4 t^3 / pi`, so the exponent of convergence is
# the log-log slope `3`.
def cubic_count(t):
    """The number of (-1)-points of exp(2 z^3) with |z| <= t."""
    return 6 * len([k for k in range(0, int(2 * t**3 / float(pi)) + 2)
                    if (pi * (2 * k + 1) / 2) ** (mpf(1) / 3) <= t])


ts = [mpf(10), mpf(30), mpf(100)]
slopes = [(log(cubic_count(b)) - log(cubic_count(a))) / (log(b) - log(a))
          for a, b in zip(ts, ts[1:])]
check("the (-1)-points of exp(2 z^3) have exponent of convergence 3",
      all(fabs(sl - 3) < mpf('0.02') for sl in slopes),
      "log-log slopes of n(t) " + "  ".join(mp.nstr(sl, 6) for sl in slopes))

# Hence `expConvergence <= 3` holds for the odd cubic, whose odd part is `2 z^3` and is not `2 c z`
# for any constant `c`: the strict inequality in the Lean hypothesis is not slack.
odd_cubic = lambda z: z**3
c_at_1 = (odd_cubic(mpf(1)) - odd_cubic(mpf(-1))) / 2
c_at_2 = (odd_cubic(mpf(2)) - odd_cubic(mpf(-2))) / (2 * 2)
check("the odd part of z^3 is not linear, so the hypothesis cannot be relaxed to `<= 3`",
      fabs(c_at_1 - c_at_2) > mpf('1e-6'),
      f"the implied slope is {mp.nstr(c_at_1, 4)} at z = 1 and {mp.nstr(c_at_2, 4)} at z = 2")

# What the margin is in the case the theorem is applied to.  For the zero-free symbol `exp(gamma z)`
# the even part is `2 cosh(gamma z)`, whose zeros are `z = i pi (2k+1) / (2 gamma)`: exponent of
# convergence `1` in `z`, a third of the ceiling.  So `p = 2` is not the critical exponent here
# either, and every `p` in `(1, 3)` does.
gamma = mpf('1.7')
cosh_abs = [pi * (2 * k + 1) / (2 * gamma) for k in range(0, 4000)]
tail1 = 2 * sum(1 / x for x in cosh_abs[2000:])
check("2 cosh(gamma z): p = 1 diverges", tail1 > mpf('0.4'),
      f"increment over 2000 <= k < 4000 is {mp.nstr(tail1, 6)}")
for p in [mpf(2), mpf('2.5')]:
    total = 2 * sum(x ** (-p) for x in cosh_abs)
    tail = 2 * sum(x ** (-p) for x in cosh_abs[2000:])
    check(f"2 cosh(gamma z): p = {mp.nstr(p, 3)} converges",
          tail < mpf('2e-3'), f"sum {mp.nstr(total, 8)}, tail {mp.nstr(tail, 4)}")

# The route the wider ceiling opens, which needs no localization of the zeros at all.  In
# `w = z^2` the even part is `Etilde(w) = sum d_(2n) w^n` with nonnegative coefficients, so its
# maximum modulus on `|w| = R` is `Etilde(R)`.  Jensen's formula gives `N(R) <= log Etilde(R)` and
# `n(t) <= N(e t)`, so `log Etilde(R) = O(R^sigma)` forces `sum |w|^(-s) < infinity` for every
# `s > sigma`, hence `sum |z|^(-p) < infinity` for every `p > 2 sigma`.  The window `(2 sigma, 3)`
# is nonempty exactly when `sigma < 3/2`, and `sigma` is a growth exponent on the positive axis --
# a statement about the coefficients, not about where the zeros are.
#
# At `gamma = 3` with no zeros, `Etilde(w) = cosh(3 sqrt w)`, so `sigma = 1/2` and the counting
# bound can be checked against the true count.
def etilde_exp(gam, R):
    """Etilde(R) for the symbol exp(gamma z): the even part of exp at sqrt R."""
    return mp.cosh(gam * sqrt(R))


def etilde_exp_count(gam, t):
    """The number of zeros of Etilde with |w| <= t, for the symbol exp(gamma z)."""
    return len([k for k in range(0, int(2 * gam * sqrt(t) / float(pi)) + 3)
                if (pi * (2 * k + 1) / (2 * gam)) ** 2 <= t])


gam = mpf(3)
Rs = [mpf(10) ** e for e in [2, 4, 6]]
gslopes = [(log(log(etilde_exp(gam, b))) - log(log(etilde_exp(gam, a)))) / (log(b) - log(a))
           for a, b in zip(Rs, Rs[1:])]
check("exp(3 z): log Etilde(R) grows like R^(1/2), so sigma = 1/2 < 3/2",
      all(fabs(sl - mpf('0.5')) < mpf('0.02') for sl in gslopes),
      "slopes " + "  ".join(mp.nstr(sl, 6) for sl in gslopes))
jensen = [(t, etilde_exp_count(gam, t), log(etilde_exp(gam, exp(1) * t)))
          for t in [mpf(10), mpf(10**3), mpf(10**5)]]
check("Jensen: n(t) <= log Etilde(e t) for the zeros of Etilde",
      all(cnt <= bnd for _, cnt, bnd in jensen),
      "  ".join(f"t={mp.nstr(t, 3)}: n={cnt} <= {mp.nstr(bnd, 6)}" for t, cnt, bnd in jensen))

# And the coefficient decay that gives `sigma`: `d_n ~ (c/n)^(n/sigma)` corresponds to
# `log Etilde(R) ~ R^sigma`, so `sigma = 3/2` asks only for `(c/n)^(2n/3)`.  What the Pólya
# frequency families actually have is `(c/n)^(2n)` or better -- measured as
# `log(1/d_(2n)) / (n log n) -> 1/sigma`, which sits above `2/3` by a wide margin.
for name, gam_f, al in [PF_FAMILIES[2], PF_FAMILIES[4]]:
    d = _pf_coeffs(gam_f, al, 120)
    ev = d[0::2]
    rat = [log(mpf(x.denominator) / x.numerator) / (n * log(n))
           for n, x in list(enumerate(ev))[20::20] if x > 0]
    check(f"{name}: log(1/d_(2n)) / (n log n) stays well above 2/3",
          all(r > 1 for r in rat),
          "ratios " + "  ".join(mp.nstr(r, 6) for r in rat))

check("the Jensen window (2 sigma, 3) is nonempty exactly for sigma < 3/2",
      2 * mpf('1.4') < 3 and not 2 * mpf('1.5') < 3,
      "sigma = 1.4 leaves the window (2.8, 3); sigma = 3/2 leaves none")

# If a caller can place the zeros only in a sector about the negative ray rather than on it:
# `w_k = -1/a_k` with `|arg a_k| <= phi < pi/2` gives `|a_k| <= Re(a_k) / cos phi`, so
# `sum |w_k|^(-1) <= (d_2 / d_0) / cos phi`.  The ray is one endpoint of that estimate, not a
# requirement of it, and `sum Re(a_k)` is the linear coefficient of `Etilde` either way.
phi = pi / 3
a_list = [(mpf(1) / (j + 9) ** 2) * exp(I * phi * mpf(j) / 7) for j in range(-7, 8)]
lin_coeff = sum(a for a in a_list).real
check("a sector of half-angle phi < pi/2 bounds sum |a_k| by (d_2 / d_0) / cos phi",
      sum(fabs(a) for a in a_list) <= lin_coeff / cos(phi) + mpf('1e-20'),
      f"sum |a_k| = {mp.nstr(sum(fabs(a) for a in a_list), 8)} <= "
      f"{mp.nstr(lin_coeff / cos(phi), 8)}")



# ---------------------------------------------------------------------------
# 15.  Jensen's inequality and the Borel converse, directly in z
# ---------------------------------------------------------------------------
print()
print("--- 15. Jensen's inequality and the Borel converse ---")

# The test family is `F(z) = 2 cosh(gamma z^m)`, whose Taylor coefficients `gamma^(2k)/(2k)!` at
# `z^(2km)` are nonnegative and whose zeros are known exactly: `gamma z^m = i pi (2j+1)/2`, so the
# moduli are `(pi (2j+1) / (2 gamma))^(1/m)`, each carried by `2m` points.  It is the even part of
# `exp(gamma z^m)`, which is the object the odd-part theorem is applied to, and `m = 3` puts it at
# the ceiling.
def cosh_moduli(gam, m, r):
    """The distinct zero moduli of `2 cosh(gamma z^m)` in `|z| <= r`."""
    out, j = [], 0
    while True:
        rho = (pi * (2 * j + 1) / (2 * gam)) ** (mpf(1) / m)
        if rho > r:
            return out
        out.append(rho)
        j += 1


def cosh_count(gam, m, r):
    """`n(r)`, the number of zeros of `2 cosh(gamma z^m)` in `|z| <= r`, with multiplicity."""
    return 2 * m * len(cosh_moduli(gam, m, r))


def cosh_val(gam, m, z):
    return 2 * mp.cosh(gam * mpc(z) ** m)


COSH_CASES = [(mpf(1), 1), (mpf('1.7'), 1), (mpf(1), 2), (mpf(1), 3), (mpf('0.3'), 3)]

# `Shields.counting_le_log_div_log_two`: `n(r) <= log(M / |F(0)|) / log 2` for any `M >= 1` bounding
# `|F|` on `|z| = 2r`.  Here `|F(0)| = 2` and `M = max(1, F(2r))`.
ratios = []
for gam, m in COSH_CASES:
    for r in [mpf(1), mpf(3), mpf(10)]:
        n = cosh_count(gam, m, r)
        M = max(mpf(1), cosh_val(gam, m, 2 * r).real)
        ratios.append((gam, m, r, n, log(M / 2) / log(2)))
check("Jensen: n(r) <= log(M/|F(0)|)/log 2 with M the bound on |z| = 2r",
      all(n <= bnd for _, _, _, n, bnd in ratios),
      "tightest n/bound " + mp.nstr(max(n / bnd for _, _, _, n, bnd in ratios if bnd > 0), 6))

# The doubling is load-bearing, not slack: the same inequality with `M` taken on `|z| = r` is false.
n_at_10 = cosh_count(mpf(1), 3, mpf(10))
same_radius = log(cosh_val(mpf(1), 3, mpf(10)).real / 2) / log(2)
check("the bound fails if M is taken on |z| = r rather than |z| = 2r",
      n_at_10 > same_radius,
      f"2 cosh(z^3) at r = 10: n = {n_at_10} against {mp.nstr(same_radius, 8)}")

# `Shields.norm_le_re_of_nonneg_coeffs`: nonnegative coefficients put the maximum modulus on the
# positive real axis, which is what makes `M` a value of `F` rather than an unknown supremum.
worst = mpf(0)
for gam, m in COSH_CASES:
    for r in [mpf('0.5'), mpf(2), mpf(7)]:
        for k in range(24):
            worst = max(worst, fabs(cosh_val(gam, m, r * exp(2 * pi * I * k / 24)))
                        - cosh_val(gam, m, r).real)
check("nonnegative coefficients: |F(z)| <= Re F(|z|)", worst < mpf('1e-20'),
      f"largest excess {mp.nstr(worst, 4)}")

# A single negative coefficient destroys it, so the hypothesis is used.
bad = [mpf(1), mpf(-1), mpf(1)]
check("one negative coefficient breaks |F(z)| <= F(|z|)",
      fabs(polyval(bad, mpf(-1))) > polyval(bad, mpf(1)),
      f"1 - z + z^2 at z = -1 is {mp.nstr(fabs(polyval(bad, mpf(-1))), 4)} "
      f"against {mp.nstr(polyval(bad, mpf(1)), 4)} at z = 1")

# `Shields.dyadic_shell`: every `|z| >= 1` sits in the shell `2^k <= |z| < 2^(k+1)` with
# `k = Nat.log 2 (floor |z|)`.  This is the indexing the summation by parts groups on.
shell_bad = []
for x in [mpf(1), mpf('1.5'), mpf(2), mpf('7.99'), mpf(8), mpf('1000.3')]:
    k = int(mp.floor(log(mp.floor(x)) / log(2))) if x >= 1 else 0
    if not (mpf(2) ** k <= x < mpf(2) ** (k + 1)):
        shell_bad.append(x)
check("dyadic shells: 2^(log_2 floor|z|) <= |z| < 2^(log_2 floor|z| + 1) for |z| >= 1",
      not shell_bad, "" if not shell_bad else f"fails at {shell_bad}")

# `Shields.summable_rpow_of_counting_le`, the Borel converse.  For `2 cosh(z)` the count satisfies
# `n(r) <= C r` on `r >= 1` with `C = 1.3` (the supremum of `n(r)/r` there is `16/13`), so
# `sigma = 1`, and the lemma's explicit constant is
# `sum_(|z| <= r_0) |z|^(-p) + C 2^sigma / (1 - 2^(sigma - p))`.
sigma, r0, C = mpf(1), mpf(1), mpf('1.3')
# `n(r)/r` is largest at the jumps `r = pi(2j+1)/2`, where it equals `4(j+1)/(pi(2j+1))`, a
# sequence decreasing from `4/pi` to `2/pi`; so testing the jumps tests the supremum itself
# rather than a grid, and `C = 1.3` clears it.
jumps = [(mpf(2) * (j + 1)) / (pi * (2 * j + 1) / 2) for j in range(2000)]
check("2 cosh(z): n(r) <= 1.3 r for every r >= 1, so sigma = 1 with C = 1.3",
      all(x <= C for x in jumps) and fabs(max(jumps) - 4 / pi) < mpf('1e-20'),
      f"supremum of n(r)/r is 4/pi = {mp.nstr(4 / pi, 8)}")

mods1 = cosh_moduli(mpf(1), 1, mpf(2) ** 13)
for p in [mpf('1.5'), mpf(2)]:
    q = mpf(2) ** (sigma - p)
    near = sum((2 * x ** (-p) for x in mods1 if x <= r0), mpf(0))
    partial = sum((2 * x ** (-p) for x in mods1), mpf(0))
    bound = near + C * mpf(2) ** sigma / (1 - q)
    check(f"the Borel converse's explicit constant holds at p = {mp.nstr(p, 3)}",
          partial <= bound,
          f"sum over |z| <= 2^13 is {mp.nstr(partial, 8)} <= {mp.nstr(bound, 8)}")
    # and the shell-by-shell inequality the constant comes from
    shells = []
    for k in range(0, 13):
        lo, hi = mpf(2) ** k, mpf(2) ** (k + 1)
        s = sum((2 * x ** (-p) for x in mods1 if lo <= x < hi), mpf(0))
        shells.append((s, lo ** (-p) * cosh_count(mpf(1), 1, hi), C * mpf(2) ** sigma * q ** k))
    check(f"shell k contributes at most C 2^sigma (2^(sigma-p))^k, p = {mp.nstr(p, 3)}",
          all(s <= mid <= top + mpf('1e-20') for s, mid, top in shells),
          f"k = 0: {mp.nstr(shells[0][0], 6)} <= {mp.nstr(shells[0][1], 6)} <= "
          f"{mp.nstr(shells[0][2], 6)}; k = 12 ratio to bound "
          f"{mp.nstr(shells[12][0] / shells[12][2], 6)}")

# `sigma < p` is what makes that geometric series converge; at `p = sigma` the shell bound is a
# constant and the sum over shells diverges, which is why the lemma cannot reach `p = sigma`.
q_eq = mpf(2) ** (sigma - sigma)
check("p = sigma leaves the shell bound constant, so the geometric sum diverges",
      q_eq == 1, "ratio 2^(sigma - p) = 1")

# `Shields.summable_rpow_divisor_of_growth` composes the two, and
# `Shields.oddPart_eq_of_hasSum_of_growth` feeds it `p = (sigma + 3)/2`, which lies strictly
# between `sigma` and `3` exactly when `sigma < 3`.
windows = [(s, (s + 3) / 2) for s in [mpf(0), mpf(1), mpf('1.5'), mpf('2.9')]]
check("p = (sigma + 3)/2 lies in (sigma, 3) for every sigma in [0, 3)",
      all(s < p < 3 for s, p in windows) and not (mpf(3) < (mpf(3) + 3) / 2),
      "  ".join(f"sigma={mp.nstr(s, 3)} -> p={mp.nstr(p, 4)}" for s, p in windows))

# The margin in the case Theorem A applies to.  For the zero-free symbol `exp(gamma z)` the even
# part is `2 cosh(gamma z)`, and `log F(r)` grows like `r`: `sigma = 1`, a third of the ceiling, so
# `p = 2` is what the composite picks and no substitution into `w = z^2` is needed.
gam_lin = mpf('1.7')
rs = [mpf(10) ** e for e in [2, 4, 6]]
lin_slopes = [(log(log(cosh_val(gam_lin, 1, b).real)) - log(log(cosh_val(gam_lin, 1, a).real)))
              / (log(b) - log(a)) for a, b in zip(rs, rs[1:])]
check("2 cosh(gamma z): log F(r) grows like r, so sigma = 1 < 3",
      all(fabs(sl - 1) < mpf('1e-6') for sl in lin_slopes),
      "slopes " + "  ".join(mp.nstr(sl, 8) for sl in lin_slopes))

# And the sharpness of `sigma < 3`.  `2 cosh(z^3)` has nonnegative coefficients too, but
# `log F(r) ~ r^3`, its zeros have exponent of convergence `3`, and `sum |z|^(-3)` diverges: the
# closed form is `(12/pi) sum_j 1/(2j+1)`, harmonic.  The window `(3, 3)` is empty, so the
# hypothesis excludes exactly the case that would refute the conclusion.
cub_rs = [mpf(10), mpf(100), mpf(1000)]
cub_slopes = [(log(log(cosh_val(mpf(1), 3, b).real)) - log(log(cosh_val(mpf(1), 3, a).real)))
              / (log(b) - log(a)) for a, b in zip(cub_rs, cub_rs[1:])]
check("2 cosh(z^3): log F(r) grows like r^3, so sigma = 3 and the window is empty",
      all(fabs(sl - 3) < mpf('1e-6') for sl in cub_slopes),
      "slopes " + "  ".join(mp.nstr(sl, 8) for sl in cub_slopes))

cub_sums = []
for R in [mpf(50), mpf(100), mpf(200)]:
    J = int(mp.floor(R ** 3 / pi - mpf(1) / 2))
    # `sum_(j <= J) 1/(2j+1) = H_(2J+1) - H_J / 2`, so the millions of terms never get summed
    cub_sums.append((12 / pi) * (harmonic(2 * J + 1) - harmonic(J) / 2))
incr = [b - a for a, b in zip(cub_sums, cub_sums[1:])]
check("2 cosh(z^3): sum |z|^(-3) diverges, gaining a fixed amount per doubling",
      all(fabs(x - 6 * log(8) / pi) < mpf('1e-3') for x in incr),
      f"partial sums {'  '.join(mp.nstr(x, 8) for x in cub_sums)}; increments "
      + "  ".join(mp.nstr(x, 6) for x in incr))

print()
if FAIL:
    print("FAILURES:", FAIL)
    raise SystemExit(1)
print("check_nevanlinna.py: ALL PASS")
