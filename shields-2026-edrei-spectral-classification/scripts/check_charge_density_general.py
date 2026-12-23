"""The interface charge density at a *general* Morse interface, not only the linear model.

Backs `EdreiClass.normalJump_half_abs_sheetGap`, `EdreiClass.circleAverage_abs_re_linear` and
`EdreiClass.tendsto_circleAverage_abs_re_div`.

With `d = Re F` for `F` analytic, `d(c) = 0` and `F'(c) != 0`, four claims:

1.  The one-sided normal derivatives of `|d|` at `c` are `+-|F'(c)|`, so the jump is `2|F'(c)|` and
    the jump for `(1/2)|d|` is `|F'(c)| = |grad d(c)|`.

2.  The mean-value defect of `(1/2)|d|` on the circle of radius `R` about `c` is
    `(|F'(c)|/pi) R + o(R)`.  The constant `1/pi` is therefore not an artifact of the linear model
    `d(w) = s Re w`, where `ModelCharge.circleAverage_half_abs_linear` computes it exactly.

3.  The defect is *linear* in `R`, log-log slope `1`, not quadratic: a two-dimensional charge density
    would give slope `2`.

4.  The co-area prediction agrees.  A charge `(|grad d|/2 pi) H^1` on the curve `{d = 0}` has
    logarithmic potential defect `int_{|w-c|<R} log(R/|w-c|) dmu`, computed here by tracing the
    actual (curved) level set; it matches the measured defect, which is what pins `1/pi` for any
    future co-area computation.

`F` is deliberately nonlinear and its derivative at the interface point is neither real nor of
modulus one, so nothing here is the model case in disguise.  `mpmath` at 30 digits.
"""

from mpmath import mp, mpf, mpc, log, pi, quad, sqrt, findroot, exp, atan

mp.dps = 30

FAIL = []


def check(name, cond, detail=""):
    status = "PASS" if cond else "FAIL"
    print(f"[{status}] {name}" + (f"  {detail}" if detail else ""))
    if not cond:
        FAIL.append(name)


# ---------------------------------------------------------------- the interface data

A1 = mpc('0.7', '1.3')          # F'(0), neither real nor unimodular
A2 = mpc('0.3', '-0.45')
A3 = mpc('0.1', '0.2')


def F(z):
    z = mpc(z)
    return mpc(0, 1) + A1 * z + A2 * z ** 2 + A3 * z ** 3


def Fp(z):
    z = mpc(z)
    return A1 + 2 * A2 * z + 3 * A3 * z ** 2


def d(z):
    return mp.re(F(z))


GRAD = abs(A1)                  # |grad d(0)| = |F'(0)|
print(f"F'(0) = {mp.nstr(A1, 8)},  |grad d(0)| = {mp.nstr(GRAD, 12)}")
check("the interface passes through the test point: Re F(0) = 0", abs(d(0)) < mpf('1e-25'))
check("the point is regular: F'(0) != 0", GRAD > mpf('0.1'))


# ---------------------------------------------------------------- 1. the normal jump

NORMAL = mp.conj(A1) / GRAD
check("the normal is a unit vector", abs(abs(NORMAL) - 1) < mpf('1e-25'))
check("the directional derivative of d along the normal is |F'(0)|",
      abs(mp.re(A1 * NORMAL) - GRAD) < mpf('1e-25'))

print("== 1. one-sided normal derivatives of |d| ==")
for t in [mpf('1e-3'), mpf('1e-4'), mpf('1e-5'), mpf('1e-6')]:
    qr = abs(d(t * NORMAL)) / t
    ql = abs(d(-t * NORMAL)) / (-t)
    check(f"t = {mp.nstr(t, 3)}: right quotient -> |F'(0)|",
          abs(qr - GRAD) < 10 * t, f"{mp.nstr(qr, 12)}")
    check(f"t = {mp.nstr(t, 3)}: left quotient -> -|F'(0)|",
          abs(ql + GRAD) < 10 * t, f"{mp.nstr(ql, 12)}")

jump = abs(d(mpf('1e-6') * NORMAL)) / mpf('1e-6') + abs(d(-mpf('1e-6') * NORMAL)) / mpf('1e-6')
check("the jump for |d| is 2|F'(0)|", abs(jump - 2 * GRAD) < mpf('1e-4'),
      f"{mp.nstr(jump, 12)} vs {mp.nstr(2 * GRAD, 12)}")
check("the jump for (1/2)|d| is |grad d(0)|", abs(jump / 2 - GRAD) < mpf('1e-4'))


# ---------------------------------------------------------------- 2/3. the defect rate

def circle_average_abs_d(R):
    """(1/2pi) int_0^{2pi} |d(R e^{i theta})| d theta."""
    f = lambda th: abs(d(R * exp(mpc(0, 1) * th)))
    return quad(f, [0, pi / 2, pi, 3 * pi / 2, 2 * pi]) / (2 * pi)


print("== 2. the mean-value defect of (1/2)|d| ==")
rates = []
for R in [mpf('0.1'), mpf('0.03'), mpf('0.01'), mpf('0.003'), mpf('0.001')]:
    defect = circle_average_abs_d(R) / 2          # (1/2)|d| has value 0 at the center
    rate = defect / R
    rates.append((R, defect, rate))
    check(f"R = {mp.nstr(R, 3)}: defect/R -> |grad d|/pi",
          abs(rate - GRAD / pi) < mpf('0.5') * R + mpf('1e-12'),
          f"{mp.nstr(rate, 12)} vs {mp.nstr(GRAD / pi, 12)}")

check("the limiting rate matches |grad d(0)|/pi to 4 digits",
      abs(rates[-1][2] - GRAD / pi) < mpf('1e-4'),
      f"{mp.nstr(rates[-1][2], 12)} vs {mp.nstr(GRAD / pi, 12)}")

# the full circle average (not halved) is (2/pi)|F'(0)| R
check("the un-halved average is (2/pi)|F'(0)| R",
      abs(circle_average_abs_d(mpf('0.001')) / mpf('0.001') - 2 / pi * GRAD) < mpf('1e-4'))

print("== 3. the defect is linear in R, not quadratic ==")
R1, R2 = rates[0][0], rates[-1][0]
D1, D2 = rates[0][1], rates[-1][1]
slope = log(D1 / D2) / log(R1 / R2)
check("log-log slope of the defect is 1 (a two-dimensional density would give 2)",
      abs(slope - 1) < mpf('0.01'), f"slope = {mp.nstr(slope, 8)}")


# ---------------------------------------------------------------- 4. the co-area prediction

def interface_x(y):
    """Solve d(x + iy) = 0 for x near 0: the level curve through the origin."""
    return findroot(lambda x: d(mpc(x, y)), mpf(0) + mpf('0.0') * y)


def interface_point(y):
    return mpc(interface_x(y), y)


def coarea_defect(R):
    """int_{|w|<R} log(R/|w|) dmu with dmu = (|grad d|/2pi) dH^1 on {d = 0}."""
    # the curve is x = g(y); find the y-range with |z(y)| <= R
    ytop = findroot(lambda y: abs(interface_point(y)) - R, R * mpf('0.9'))
    ybot = findroot(lambda y: abs(interface_point(y)) - R, -R * mpf('0.9'))

    def integrand(y):
        z = interface_point(y)
        h = R * mpf('1e-8')
        gp = (interface_x(y + h) - interface_x(y - h)) / (2 * h)
        ds = sqrt(1 + gp ** 2)
        w = abs(z)
        if w >= R:
            return mpf(0)
        return log(R / w) * abs(Fp(z)) / (2 * pi) * ds

    return quad(integrand, [ybot, 0, ytop])


print("== 4. the co-area prediction against the measured defect ==")
for R in [mpf('0.01'), mpf('0.003'), mpf('0.001')]:
    meas = circle_average_abs_d(R) / 2
    pred = coarea_defect(R)
    check(f"R = {mp.nstr(R, 3)}: co-area prediction matches the defect",
          abs(pred - meas) / meas < mpf('0.02'),
          f"pred {mp.nstr(pred, 10)}  meas {mp.nstr(meas, 10)}  rel "
          f"{mp.nstr(abs(pred - meas) / meas, 4)}")

# the same identity in the linear model, where both sides are exact
S = mpf('1.7')
lin_defect = quad(lambda th: abs(S * mp.re(exp(mpc(0, 1) * th))), [0, pi / 2, pi, 3 * pi / 2,
                                                                   2 * pi]) / (2 * pi) / 2
check("linear model: the defect rate is s/pi exactly",
      abs(lin_defect - S / pi) < mpf('1e-20'),
      f"{mp.nstr(lin_defect, 12)} vs {mp.nstr(S / pi, 12)}")
check("linear model: 1/pi is the same constant the general interface produced",
      abs(lin_defect / S - rates[-1][2] / GRAD) < mpf('1e-4'))

print()
if FAIL:
    print("FAILURES:", FAIL)
    raise SystemExit(1)
print("check_charge_density_general.py: ALL PASS")
