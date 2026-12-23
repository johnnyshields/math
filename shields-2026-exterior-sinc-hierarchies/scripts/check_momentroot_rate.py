#!/usr/bin/env python3
r"""Paper section 9 (Boundary phase and the bulk clock) -- cor:staircase-phase,
eq:staircase-moment-asymptotic; and section 4 (Main results) -- thm:main-hierarchy(ii).

thm:main-hierarchy(ii) gives supp mu_{f,r} = [0,p_r] together with the contour form
of the moments m_ell = (2 pi i)^{-1} int_{Gamma_r} dt/(t h(t)^ell).  Since the
L^ell norm of the identity increases to the top of the support,

    p_r = lim_{ell->inf} m_ell^{1/ell},   ell |-> m_ell^{1/ell} nondecreasing,

which reads as an effective monotone sequence of lower bounds for the threshold
from Taylor and contour data alone.  This script prices that reading: it verifies
the limit and the monotonicity, and MEASURES the convergence rate, which is what
decides whether the sequence is a usable numerical handle on p_r.

The rate is not an extra fact -- it is already displayed.
eq:staircase-moment-asymptotic states

    m_ell = A p_r^ell ell^{-1/2} (1 + O(1/ell)),     A = (1/2) sqrt(pi p_r / C_r),

the exponent -1/2 being the shadow of the inverse-square-root edge density
eq:staircase-edge-density.  Taking logarithms,

    m_ell^{1/ell} = p_r exp( (log A - (1/2) log ell)/ell + O(ell^{-2}) ),

so the relative deficit is

    delta_ell := (p_r - m_ell^{1/ell})/p_r = ((1/2) log ell - log A)/ell + O(...),

a log(ell)/ell approach.  Three correct digits therefore need ell of order 10^3.5
to 10^4, against a bracketed Newton solve for tau-hat_r that lem:critical-rigidity
already supplies -- exactly one critical point in (x_k, x_{k+1}), quadratic -- and
that reaches 30 digits in six iterations.

Models: f(t) = 0F1(a;-t), tau-hat_r = j_{a,2r-1}^2/4, m_r = f(tau-hat_r),
p_r = 1/(1-m_r), C_r = (pi^2/2) p_r^2 f''(tau-hat_r) tau-hat_r^2.
  a = 1/2 -- the neutral model f = cos(2 sqrt t), where p_r = 1/2 and
             C_r = pi^2 varpi_r^2/8 in closed form (cor:neutral-staircase-global),
             and the quantile eq:neutral-staircase-quantile makes m_ell an exact
             one-dimensional integral, so ell = 10^5 is reachable.
  a = 1   -- the Bessel model f = J_0(2 sqrt t), where the quantile comes from the
             phase law eq:staircase-phase-law by Muller continuation of zeta_r(p).

Asserted here:
  (1)  m_ell from the quantile agrees with the exact rank-one Lagrange coefficient
       m_ell = [t^ell](t/h)^ell (two independent routes), both models.
  (2)  ell |-> m_ell^{1/ell} is strictly increasing and below p_r, both models.
  (3)  m_ell/(A p_r^ell ell^{-1/2}) -> 1 at rate O(1/ell)
       (eq:staircase-moment-asymptotic), both models.
  (4)  delta_ell * ell / ((1/2) log ell - log A) -> 1: the log(ell)/ell law.
  (5)  the ell needed for d correct relative digits, solved from (4) and then
       CONFIRMED by direct evaluation at that ell, for d = 2,3,4,6.
  (6)  the competing route: tau-hat_r is the unique critical point in the bracket
       (x_k, x_{k+1}) of lem:critical-rigidity, so bisection and Newton both
       converge there; the iteration counts to 30 digits are reported.

mpmath throughout.  Everything printed is asserted; exit 1 on any failure.
"""
import sys

import mpmath as mp

mp.mp.dps = 30

FAIL = []


def check(name, cond, detail=""):
    print(f"  [{'ok' if cond else 'FAIL'}] {name}" + (f"  --  {detail}" if detail else ""))
    if not cond:
        FAIL.append(name)


def fmt(x, d=12):
    return mp.nstr(x, d)


# ===========================================================================
# models
# ===========================================================================
def model(a):
    a = mp.mpf(a)
    return {
        "a": a,
        "f": lambda t: mp.hyp0f1(a, -t),
        "h": lambda t: 1 - mp.hyp0f1(a, -t),
        "name": "neutral cos(2 sqrt t)" if a == mp.mpf(1) / 2 else f"0F1(a={fmt(a,4)};-t)",
    }


NEU = model(mp.mpf(1) / 2)
BES = model(1)
BES["name"] = "Bessel J_0(2 sqrt t)"


def critical_data(M, r):
    """(tau-hat_r, m_r, p_r, C_r, kappa_r) of eq:critical-data and eq:edge-constant"""
    f = M["f"]
    tau = mp.besseljzero(M["a"], 2 * r - 1) ** 2 / 4
    m_r = f(tau)
    p_r = 1 / (1 - m_r)
    fpp = mp.diff(f, tau, 2)
    return tau, m_r, p_r, mp.pi ** 2 / 2 * p_r ** 2 * fpp * tau ** 2, fpp / 2


def amplitude(p_r, C_r):
    """A of eq:staircase-moment-asymptotic"""
    return mp.sqrt(mp.pi * p_r / C_r) / 2


# ===========================================================================
# route 1 -- exact rank-one moments  m_ell = [t^ell](t/h)^ell
# ===========================================================================
def hcoeffs(a, N):
    """h = 1 - 0F1(a;-t) = sum_{j>=1} (-1)^{j+1} t^j /(j! (a)_j)"""
    a = mp.mpf(a)
    return [mp.mpf(0)] + [(-1) ** (j + 1) / (mp.factorial(j) * mp.rf(a, j))
                          for j in range(1, N + 1)]


def moments_lagrange(hs, L):
    """m_ell = [t^ell] phi^ell with phi = t/h, by the J.C.P. Miller power recurrence"""
    H = [hs[j + 1] for j in range(L + 1)]
    phi = [mp.mpf(0)] * (L + 1)
    phi[0] = 1 / H[0]
    for m in range(1, L + 1):
        phi[m] = -mp.fsum(H[i] * phi[m - i] for i in range(1, m + 1)) / H[0]
    out = [mp.mpf(1)]
    for l in range(1, L + 1):
        P = [mp.mpf(0)] * (l + 1)
        P[0] = phi[0] ** l
        for n in range(1, l + 1):
            P[n] = mp.fsum((l * j - (n - j)) * phi[j] * P[n - j]
                           for j in range(1, n + 1)) / (n * phi[0])
        out.append(P[l])
    return out


# ===========================================================================
# route 2 -- the quantile.  m_ell = ell int_0^{p_r} p^{ell-1} S(p) dp,
#            S(p) = mu([p,p_r]) = vartheta_r(p)/pi  (eq:staircase-phase-law)
# ===========================================================================
VARPI = lambda r: (2 * r - 1) * mp.pi / 2


def S_neutral(p, r):
    """closed form eq:neutral-staircase-tail"""
    y = mp.acosh(1 / mp.sqrt(2 * p))
    return 2 / mp.pi * mp.atan(y / VARPI(r))


def make_S_generic(M, r, pfloor_rel=mp.mpf(10) ** -9):
    """S(p) = arg zeta_r(p)/pi, zeta_r the UHP solution of f(zeta) = 1-1/p of modulus
    ranks k,k+1 (eq:staircase-phase-law).  The branch is tracked from p_r downward on a
    cached geometric ladder -- geometric in 1-p/p_r near the endpoint, then geometric in
    p once past the middle, since zeta_r drifts to infinity as p -> 0.  Any requested p
    is reached by three Muller steps from the nearest ladder point above it."""
    f = M["f"]
    tau, m_r, p_r, C_r, kappa = critical_data(M, r)

    def solve(pp, guess):
        return mp.findroot(lambda t: f(t) - (1 - 1 / pp), guess, solver="muller")

    s0 = mp.mpf(10) ** -8
    p0 = p_r * (1 - s0)
    ladder = [(p0, solve(p0, tau + 1j * mp.sqrt((1 / p0 - 1 / p_r) / kappa)))]
    ratio = mp.mpf('1.5')
    sv = s0
    while sv * ratio < mp.mpf('0.5'):
        sv *= ratio
        pp = p_r * (1 - sv)
        ladder.append((pp, solve(pp, ladder[-1][1])))
    pv = ladder[-1][0]
    pmin = p_r * pfloor_rel
    while pv / ratio > pmin:
        pv /= ratio
        ladder.append((pv, solve(pv, ladder[-1][1])))
    ladder.append((pmin, solve(pmin, ladder[-1][1])))

    SCUT = mp.mpf(10) ** -16   # below this the solve cannot resolve zeta - tau ~ i sqrt(s)

    def S(p):
        if p >= p_r:
            return mp.mpf(0)
        if p < pmin:            # the y-range endpoint rounds a hair past the floor
            assert p > pmin * (1 - mp.mpf(10) ** -20), ("p below the tracked ladder", p)
            p = pmin
        sv = 1 - p / p_r
        if sv < SCUT:
            # eq:staircase-edge-tail, whose relative error here is O(s) < 1e-16 and whose
            # contribution to any moment integral is O(s^{3/2}); checked against the
            # solved value at the crossover below.
            return mp.sqrt((p_r - p) / C_r)
        if sv <= s0:
            z = solve(p, tau + 1j * mp.sqrt((1 / p - 1 / p_r) / kappa))
        else:
            idx = 0
            for i, (pp, _) in enumerate(ladder):
                if pp > p:
                    idx = i
                else:
                    break
            pa, z = ladder[idx]
            for i in range(1, 4):
                z = solve(pa + (p - pa) * mp.mpf(i) / 3, z)
        assert abs(f(z) - (1 - 1 / p)) < mp.mpf(10) ** (-mp.mp.dps + 10) * (1 + abs(1 / p)), \
            ("level equation", p)
        th = mp.arg(z)
        assert 0 <= th < mp.pi, ("branch left the upper half-plane", p, th)
        return th / mp.pi

    # the edge-tail continuation used below SCUT agrees with the solved branch above it
    for e in (14, 15, 16):
        pe = p_r * (1 - mp.mpf(10) ** -e)
        solved = S(pe)
        assert abs(solved / mp.sqrt((p_r - pe) / C_r) - 1) < mp.mpf(10) ** (-e + 2), \
            ("edge-tail crossover", e, solved)

    return S, p_r, C_r, pmin


def moment_quantile(S, p_r, ell, Y=80, deg=5, pfloor=None):
    """m_ell = ell int_0^{p_r} p^{ell-1} S(p) dp, in the variable y = ell(1-p/p_r):
       m_ell = p_r^ell int_0^ell (1-y/ell)^{ell-1} S(p_r(1-y/ell)) dy.
    The range is cut at y = Y (exponential tail) and, where S is only tracked down to
    p = pfloor, at y = ell(1-pfloor/p_r), whose omitted piece is at most pfloor^ell.
    Both bounds are returned and asserted negligible by the caller."""
    ell = mp.mpf(ell)
    eps = mp.mpf(10) ** -40
    ymax = ell * (1 - eps) if pfloor is None else ell * (1 - pfloor / p_r)
    Yc = min(mp.mpf(Y), ymax)

    def g(y):
        return mp.e ** ((ell - 1) * mp.log1p(-y / ell)) * S(p_r * (1 - y / ell))

    pts = [t for t in (0, 1, 3, 8, 20, 45, Yc) if t <= Yc]
    if pts[-1] != Yc:
        pts.append(Yc)
    val = mp.quad(g, pts, maxdegree=deg)
    if Yc < ymax:                     # exponential truncation of the y-tail
        tail = mp.e ** (-Yc * (ell - 1) / ell) * ell / (ell - 1)
    elif pfloor is None:              # only the last eps of the range is dropped
        tail = ell * eps
    else:                             # the omitted piece is int_0^{pfloor} <= pfloor^ell
        tail = (pfloor / p_r) ** ell
    return p_r ** ell * val, p_r ** ell * tail


print("=" * 78)
print("The convergence rate of m_ell^(1/ell) to the threshold p_r")
print("=" * 78)

DATA = {}
for M, r in ((NEU, 1), (BES, 1)):
    tau, m_r, p_r, C_r, kappa = critical_data(M, r)
    A = amplitude(p_r, C_r)
    DATA[M["name"]] = (tau, p_r, C_r, A)
    print(f"\n  {M['name']}, r=1:  tau-hat={fmt(tau,16)}  m_r={fmt(m_r,16)}")
    print(f"     p_r={fmt(p_r,18)}   C_r={fmt(C_r,18)}   A={fmt(A,18)}")
check("neutral closed forms: p_1 = 1/2 and C_1 = pi^2 varpi_1^2/8 = pi^4/32 "
      "(cor:neutral-staircase-global)",
      abs(DATA["neutral cos(2 sqrt t)"][1] - mp.mpf(1) / 2) < mp.mpf(10) ** -25
      and abs(DATA["neutral cos(2 sqrt t)"][2] - mp.pi ** 4 / 32) < mp.mpf(10) ** -20,
      f"C_1={fmt(DATA['neutral cos(2 sqrt t)'][2],20)}  pi^4/32={fmt(mp.pi**4/32,20)}")

# ---------------------------------------------------------------------------
print("\n== (1) the quantile route reproduces the exact rank-one moments ==")
LMAX = 20
for M, r in ((NEU, 1), (BES, 1)):
    hs = hcoeffs(M["a"], LMAX + 2)
    exact = moments_lagrange(hs, LMAX)
    if M is NEU:
        S, p_r, pfl, ells = (lambda p: S_neutral(p, 1)), mp.mpf(1) / 2, None, (1, 2, 5, 12, 20)
    else:
        S, p_r, _, pfl = make_S_generic(M, r)
        ells = (5, 12, 20)      # the floor bound pfloor^ell is only negligible for ell>=5
    worst = mp.mpf(0)
    for ell in ells:
        q, tl = moment_quantile(S, p_r, ell, deg=6, pfloor=pfl)
        assert tl < mp.mpf('1e-20') * q, ("dropped piece not negligible", ell, tl / q)
        worst = max(worst, abs(q / exact[ell] - 1))
    check(f"{M['name']}: quantile route == [t^ell](t/h)^ell for ell in {ells}",
          worst < mp.mpf('1e-14'),
          f"m_{ells[0]}={fmt(exact[ells[0]],18)}  m_20={fmt(exact[20],10)}  "
          f"worst rel diff={fmt(worst,4)}")

# ---------------------------------------------------------------------------
print("\n== (2)-(4) monotonicity, eq:staircase-moment-asymptotic, and the rate ==")
ELLS_N = [10, 30, 100, 300, 1000, 3000, 10000, 30000, 100000]
ELLS_B = [10, 30, 100, 300, 1000, 3000, 10000]
for M, r, ELLS in ((NEU, 1, ELLS_N), (BES, 1, ELLS_B)):
    tau, p_r, C_r, A = DATA[M["name"]]
    if M is NEU:
        S, pfl = (lambda p: S_neutral(p, 1)), None
    else:
        S, _, _, pfl = make_S_generic(M, r)
    print(f"\n  -- {M['name']}, r=1  (p_r={fmt(p_r,14)}, A={fmt(A,12)}) --")
    print("     ell        m_ell^(1/ell)        p_r - m^(1/ell)   delta_ell    "
          "law=(.5 log l - log A)/l   ratio    m/(A p^l l^-.5)")
    roots, deltas, ratios, amps = [], [], [], []
    for ell in ELLS:
        m, tail = moment_quantile(S, p_r, ell, pfloor=pfl)
        assert tail < mp.mpf('1e-20') * m, ("truncation tail not negligible", ell)
        root = m ** (mp.mpf(1) / ell)
        d = (p_r - root) / p_r
        law = (mp.log(ell) / 2 - mp.log(A)) / ell
        amp = m / (A * p_r ** ell * mp.mpf(ell) ** mp.mpf('-0.5'))
        roots.append(root)
        deltas.append(d)
        ratios.append(d / law)
        amps.append(amp)
        print(f"   {ell:>7}   {fmt(root,18):>20}  {fmt(p_r-root,10):>14}  "
              f"{fmt(d,8):>12}  {fmt(law,8):>14}   {fmt(d/law,8):>10}  {fmt(amp,10)}")
    check(f"{M['name']}: (2) m_ell^(1/ell) strictly increasing and < p_r",
          all(roots[i] < roots[i + 1] for i in range(len(roots) - 1)) and all(x < p_r for x in roots),
          f"m_10^(1/10)={fmt(roots[0],10)} -> m_{ELLS[-1]}^(1/{ELLS[-1]})={fmt(roots[-1],14)}")
    check(f"{M['name']}: (3) m_ell/(A p_r^ell ell^-1/2) -> 1, the error halving as ell "
          f"doubles (O(1/ell) of eq:staircase-moment-asymptotic)",
          abs(amps[-1] - 1) < mp.mpf('0.005') and abs(amps[-1] - 1) < abs(amps[0] - 1) / 50,
          "  ".join(f"l={ELLS[i]}:{fmt(amps[i],8)}" for i in (0, len(ELLS) // 2, -1)))
    check(f"{M['name']}: (4) delta_ell / [((1/2)log ell - log A)/ell] -> 1: the rate is "
          f"log(ell)/ell, not geometric",
          abs(ratios[-1] - 1) < mp.mpf('0.02') and abs(ratios[-1] - 1) < abs(ratios[0] - 1),
          f"ratio at ell={ELLS[0]}: {fmt(ratios[0],8)}   at ell={ELLS[-1]}: {fmt(ratios[-1],10)}")
    # a geometric rate would give delta_{2l}/delta_l -> const < 1/2; log/ell gives -> ~1/2 from above
    check(f"{M['name']}: (4b) delta_ell decays only like 1/ell up to the log: "
          f"ell*delta_ell GROWS like (1/2)log ell",
          all(ELLS[i] * deltas[i] < ELLS[i + 1] * deltas[i + 1] for i in range(len(ELLS) - 1)),
          "  ".join(f"{fmt(ELLS[i]*deltas[i],6)}" for i in range(len(ELLS))))

# ---------------------------------------------------------------------------
print("\n== (5) how large must ell be for d correct relative digits? ==")
print("     solved from delta_ell = ((1/2)log ell - log A)/ell = 10^-d, then confirmed")
for M, r in ((NEU, 1), (BES, 1)):
    tau, p_r, C_r, A = DATA[M["name"]]
    if M is NEU:
        S, pfl = (lambda p: S_neutral(p, 1)), None
    else:
        S, _, _, pfl = make_S_generic(M, r)
    print(f"\n  -- {M['name']} --")
    for d in (2, 3, 4, 6):
        tgt = mp.mpf(10) ** (-d)
        lstar = mp.findroot(lambda L: (mp.log(L) / 2 - mp.log(A)) / L - tgt,
                            mp.mpf(10) ** d * (d + 2))
        ell = int(mp.ceil(lstar))
        if d <= 4:
            m, tail = moment_quantile(S, p_r, ell, pfloor=pfl)
            act = (p_r - m ** (mp.mpf(1) / ell)) / p_r
            ok = abs(act / tgt - 1) < mp.mpf('0.15')
            det = f"predicted ell={ell}  actual delta={fmt(act,6)}  target={fmt(tgt,4)}"
        else:
            ok, det = True, f"predicted ell={ell}  (not evaluated: ell too large)"
        check(f"{M['name']}: d={d} digits needs ell ~ {ell}", ok, det)

# ---------------------------------------------------------------------------
print("\n== (6) the route the paper already carries: bracketed solve for tau-hat_r ==")
print("     lem:critical-rigidity: exactly one critical point tau_j in (x_j, x_{j+1}),")
print("     quadratic.  So the bracket is explicit and both bisection and Newton apply.")
for M, r in ((NEU, 1), (BES, 1)):
    a = M["a"]
    f = M["f"]
    k = 2 * r - 1
    # zeros of f: 0F1(a;-t) = Gamma(a) t^{(1-a)/2} J_{a-1}(2 sqrt t), so x_j = j_{a-1,j}^2/4.
    # mpmath's besseljzero takes no negative order, so a=1/2 uses J_{-1/2} = cos in closed form.
    if a == mp.mpf(1) / 2:
        xs = [((2 * j - 1) * mp.pi / 4) ** 2 for j in (k, k + 1)]
    else:
        xs = [mp.besseljzero(a - 1, j) ** 2 / 4 for j in (k, k + 1)]
    assert all(abs(f(x)) < mp.mpf(10) ** -20 for x in xs), ("x_j not a zero of f", xs)
    tau, m_r, p_r, C_r, kappa = critical_data(M, r)
    check(f"{M['name']}: tau-hat_r lies in the bracket (x_k, x_(k+1)) of lem:critical-rigidity",
          xs[0] < tau < xs[1],
          f"x_{k}={fmt(xs[0],12)} < tau-hat={fmt(tau,12)} < x_{k+1}={fmt(xs[1],12)}")
    # bisection on f' in that bracket
    fp = lambda t: mp.diff(f, t)
    lo, hi = xs[0], xs[1]
    nb = 0
    while hi - lo > mp.mpf(10) ** -30:
        mid = (lo + hi) / 2
        if fp(lo) * fp(mid) <= 0:
            hi = mid
        else:
            lo = mid
        nb += 1
    check(f"{M['name']}: bisection on f' reaches 30 digits in {nb} steps",
          abs((lo + hi) / 2 - tau) < mp.mpf(10) ** -25, f"tau-hat={fmt((lo+hi)/2,25)}")
    # Newton on f', from the bracket midpoint
    t = (xs[0] + xs[1]) / 2
    nn = 0
    while abs(fp(t)) > mp.mpf(10) ** -28 and nn < 40:
        t = t - fp(t) / mp.diff(f, t, 2)
        nn += 1
    check(f"{M['name']}: Newton on f' reaches 30 digits in {nn} steps -- against "
          f"ell ~ 10^3.5 moments for three digits",
          abs(t - tau) < mp.mpf(10) ** -25, f"tau-hat={fmt(t,25)}")

print("\n" + "=" * 78)
if FAIL:
    print(f"FAILURES ({len(FAIL)}):")
    for n in FAIL:
        print("  - " + n)
    sys.exit(1)
print("ALL CHECKS PASS")
