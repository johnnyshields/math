"""Paper section 9 (Boundary phase and the bulk clock).  Local uniformity of the
argument series behind `eq:staircase-phase-law`.

The proof of `cor:staircase-phase` builds a continuous argument of `f` on the upper
half plane from the series

    sum_nu arg(1 - z/x_nu),        arg(1 - z/x_nu) in (-pi, 0) for z in C_+,

and justifies convergence by the tail bound `O((Im z) sum x_nu^{-1})`.  Continuity of
the sum needs that convergence to be locally uniform, not merely pointwise; the tail
bound already gives this, and this script checks the two facts that make it work on the
standing class `f(t) = e^{-gamma t} prod (1 - t/x_nu)`, `sum 1/x_nu < infinity`.

  (A) the elementary majorant: for |z| <= A and x_nu >= 2A,
          |arg(1 - z/x_nu)| <= 2 (Im z) / x_nu <= 2A / x_nu,
      so the Weierstrass M-test applies with M_nu = 2A/x_nu, summable by hypothesis;
  (B) the resulting tail sup over a compact K subset C_+ goes to zero uniformly, i.e.
          sup_{z in K} sum_{nu > N} |arg(1 - z/x_nu)| -> 0,
      tested on the Bessel level sequence x_nu = j_{0,nu}^2 / 4 (`phi_1(t) = J_0(2 sqrt t)`,
      the paper's worked example) and on x_nu = nu^2;
  (C) pointwise convergence alone is not what is used: the partial sums are continuous,
      so the limit inherits continuity only through (B).  Checked by exhibiting the
      partial-sum modulus of continuity on K stabilizing in N;
  (D) the value is read off at `tauhat_r`, which lies ON the real axis, so the series is
      needed up to the boundary and not merely on compacts of C_+.  The `(Im z)` factor in
      the tail bound is what delivers that: it vanishes at the axis, whereas a bound
      `C_K / x_nu` uniform on a compact of C_+ carries no such factor and says nothing
      there.  Checked on compacts meeting the axis inside a gap `(x_k, x_{k+1})`, where the
      sum equals `-k pi` -- the constant the phase argument then propagates across
      `(0, p_r)`.  A factor argument is undefined at `z = x_nu` itself, which is why the
      claim is continuity away from the zeros.

The strict inequality `arg(1 - z/x_nu) < 0` on C_+ is also checked, since the sign is
what makes the argument monotone in the contradiction step.
"""

import mpmath as mp

mp.mp.dps = 30

FAILURES = []


def check(label, ok, detail=""):
    print(f"{'PASS' if ok else 'FAIL'}  {label}{('  ' + detail) if detail else ''}")
    if not ok:
        FAILURES.append(label)


def arg_factor(z, x):
    return mp.arg(1 - z / x)


# ---------------------------------------------------------------- zero sequences
def bessel_levels(count):
    """x_nu = j_{0,nu}^2 / 4: the zeros of phi_1(t) = J_0(2 sqrt t)."""
    return [mp.besseljzero(0, nu) ** 2 / 4 for nu in range(1, count + 1)]


def square_levels(count):
    return [mp.mpf(nu) ** 2 for nu in range(1, count + 1)]


SEQUENCES = {"bessel j_{0,nu}^2/4": bessel_levels, "nu^2": square_levels}

# A compact K in C_+: a grid on [-3, 3] x [1/4, 3].
K = [mp.mpc(re, im)
     for re in [mp.mpf(k) / 2 for k in range(-6, 7)]
     for im in [mp.mpf(1) / 4, mp.mpf(1) / 2, mp.mpf(1), mp.mpf(2), mp.mpf(3)]]
A = max(abs(z) for z in K)

# ---------------------------------------------------------- (A) the majorant bound
worst = mp.mpf(0)
for name, seq in SEQUENCES.items():
    xs = seq(400)
    for x in xs:
        if x < 2 * A:
            continue
        for z in K:
            lhs = abs(arg_factor(z, x))
            rhs = 2 * z.imag / x
            worst = max(worst, lhs / rhs)
check("|arg(1 - z/x)| <= 2 (Im z)/x once x >= 2|z|",
      worst <= 1, f"worst ratio {mp.nstr(worst, 8)} over both sequences")

# The majorant is summable: sum 1/x_nu < infinity is the standing hypothesis.
for name, seq in SEQUENCES.items():
    xs = seq(4000)
    tail = mp.fsum(1 / x for x in xs[2000:])
    check(f"tail of sum 1/x_nu is small for {name}",
          tail < mp.mpf("0.02"), f"sum_{{nu>2000}} 1/x_nu = {mp.nstr(tail, 6)}")

# ------------------------------------------- (B) uniform smallness of the tail on K
for name, seq in SEQUENCES.items():
    xs = seq(4000)
    sups = []
    for N in (100, 400, 1600):
        sup = max(mp.fsum(abs(arg_factor(z, x)) for x in xs[N:]) for z in K)
        sups.append(sup)
    decreasing = all(sups[i] > sups[i + 1] for i in range(len(sups) - 1))
    check(f"sup_K of the tail decreases to 0 for {name}",
          decreasing and sups[-1] < mp.mpf("0.05"),
          f"N=100,400,1600 -> {[mp.nstr(s, 5) for s in sups]}")

# ------------------------------------ (C) equicontinuity of the partial sums on K
# If convergence were only pointwise the modulus of continuity could degrade with N.
for name, seq in SEQUENCES.items():
    xs = seq(4000)
    h = mp.mpf(1) / 1000
    mods = []
    for N in (100, 400, 1600):
        m = mp.mpf(0)
        for z in K:
            s0 = mp.fsum(arg_factor(z, x) for x in xs[:N])
            s1 = mp.fsum(arg_factor(z + h, x) for x in xs[:N])
            m = max(m, abs(s1 - s0))
        mods.append(m)
    spread = max(mods) / min(mods)
    check(f"partial-sum modulus of continuity on K stabilizes for {name}",
          spread < mp.mpf("1.05"),
          f"N=100,400,1600 -> {[mp.nstr(m, 5) for m in mods]}")

# ------------------- (D) continuity up to the real axis, away from the x_nu
def arg_factor_limit(z, x):
    """arg(1 - z/x) on the branch continued from C_+.

    For z in C_+ the point 1 - z/x lies in the lower half plane and mpmath already
    returns a value in (-pi, 0).  On the real axis with x < z it returns +pi, while
    the limit from above is -pi; that is the branch the proof fixes.
    """
    a = mp.arg(1 - z / x)
    return a - 2 * mp.pi if a > 0 else a


xs_b = bessel_levels(4000)
# Gaps (x_k, x_{k+1}) of the Bessel levels, and an interior compact of each.
for k, (lo, hi) in enumerate(
        [(xs_b[i], xs_b[i + 1]) for i in range(3)], start=1):
    pad = (hi - lo) / 5
    taus = [lo + pad + (hi - lo - 2 * pad) * mp.mpf(j) / 4 for j in range(5)]
    worst_axis = mp.mpf(0)
    worst_near = mp.mpf(0)
    for tau in taus:
        on_axis = mp.fsum(arg_factor_limit(tau, x) for x in xs_b)
        worst_axis = max(worst_axis, abs(on_axis + k * mp.pi))
        for eps in (mp.mpf(10) ** -3, mp.mpf(10) ** -6, mp.mpf(10) ** -9):
            near = mp.fsum(arg_factor_limit(mp.mpc(tau, eps), x) for x in xs_b)
            worst_near = max(worst_near, abs(near + k * mp.pi))
    check(f"sum of arguments equals -{k} pi on the axis in gap "
          f"({mp.nstr(lo, 5)}, {mp.nstr(hi, 5)})",
          worst_axis < mp.mpf(10) ** -20,
          f"worst |S + {k} pi| = {mp.nstr(worst_axis, 4)}")
    check(f"and extends continuously to it from C_+ (k = {k})",
          worst_near < mp.mpf(10) ** -2,
          f"worst |S(tau + i eps) + {k} pi| = {mp.nstr(worst_near, 4)}")

# The qualifier "away from the x_nu" is load-bearing, not decorative: approaching a level
# itself, the colliding factor contributes arg(-i eps / x_nu) = -pi/2, so the limit is
# halfway between the values of the two adjacent gaps and the sum has no continuous
# extension there.
for i in range(3):
    x = xs_b[i]
    vals = [mp.fsum(arg_factor_limit(mp.mpc(x, eps), xx) for xx in xs_b)
            for eps in (mp.mpf(10) ** -6, mp.mpf(10) ** -9)]
    target = -(i * mp.pi + mp.pi / 2)
    check(f"at z = x_{i + 1} the limit is the half-integer value {mp.nstr(target, 5)}",
          all(abs(v - target) < mp.mpf(10) ** -4 for v in vals),
          f"eps=1e-6,1e-9 -> {[mp.nstr(v, 8) for v in vals]}, "
          f"neither gap value {mp.nstr(-i * mp.pi, 5)} nor "
          f"{mp.nstr(-(i + 1) * mp.pi, 5)}")

# -------------------------------------------------- sign of each factor argument
neg = all(arg_factor(z, x) < 0
          for z in K for x in bessel_levels(50))
check("arg(1 - z/x_nu) < 0 strictly on C_+", neg)

print()
if FAILURES:
    raise SystemExit(f"check_phase_argument_uniformity.py: {len(FAILURES)} FAILED: {FAILURES}")
print("check_phase_argument_uniformity.py: ALL PASS")
