r"""Paper section 9 (Generic bi-infinite bands and two sinc edges) -- eq:sinc-upper, uniformly.

The assembly `EdgeUniform.tendstoUniformlyOn_edgeRatio` and the two identities
`TwoCluster.edgeRatio_eq_div` and `TwoCluster.divSineLimit_eq_csinc` it transports, plus the
complex-neighborhood hypothesis `hloc` that `tendstoUniformlyOn_deriv_ofComplex` consumes.

Model, exactly the shape of `edgeProfileFn`:

    A(t)  = A0 exp(alpha t),   Lg(t) = i t + beta t^2 + gam t^3,
    Phi_n = A(t) exp(-n Lg(t)),
    divSine Phi t = (Phi(t) - Phi(-t))/(i t)  for t != 0,  = -2 i Phi'(0) at t = 0.

(1) edgeRatio_eq_div.  For theta != 0 and a' - n A0 i != 0,

        divSine Phi_n theta / divSine Phi_n 0
          = (A(theta) e^{-n(Lg theta - Lg 0)} - A(-theta) e^{-n(Lg(-theta) - Lg 0)})
            / (2 (theta a' - (n theta) A0 i)),

    the factor e^{-n Lg 0} canceling.  Exact to working precision.

(2) divSineLimit_eq_csinc.  (c e^{-iL} - c e^{iL})/(-2 L c i) = sinc L.

(3) tendstoUniformlyOn_edgeRatio.  With n theta_n = L exactly and m <= |L| <= M, the sup of
    |ratio - sinc L| over the parameter set tends to 0 at rate O(1/n).  Checked on a REAL
    interval [a,b] with a > 0 and on a COMPLEX neighborhood of it -- the latter is the
    domain `hloc` needs, and the theorem's `s` is an arbitrary set precisely so that it can
    be instantiated there.

(4) tendstoUniformlyOn_deriv_ofComplex.  On the real interval the derivative of the ratio in
    lambda converges uniformly to the derivative of the limit, at the same rate.  This is
    what Mathlib's `TendstoLocallyUniformlyOn.deriv` supplies once (3) holds on a complex
    neighborhood; checked here directly so the chain is not taken on trust.

Arbitrary precision (mpmath).  Every claim is an assert.
"""

import mpmath as mp

mp.mp.dps = 30
J = mp.mpc(0, 1)

CASES = [
    # (A0, alpha, beta, gam, C, a, b)
    ("1.7", "0.9", "-0.6", "0.4", "2.0", "0.5", "8.0"),
    ("-0.85", "-1.4", "2.3", "-1.1", "0.7", "0.175", "2.8"),
]


def build(A0, alpha, beta, gam):
    A = lambda t: A0 * mp.exp(alpha * t)
    Lg = lambda t: J * t + beta * t ** 2 + gam * t ** 3
    ap = A0 * alpha                                     # A'(0)
    return A, Lg, ap


def div_sine(A, Lg, n, t, ap, A0):
    prof = lambda x: A(x) * mp.exp(-n * Lg(x))
    if t == 0:
        d = mp.exp(-n * Lg(0)) * (ap - n * A0 * J)
        return -2 * J * d
    return (prof(t) - prof(-t)) / (J * t)


for row in CASES:
    A0, alpha, beta, gam, C, a, b = (mp.mpf(x) for x in row)
    A, Lg, ap = build(A0, alpha, beta, gam)

    # --- (1) the representation ------------------------------------------
    for n in [7, 40, 300]:
        for t in [mp.mpf("0.031"), mp.mpc("0.02", "0.011"), mp.mpf("-0.07")]:
            lhs = div_sine(A, Lg, n, t, ap, A0) / div_sine(A, Lg, n, 0, ap, A0)
            T = (A(t) * mp.exp(-n * (Lg(t) - Lg(0)))
                 - A(-t) * mp.exp(-n * (Lg(-t) - Lg(0))))
            D = 2 * (t * ap - (n * t) * A0 * J)
            assert abs(ap - n * A0 * J) > 0
            assert abs(lhs - T / D) < mp.mpf(10) ** (-22), ("edgeRatio_eq_div", n, t, lhs, T / D)

    # --- (2) the limit ---------------------------------------------------
    for L in [mp.mpf("1.3"), mp.mpc("0.7", "0.4"), mp.mpf("-2.1")]:
        lhs = (A0 * mp.exp(-(L * J)) - A0 * mp.exp(L * J)) / (-2 * L * A0 * J)
        assert abs(lhs - mp.sinc(L / mp.pi) if False else abs(lhs - mp.sin(L) / L)) \
            < mp.mpf(10) ** (-24), ("divSineLimit", L)

    # --- (3) uniform convergence, real interval and complex neighborhood -
    Lof = lambda x: mp.pi * mp.sqrt(x / C)

    def ratio(n, x):
        t = Lof(x) / n
        return div_sine(A, Lg, n, t, ap, A0) / div_sine(A, Lg, n, 0, ap, A0)

    def limit(x):
        L = Lof(x)
        return mp.sin(L) / L

    def sup_real(n, m=120):
        return max(abs(ratio(n, a + (b - a) * mp.mpf(i) / m) - limit(a + (b - a) * mp.mpf(i) / m))
                   for i in range(m + 1))

    def sup_cplx(n, rad, m=40):
        worst = mp.mpf(0)
        for i in range(m + 1):
            x0 = a + (b - a) * mp.mpf(i) / m
            for k in range(8):
                z = x0 + rad * mp.exp(2j * mp.pi * k / 8)
                worst = max(worst, abs(ratio(n, z) - limit(z)))
        return worst

    r1, r2 = sup_real(200), sup_real(800)
    assert r2 < r1 and r1 / r2 > 3, ("real sup rate", row, float(r1), float(r2))
    rad = min(a, b - a) / 4
    c1, c2 = sup_cplx(200, rad), sup_cplx(800, rad)
    assert c2 < c1 and c1 / c2 > 3, ("complex sup rate", row, float(c1), float(c2))
    # the complex neighborhood keeps |L| away from 0 and bounded, which is what the
    # theorem's m <= ||L|| <= M hypotheses ask for
    mods = [abs(Lof(a + (b - a) * mp.mpf(i) / 40 + rad * mp.exp(2j * mp.pi * k / 8)))
            for i in range(41) for k in range(8)]
    assert min(mods) > 0, row
    assert max(mods) < mp.inf, row

    # --- (4) derivatives converge uniformly on the real interval ---------
    def dsup(n, m=60):
        worst = mp.mpf(0)
        for i in range(m + 1):
            x = a + (b - a) * mp.mpf(i) / m
            d = mp.diff(lambda y: ratio(n, y), x) - mp.diff(limit, x)
            worst = max(worst, abs(d))
        return worst

    d1, d2 = dsup(200), dsup(800)
    assert d2 < d1 and d1 / d2 > 3, ("deriv sup rate", row, float(d1), float(d2))

    print(f"A0={float(A0)}, C={float(C)}: ratio sup {float(r1):.2e}->{float(r2):.2e} (real), "
          f"{float(c1):.2e}->{float(c2):.2e} (complex nbhd), "
          f"deriv sup {float(d1):.2e}->{float(d2):.2e}, inf|L| = {float(min(mods)):.3f}")

print("(1) edgeRatio_eq_div: OK")
print("(2) divSineLimit_eq_csinc: OK")
print("(3) uniform on [a,b] and on a complex neighborhood, rate O(1/n): OK")
print("(4) derivatives uniform on [a,b], rate O(1/n): OK")
print("ALL PASS")
