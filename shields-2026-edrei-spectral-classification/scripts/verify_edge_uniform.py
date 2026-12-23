r"""Paper section 9 (Generic bi-infinite bands and two sinc edges) -- eq:sinc-upper, uniformly.

The four ingredients the uniform edge-ratio argument consumes, which the Lean module
`EdreiClass.EdgeUniform` turns into theorems.  Model exactly as in `edgeProfileFn`:

    A(theta) = A0 exp(alpha theta),  Lg(theta) = i theta + beta theta^2 + gam theta^3,
    theta_n(x) = L(x)/n  (so n theta_n = L exactly),  L(x) = pi sqrt(x/C) on x in [a,b].

(1) tendstoUniformlyOn_of_natMul:  sup_x |theta_n(x)| -> 0, at rate O(1/n), with NO lower
    bound on |L|.  Checked on [0,b] as well as on [a,b] with a>0.

(2) tendstoUniformlyOn_natMul_sub:  sup_x |n(Lg(theta_n) - Lg 0) - L i| -> 0, again with no
    lower bound on |L|.  The Lean proof factors Lg(theta) - Lg(0) = theta * dslope Lg 0 theta
    -- exact for every theta, including 0 -- so the puncture that
    `tendsto_nat_mul_sub_of_hasDerivAt` needs (its hM : M != 0) is absent.  Checked here by
    including x = 0 in the sup.

(3) tendstoUniformlyOn_comp:  sup_x |A(theta_n(x)) - A(0)| -> 0 from (1) and continuity of A
    at 0; and the same through exp on a bounded set.

(4) The denominator D_n(x) = 2(theta_n a' - (n theta_n) A0 i) and its limit
    D(x) = -2 L A0 i.  inf_x |D(x)| = 2 m |A0| > 0 requires m = inf|L| > 0: on [0,b] the
    infimum is 0, and that is the one ingredient a > 0 is needed for.  Checked both ways.

Also checked: the product and quotient bounds the Lean lemmas assume are the true ones --
a product of uniformly convergent families need not converge uniformly without bounded
limits, exhibited by an explicit counterexample, so `tendstoUniformlyOn_mul`'s hypotheses
are not decorative.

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

GRID = 160


def sup_over(fn, lo, hi, m=GRID):
    worst, arg = mp.mpf(0), None
    for i in range(m + 1):
        x = lo + (hi - lo) * mp.mpf(i) / m
        v = abs(fn(x))
        if v > worst:
            worst, arg = v, x
    return worst, arg


for row in CASES:
    A0, alpha, beta, gam, C, a, b = (mp.mpf(x) for x in row)
    A = lambda t: A0 * mp.exp(alpha * t)
    Lg = lambda t: J * t + beta * t ** 2 + gam * t ** 3
    dA0 = A0 * alpha
    Lof = lambda x: mp.pi * mp.sqrt(x / C)
    th = lambda n, x: Lof(x) / n

    for lo, hi, tag in [(a, b, "[a,b]"), (mp.mpf(0), b, "[0,b]")]:
        # --- (1) sup |theta_n| -> 0 at rate 1/n ---------------------------
        s1 = lambda x, n=200: th(n, x)
        e1, _ = sup_over(lambda x: th(200, x), lo, hi)
        e2, _ = sup_over(lambda x: th(800, x), lo, hi)
        assert e2 < e1, (row, tag, e1, e2)
        assert abs(e1 / e2 - 4) < mp.mpf("0.01"), ("rate (1)", tag, float(e1 / e2))

        # --- (2) sup |n(Lg(theta_n) - Lg 0) - L i| -> 0 -------------------
        def d2(x, n):
            return n * (Lg(th(n, x)) - Lg(0)) - Lof(x) * J

        f1, _ = sup_over(lambda x: d2(x, 200), lo, hi)
        f2, _ = sup_over(lambda x: d2(x, 800), lo, hi)
        assert f2 < f1, (row, tag, f1, f2)
        assert f1 / f2 > 3, ("rate (2)", tag, float(f1 / f2))
        # at x = 0 the deviation is exactly 0: no puncture
        assert abs(d2(mp.mpf(0), 200)) < mp.mpf(10) ** (-25), ("no puncture", row)

        # --- (3) sup |A(theta_n) - A(0)| -> 0 ----------------------------
        g1, _ = sup_over(lambda x: A(th(200, x)) - A(0), lo, hi)
        g2, _ = sup_over(lambda x: A(th(800, x)) - A(0), lo, hi)
        assert g2 < g1, (row, tag, g1, g2)
        assert g1 / g2 > 3, ("rate (3)", tag, float(g1 / g2))

    # --- (4) the denominator's lower bound -------------------------------
    Dlim = lambda x: -2 * Lof(x) * A0 * J
    inf_pos = min(abs(Dlim(a + (b - a) * mp.mpf(i) / GRID)) for i in range(GRID + 1))
    assert inf_pos > 0, (row, inf_pos)
    assert abs(inf_pos - 2 * Lof(a) * abs(A0)) < mp.mpf(10) ** (-20), (row,)
    # on [0,b] the infimum is 0 -- the one place a > 0 is load-bearing
    assert abs(Dlim(mp.mpf(0))) == 0, (row,)

    print(f"A0={float(A0)}, C={float(C)}: (1)-(3) uniform on [a,b] and [0,b]; "
          f"inf|D| on [a,b] = {float(inf_pos):.4f}, on [0,b] = 0")

# --- the boundedness hypotheses of tendstoUniformlyOn_mul are not decorative ---
# f_n(x) = 1/n -> 0 uniformly on R, g_n(x) = x -> x uniformly (constantly), but
# f_n g_n = x/n does NOT converge uniformly on R: sup_x |x/n| = infinity for every n.
for n in [10, 100, 1000]:
    sup_prod = max(abs(x / n) for x in [mp.mpf(10) ** k for k in range(0, 8)])
    assert sup_prod > 1, n
print("unbounded limits break the uniform product: hypotheses are load-bearing -- OK")

print("(1) sup|theta_n| -> 0, no lower bound on L needed: OK")
print("(2) exponent uniform through dslope, no puncture at L = 0: OK")
print("(3) amplitude uniform from continuity at 0: OK")
print("(4) inf|D| > 0 iff inf|L| > 0 -- the sole role of a > 0: OK")
print("ALL PASS")
