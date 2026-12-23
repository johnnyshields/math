r"""Paper section 9 (Generic bi-infinite bands and two sinc edges) -- eq:edge-morse, eq:Cpm.

The three steps of `hθ`, which `EdgeUniform` now proves:

(1) natMul_edgeParam_sq: with P = p_* - lam/n^2 and edgeParam p_* kappa u = P,
        (n u)^2 = -lam / (kappa p_* P),   exactly.

(2) tendstoUniformlyOn_natMul_sq: that family converges uniformly on lam in [a,b] to
        -lam / (kappa p_*^2),
    at rate O(1/n^2) -- numerator constant, denominator uniformly convergent and bounded
    away from zero.

(3) eq_of_sq_eq_of_branch and edgeScalingLimit_sq:
        (sigma * l'/i)^2 = (pi sqrt(lam/C))^2,
    and the branch condition |w-v| <= |w+v| picks the right root of the two.  Also checked:
    the OTHER root satisfies the square identity and fails the branch condition, so the
    hypothesis is doing real work rather than decorating the statement.

(4) edgeConst_identity: C l'^2 = pi^2 kappa p_*^2 for C = scaleConst p_* tau f2,
    kappa = f2/2, l' = 1/tau -- the scalar identity step (3) consumes, which is eq:Cpm
    (scaleConst_div_pi_sq) together with branchDeriv_eq.

(5) End to end: n * theta(u_n(lam)) -> pi sqrt(lam/C) uniformly on [a,b] with 0 < a, at
    rate O(1/n^2).

Note on signs, which this script had to be corrected on.  The theorem is stated for the
UPPER-edge parametrization p = p_* - lam/n^2, where eq:Cpm has f''(tau_+) > 0, so
kappa = f''/2 > 0 and C = pi^2 kappa p_*^2 tau^2 > 0.  Then sigma^2 = -lam/(kappa p_*^2) < 0,
sigma is imaginary, and w = sigma l'/i is real -- which is what makes theta real on the band
side.  The LOWER edge runs p = p_* + lam/n^2 and carries f''(tau_-) < 0; in the theorem's
variables that is the SAME statement with kappa replaced by -kappa, since
sigma^2 = lam/(kappa p_*^2) = -lam/((-kappa) p_*^2) and eq:Cpm's explicit minus makes
C = -pi^2 kappa p_*^2 tau^2 > 0.  Mixing the two -- lower-edge kappa with upper-edge
parametrization -- is inconsistent and fails the square identity; both consistent
combinations are exercised below.

Arbitrary precision (mpmath).  Every claim is an assert.
"""

import mpmath as mp

mp.mp.dps = 30
J = mp.mpc(0, 1)

# (pc, tau, f2, edge)  --  "upper": f2 > 0, kappa = f2/2;  "lower": f2 < 0, kappa = -f2/2
CASES = [
    ("0.42", "1.3", "0.7", "upper"),
    ("0.8", "2.1", "1.9", "upper"),
    ("0.31", "-0.8", "-1.1", "lower"),
    ("0.55", "-1.6", "-2.4", "lower"),
]


def data(pc, tau, f2, edge):
    kap = f2 / 2 if edge == "upper" else -f2 / 2            # the theorem's kappa
    C = mp.pi ** 2 * kap * pc ** 2 * tau ** 2               # eq:Cpm, positive either way
    lp = 1 / tau                                            # l' = psi'(0)/tau, psi'(0)=1
    assert kap > 0 and C > 0, (pc, tau, f2, edge)
    return kap, C, lp


for row in CASES:
    pc, tau, f2 = (mp.mpf(x) for x in row[:3])
    edge = row[3]
    kap, C, lp = data(pc, tau, f2, edge)
    a, b = mp.mpf("0.4"), mp.mpf("6.0")

    edgeParam = lambda u: 1 / (1 / pc - kap * u ** 2)

    # --- (1) the closed form, exactly --------------------------------------
    for n in [5, 60, 700]:
        for lam in [a, (a + b) / 2, b]:
            P = pc - lam / n ** 2
            u2 = (P - pc) / (kap * pc * P)                  # edgeParam_sq_mul
            u = mp.sqrt(u2)                                 # a branch
            assert abs(edgeParam(u) - P) < mp.mpf(10) ** (-22), ("edgeParam", n, lam)
            assert abs((n * u) ** 2 - (-lam / (kap * pc * P))) < mp.mpf(10) ** (-20), \
                ("natMul_edgeParam_sq", n, lam)

    # --- (2) uniform convergence of the square, rate O(1/n^2) --------------
    def supsq(n, m=120):
        w = mp.mpf(0)
        for i in range(m + 1):
            lam = a + (b - a) * mp.mpf(i) / m
            P = pc - lam / n ** 2
            w = max(w, abs(-lam / (kap * pc * P) - (-lam / (kap * pc * pc))))
        return w

    s1, s2 = supsq(50), supsq(200)
    assert s2 < s1 and s1 / s2 > 14, ("rate (2)", row, float(s1 / s2))

    # --- (3) the square identity and the branch ----------------------------
    for lam in [a, (a + b) / 2, b]:
        sig2 = -lam / (kap * pc * pc)
        sig = mp.sqrt(sig2)
        target = mp.pi * mp.sqrt(lam / C)
        for w in [sig * (lp / J), -sig * (lp / J)]:
            assert abs(w ** 2 - target ** 2) < mp.mpf(10) ** (-20), \
                ("edgeScalingLimit_sq", row, lam, w)
        good = [w for w in [sig * (lp / J), -sig * (lp / J)]
                if abs(w - target) < abs(w + target) + mp.mpf(10) ** (-25)]
        bad = [w for w in [sig * (lp / J), -sig * (lp / J)]
               if abs(w - target) > abs(w + target)]
        assert len(good) == 1 and len(bad) == 1, ("branch selects one root", row, lam)
        assert abs(good[0] - target) < mp.mpf(10) ** (-20), ("branch picks target", row, lam)

    # --- (4) the scalar identity -------------------------------------------
    assert abs(C * lp ** 2 - mp.pi ** 2 * kap * pc ** 2) < mp.mpf(10) ** (-22), \
        ("edgeConst_identity", row)

    # --- (5) end to end -----------------------------------------------------
    def suptheta(n, m=120):
        w = mp.mpf(0)
        for i in range(m + 1):
            lam = a + (b - a) * mp.mpf(i) / m
            P = pc - lam / n ** 2
            nu = mp.sqrt((n ** 2) * ((P - pc) / (kap * pc * P)))
            th = nu * (lp / J)                               # theta'(0) = l'/i
            target = mp.pi * mp.sqrt(lam / C)
            w = max(w, min(abs(th - target), abs(-th - target)))
        return w

    t1, t2 = suptheta(50), suptheta(200)
    assert t2 < t1 and t1 / t2 > 14, ("rate (5)", row, float(t1 / t2))

    print(f"{edge} edge  pc={float(pc)}, tau={float(tau)}, f2={float(f2)}: "
          f"sq sup {float(s1):.2e}->{float(s2):.2e}, theta sup {float(t1):.2e}->{float(t2):.2e}")

print("(1) natMul_edgeParam_sq exact: OK")
print("(2) uniform convergence of the rescaled square, rate O(1/n^2): OK")
print("(3) edgeScalingLimit_sq, and the branch condition selects exactly one root: OK")
print("(4) edgeConst_identity: OK")
print("(5) n theta -> pi sqrt(lam/C) uniformly on [a,b], 0 < a: OK")
print("ALL PASS")
