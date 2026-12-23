r"""Paper section 9 (Generic bi-infinite bands and two sinc edges) -- eq:sinc-upper.

Tests the residual `SincEdge` records against `hunif`: the claim that every input the
pointwise argument of `TwoCluster.tendsto_edgeRatio` consumes is a statement compactness
makes uniform.  Reading the proof, three of them are NOT -- each needs `L != 0`, i.e.
lambda bounded away from 0:

    hthe   : eventually theta_n != 0            (from hL : L != 0)
    hexp   : tendsto_nat_mul_sub_of_hasDerivAt  (its own hM : M != 0)
    hDne   : the denominator D_n is eventually nonzero

and the representation `ratio = T_n/D_n` (`hkey`) is only established where theta_n != 0.
At lambda = 0 both T_n and D_n vanish, so that representation is 0/0 there.

So the question this script answers is whether the OBSTRUCTION IS MATHEMATICAL OR ONLY
STRUCTURAL: is uniform convergence on an interval containing 0 actually true?

Model (exactly the shape `edgeProfileFn` has, with a nonconstant amplitude and a genuinely
quadratic branch, so nothing is trivialised):

    A(theta)  = A0 exp(alpha theta)
    Lg(theta) = i theta + beta theta^2
    Phi_n     = edgeProfileFn A Lg n,  divSine as in TwoCluster
    theta_n(lam) = pi sqrt(lam/C)/n         (so n theta_n = L(lam) exactly)
    ratio_n(lam) = divSine Phi_n (theta_n) / divSine Phi_n 0
    limit(lam)   = sinc(pi sqrt(lam/C))

Checked:

(1) ratio_n -> limit pointwise, including at lam = 0 where the ratio is exactly 1.
(2) sup over [a,b] with a > 0 of |ratio_n - limit| -> 0, at rate O(1/n).
(3) sup over [0,b] -- an interval CONTAINING the excluded point -- also -> 0, at the same
    rate.  So the limitation is structural: the statement is true there and the proof route
    is what does not reach it.
(4) The error near lam = 0 is not where the sup is attained, so nothing degrades there.

Arbitrary precision (mpmath).  Every claim is an assert.
"""

import mpmath as mp

mp.mp.dps = 30

J = mp.mpc(0, 1)

CASES = [
    # (A0, alpha, beta, C)
    ("1.0", "0.0", "0.0", "2.0"),        # the exact model: ratio is sinc identically
    ("1.7", "0.9", "-0.6", "2.0"),
    ("-0.85", "-1.4", "2.3", "0.7"),
]


def make(A0, alpha, beta, C):
    A = lambda t: A0 * mp.exp(alpha * t)
    Lg = lambda t: J * t + beta * t ** 2
    dA0 = A0 * alpha                       # A'(0)
    return A, Lg, dA0


def div_sine(A, Lg, n, t, dA0, A0):
    """TwoCluster.divSine (edgeProfileFn A Lg n) t, with the removable value at 0."""
    prof = lambda x: A(x) * mp.exp(-n * Lg(x))
    if t == 0:
        # deriv (edgeProfileFn A Lg n) 0 = exp(-n Lg 0) (A'(0) - n A(0) Lg'(0)), Lg'(0)=i
        d = mp.exp(-n * Lg(0)) * (dA0 - n * A0 * J)
        return -2 * J * d
    return (prof(t) - prof(-t)) / (J * t)


def ratio(A, Lg, n, lam, C, dA0, A0):
    t = mp.pi * mp.sqrt(mp.mpf(lam) / C) / n
    return div_sine(A, Lg, n, t, dA0, A0) / div_sine(A, Lg, n, 0, dA0, A0)


def limit(lam, C):
    return mp.sinc(mp.pi * mp.sqrt(mp.mpf(lam) / C))


def sup_err(A, Lg, n, lo, hi, C, dA0, A0, m=180):
    worst, arg = mp.mpf(0), None
    for i in range(m + 1):
        lam = lo + (hi - lo) * mp.mpf(i) / m
        e = abs(ratio(A, Lg, n, lam, C, dA0, A0) - limit(lam, C))
        if e > worst:
            worst, arg = e, lam
    return worst, arg


for row in CASES:
    A0, alpha, beta, C = (mp.mpf(x) for x in row)
    A, Lg, dA0 = make(A0, alpha, beta, C)

    # --- (1) pointwise, including lam = 0 -------------------------------
    assert abs(ratio(A, Lg, 40, mp.mpf(0), C, dA0, A0) - 1) < mp.mpf(10) ** (-25)
    assert abs(limit(mp.mpf(0), C) - 1) < mp.mpf(10) ** (-25)
    for lam in ["0.5", "1.0", "3.7"]:
        e = abs(ratio(A, Lg, 4000, mp.mpf(lam), C, dA0, A0) - limit(lam, C))
        assert e < mp.mpf(10) ** (-2), (row, lam, e)

    # --- (2) sup on an interval bounded away from 0 ---------------------
    lo_pos, hi = mp.mpf("0.25") * C, 4 * C
    e1, _ = sup_err(A, Lg, 200, lo_pos, hi, C, dA0, A0)
    e2, _ = sup_err(A, Lg, 800, lo_pos, hi, C, dA0, A0)
    assert e2 < e1 or e1 < mp.mpf(10) ** (-25), (row, e1, e2)
    if e1 > mp.mpf(10) ** (-25):
        rate = e1 / e2
        assert rate > 3, ("rate on [a,b], a>0", row, float(rate))

    # --- (3) sup on an interval CONTAINING 0 ----------------------------
    f1, a1 = sup_err(A, Lg, 200, mp.mpf(0), hi, C, dA0, A0)
    f2, a2 = sup_err(A, Lg, 800, mp.mpf(0), hi, C, dA0, A0)
    assert f2 < f1 or f1 < mp.mpf(10) ** (-25), (row, f1, f2)
    if f1 > mp.mpf(10) ** (-25):
        rate0 = f1 / f2
        assert rate0 > 3, ("rate on [0,b]", row, float(rate0))
    # the two sups are comparable: including 0 costs nothing
    assert f1 < 10 * e1 + mp.mpf(10) ** (-25), (row, e1, f1)

    # --- (4) the error near lam = 0 is not the worst --------------------
    near0, _ = sup_err(A, Lg, 200, mp.mpf(0), mp.mpf("0.02") * C, C, dA0, A0, m=60)
    assert near0 <= f1 + mp.mpf(10) ** (-25), (row, near0, f1)
    assert near0 < f1 or f1 < mp.mpf(10) ** (-25), \
        ("sup attained near 0", row, float(near0), float(f1))

    print(f"A0={float(A0)}, alpha={float(alpha)}, beta={float(beta)}, C={float(C)}: "
          f"sup[a,b] n=200 {float(e1):.3e} -> n=800 {float(e2):.3e}; "
          f"sup[0,b] {float(f1):.3e} -> {float(f2):.3e}; near 0 {float(near0):.3e}")

print("(1) pointwise convergence, lam = 0 included: OK")
print("(2) uniform on [a,b] with a > 0, rate O(1/n): OK")
print("(3) uniform on [0,b] too -- the excluded point is not a real obstruction: OK")
print("(4) the sup is not attained near lam = 0: OK")
print("ALL PASS")
