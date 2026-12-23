r"""Paper section 9 (Generic bi-infinite bands and two sinc edges) -- prop:two-cluster,
eq:edge-analytic.

The two instantiation pieces `EdgeBranch` supplies, both independent of the packet expansion:

(1) exists_analyticAt_log.  For g analytic at 0 with g(0) != 0, the local branch

        L(z) = log g(0) + log(g(z)/g(0))

    satisfies exp(L z) = g z near 0, L(0) = log g(0), and L'(0) = g'(0)/g(0) -- the
    logarithmic derivative EdgeUniformizer.branchDeriv_eq consumes.  Checked for g(0) of
    both signs, since the construction must not care.

(2) The reflection algebra.  EdgeReflective g means g(-z) = conj g(conj z).  Checked:
    closure under product and quotient; g(0) real; and -- the point -- that a branch of
    log g reflects only MODULO 2 pi i.  At g(0) < 0 the defect is exactly 2 pi i and the
    naive identity L(-z) = conj L(conj z) FAILS, while at g(0) > 0 the defect is 0.

(3) edgeProfileFn_reflective_of_periodic.  With the 2 pi i defect present, the profile
    Phi_n = A e^{-n Lg} is still reflective, because exp(-n * 2 pi i c) = 1 for integer c
    and natural n.  Checked directly against the naive route, which fails.

This is the difference between an instantiation that works and one that looks like it
should: `EdgeUniform.edgeProfileFn_reflective` asks for the on-the-nose reflection, and the
paper's Theta_* = pi case does not supply it.

Arbitrary precision (mpmath).  Every claim is an assert.
"""

import mpmath as mp

mp.mp.dps = 30
J = mp.mpc(0, 1)
TWOPII = 2 * mp.pi * J


def conj(w):
    return mp.conj(w)


# Reflective test data: coefficients real in even degree, imaginary in odd (the rule the
# previous round established).  gsign scales the value at 0, so both Theta_* cases appear.
def make_g(gsign, alpha, beta):
    return lambda z: gsign * mp.exp(J * alpha * z + beta * z ** 2)


CASES = [
    (mp.mpf("1.7"), mp.mpf("0.9"), mp.mpf("-0.6")),      # g(0) > 0   (Theta_* = 0)
    (mp.mpf("-1.3"), mp.mpf("-1.4"), mp.mpf("2.3")),     # g(0) < 0   (Theta_* = pi)
]

for gsign, alpha, beta in CASES:
    g = make_g(gsign, alpha, beta)

    # --- the data really is reflective -----------------------------------
    for z in [mp.mpc("0.21", "-0.07"), mp.mpf("0.13"), mp.mpc("-0.05", "0.11")]:
        assert abs(g(-z) - conj(g(conj(z)))) < mp.mpf(10) ** (-24), ("g reflective", z)
    assert abs(mp.im(g(0))) < mp.mpf(10) ** (-25), "g(0) not real"

    # --- (1) the branch ---------------------------------------------------
    L = lambda z: mp.log(g(0)) + mp.log(g(z) / g(0))
    for z in [mp.mpf(0), mp.mpc("0.09", "0.04"), mp.mpf("-0.06")]:
        assert abs(mp.exp(L(z)) - g(z)) < mp.mpf(10) ** (-22), ("exp L = g", z)
    assert abs(L(0) - mp.log(g(0))) < mp.mpf(10) ** (-25)
    dL = mp.diff(L, 0)
    assert abs(dL - mp.diff(g, 0) / g(0)) < mp.mpf(10) ** (-20), ("L'(0)", dL)

    # --- (2) the reflection algebra ---------------------------------------
    h = lambda z: mp.mpf("0.8") * mp.exp(J * mp.mpf("0.3") * z)
    for z in [mp.mpc("0.1", "0.05"), mp.mpf("0.2")]:
        prod = lambda w: g(w) * h(w)
        quot = lambda w: g(w) / h(w)
        assert abs(prod(-z) - conj(prod(conj(z)))) < mp.mpf(10) ** (-22), ("mul", z)
        assert abs(quot(-z) - conj(quot(conj(z)))) < mp.mpf(10) ** (-22), ("div", z)

    # --- the branch reflects modulo 2 pi i, and the defect is sharp -------
    defects = []
    for z in [mp.mpc("0.11", "0.03"), mp.mpf("0.07"), mp.mpc("-0.04", "0.09")]:
        d = L(-z) - conj(L(conj(z)))
        c = d / TWOPII
        assert abs(c - mp.nint(mp.re(c))) < mp.mpf(10) ** (-20), ("defect not in 2 pi i Z", d)
        defects.append(int(mp.nint(mp.re(c))))
    if mp.re(g(0)) > 0:
        assert set(defects) == {0}, ("positive g(0) should reflect on the nose", defects)
    else:
        assert 0 not in defects, ("negative g(0) must NOT reflect on the nose", defects)
        assert set(defects) <= {1, -1}, ("defect should be one full turn", defects)

    # --- (3) the profile is reflective anyway ------------------------------
    A = lambda z: mp.mpf("1.9") * mp.exp(J * mp.mpf("0.5") * z)
    for z in [mp.mpc("0.11", "0.03"), mp.mpf("0.07")]:
        assert abs(A(-z) - conj(A(conj(z)))) < mp.mpf(10) ** (-22), ("A reflective", z)
    for n in [1, 4, 37]:
        Phi = lambda w, n=n: A(w) * mp.exp(-n * L(w))
        for z in [mp.mpc("0.11", "0.03"), mp.mpf("0.07")]:
            assert abs(Phi(-z) - conj(Phi(conj(z)))) < mp.mpf(10) ** (-18), \
                ("profile reflective", n, z)

    sign = "positive" if mp.re(g(0)) > 0 else "negative"
    print(f"g(0) {sign} ({float(mp.re(g(0)))}): branch OK, L'(0) OK, "
          f"log defect {sorted(set(defects))} x 2 pi i, profile reflective for all n")

print("(1) exists_analyticAt_log: exp L = g, L(0), L'(0) = g'(0)/g(0) -- OK")
print("(2) reflection algebra, and the log defect is exactly 2 pi i Z, nonzero at g(0)<0 -- OK")
print("(3) edgeProfileFn_reflective_of_periodic: profile reflective despite the defect -- OK")
print("ALL PASS")
