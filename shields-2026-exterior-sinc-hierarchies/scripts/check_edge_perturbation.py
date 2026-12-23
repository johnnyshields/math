#!/usr/bin/env python3
r"""Section 5 (\label{sec:edge}) / Section 7 (\label{sec:sinc-hierarchy}): the
Cauchy-estimate perturbation of eq:weighted-sinc.

Checks the two statements ExtSinc/EdgePerturbation proves, independently of the Lean
proofs and in the same coordinates:

1. `oddQuot_ratio_eq`.  For Phi(w) = A e^{-c w} (1 + eps(w)), the weighted symmetrized
   divided difference of lem:weighted-divdiff satisfies

       Q(w)/Q(0) = (p_c/p) * (sinhc(cw) - delta/(2cw)) / (1 + eps(0) - eps'(0)/c),
       delta = e^{-cw} eps(w) - e^{cw} eps(-w),

   with Q(w) = -(Phi(w) - Phi(-w))/(2 kappa p w) and Q(0) = -Phi'(0)/(kappa p_c).
   Verified at high precision against the definition, for several perturbations,
   including ones with eps'(0) != 0 and complex A.

2. `tendsto_perturbedEdgeRatio`.  Along the edge scaling p = p_c - lam/n^2 at height
   w_n = i y_n, y_n = sqrt(lam/(kappa p_c (p_c - lam/n^2)))/n, the ratio converges to
   Real.sinc(pi sqrt(lam/C)) with C = pi^2 kappa p_c^2 tau^2, for every eps_n analytic
   on |w| <= R/n and bounded by K/n there.  Checked for eps_n(w) = w (the Lean
   non-vacuity instance, eps_n'(0) = 1), eps_n(w) = w^2 n, and eps_n(w) = (1/n) sin(w),
   at several lam including one straddling a zero of the profile.

   The observed error decays like 1/n, which is the rate the theorem's hypotheses
   give; a control with eps_n = O(1) rather than O(1/n) is included, and its ratio
   does NOT converge to the profile -- so the O(1/n) hypothesis is load-bearing and
   not decoration.

Run:  python3 check_edge_perturbation.py
"""

from mpmath import mp, mpf, mpc, cos, exp, sin, sinh, sqrt, pi, fabs, diff

mp.dps = 40


def sinhc(z):
    """sinh z / z, with the removable value 1 at the origin."""
    return mpc(1) if z == 0 else sinh(z) / z


def real_sinc(x):
    """Mathlib's Real.sinc: sin x / x, with the removable value 1 at the origin."""
    return mpf(1) if x == 0 else sin(x) / x


def odd_quot(kappa, p, Phi, w):
    """Q(w) = -(Phi(w) - Phi(-w))/(2 kappa p w), with the removable value at w = 0."""
    if w == 0:
        return -(1 / (kappa * p)) * diff(Phi, mpc(0))
    return -(1 / (2 * kappa * p)) * ((Phi(w) - Phi(-w)) / w)


def perturbed(A, c, eps):
    return lambda w: A * exp(-(c * w)) * (1 + eps(w))


def edge_height(pc, kappa, lam, n):
    """The chart height at which the parameter is p_c - lam/n^2."""
    if n == 0:
        return mpf(0)
    inner = lam / (kappa * pc * (pc - lam / mpf(n) ** 2))
    return sqrt(inner) / n if inner > 0 else mpf(0)


# ------------------------------------------------ 1. the closed-form ratio


def check_ratio_identity():
    kappa = mpf("0.7")
    for A in (mpf(1), mpf("-2.5"), mpc("0.3", "1.7")):
        for c in (mpf(3), mpc("4.5", "-0.25")):
            for p, pc in ((mpf("0.4"), mpf("0.5")), (mpf("0.55"), mpf("0.5"))):
                for eps in (
                    lambda w: w,                       # eps'(0) = 1
                    lambda w: mpf("0.3") * w ** 2,     # eps(0) = eps'(0) = 0
                    lambda w: mpf("0.1") + w / 3,      # eps(0) != 0
                    lambda w: mpf("0.2") * sin(w),     # transcendental
                ):
                    Phi = perturbed(A, c, eps)
                    e0 = eps(mpc(0))
                    ep0 = diff(eps, mpc(0))
                    for w in (mpf("0.11"), mpc(0, "0.23"), mpc("0.05", "-0.17")):
                        lhs = odd_quot(kappa, p, Phi, w) / odd_quot(kappa, pc, Phi, 0)
                        delta = exp(-(c * w)) * eps(w) - exp(c * w) * eps(-w)
                        rhs = (pc / p) * (
                            (sinhc(c * w) - delta / (2 * (c * w)))
                            / (1 + e0 - ep0 / c)
                        )
                        assert fabs(lhs - rhs) < mpf("1e-30"), (A, c, p, w, lhs, rhs)


# ------------------------------------------------------- 2. the limit


def edge_ratio(pc, tau, kappa, alpha, lam, eps_n, A, n):
    """The ratio the theorem takes the limit of, at index n."""
    c = (mpf(n) + alpha) / tau
    y = edge_height(pc, kappa, lam, n)
    w = mpc(0, y)
    p = pc - lam / mpf(n) ** 2
    Phi = perturbed(A, c, lambda z: eps_n(z, n))
    return odd_quot(kappa, p, Phi, w) / odd_quot(kappa, pc, Phi, 0)


def profile(pc, tau, kappa, lam):
    """Real.sinc(edgeArg (scaleConst pc tau (2 kappa)) lam) = sinc(pi sqrt(lam/C))."""
    C = pi ** 2 * kappa * pc ** 2 * tau ** 2
    return real_sinc(pi * sqrt(lam / C))


def check_limit():
    pc, tau, kappa, alpha = mpf("0.5"), mpf("1.3"), mpf("0.9"), mpf("0.4")
    A = mpc("0.7", "-1.1")
    perturbations = {
        "eps_n(w) = w": lambda w, n: w,
        "eps_n(w) = n w^2": lambda w, n: n * w ** 2,
        "eps_n(w) = sin(w)/n": lambda w, n: sin(w) / n,
    }
    # one lam below the first zero of the profile, one above it
    C = pi ** 2 * kappa * pc ** 2 * tau ** 2
    for lam in (mpf("0.3") * C, mpf("1.7") * C, mpf("4.6") * C):
        target = profile(pc, tau, kappa, lam)
        for name, eps_n in perturbations.items():
            errs = []
            for n in (200, 400, 800, 1600):
                r = edge_ratio(pc, tau, kappa, alpha, lam, eps_n, A, n)
                assert fabs(r.imag) < mpf("1e-20"), (name, lam, n, r)
                errs.append(fabs(r.real - target))
            # the error decays, and at least as fast as ~1/n between the extremes
            assert errs[-1] < errs[0], (name, lam, errs)
            ratio = errs[0] / errs[-1] if errs[-1] > 0 else mpf("inf")
            assert ratio > 4, ("decay too slow", name, lam, errs, ratio)
            assert errs[-1] < mpf("0.02"), (name, lam, errs)


def check_hypothesis_is_load_bearing():
    """An eps_n of size O(1) rather than O(1/n) breaks the conclusion.

    Take eps_n(w) = (c_n/2) w, so that |eps_n| on |w| <= R/n is O(1) and not
    O(1/n).  Then eps_n(0) = 0 but eps_n'(0)/c_n = 1/2 rather than o(1), and the
    defect delta_n/(2 c_n w_n) = (1/2) cosh(c_n w_n) tends to (1/2) cos(L) rather
    than 0.  The ratio still converges -- to

        (sinc L - (1/2) cos L) / (1 - 1/2) = 2 sinc L - cos L,

    which the closed form predicts exactly, and which is not the profile."""
    pc, tau, kappa, alpha = mpf("0.5"), mpf("1.3"), mpf("0.9"), mpf("0.4")
    A = mpf(1)
    C = pi ** 2 * kappa * pc ** 2 * tau ** 2
    lam = mpf("1.7") * C
    L = pi * sqrt(lam / C)
    target = profile(pc, tau, kappa, lam)
    spoiled = 2 * real_sinc(L) - cos(L)
    eps_n = lambda w, n: ((mpf(n) + alpha) / tau) * w / 2
    vals = [edge_ratio(pc, tau, kappa, alpha, lam, eps_n, A, n).real
            for n in (800, 1600, 3200)]
    # it converges, to the value the closed form predicts, and not to the profile
    assert fabs(vals[-1] - spoiled) < mpf("0.01"), (vals, spoiled)
    assert fabs(vals[-1] - target) > mpf("0.1"), (vals, target)


if __name__ == "__main__":
    check_ratio_identity()
    print("oddQuot_ratio_eq: the closed-form ratio, at 40 digits: OK")
    check_limit()
    print("tendsto_perturbedEdgeRatio: convergence to the profile at rate 1/n: OK")
    check_hypothesis_is_load_bearing()
    print("the O(1/n) hypothesis is load-bearing: an O(1) perturbation misses the profile: OK")
    print("ALL PASS")
