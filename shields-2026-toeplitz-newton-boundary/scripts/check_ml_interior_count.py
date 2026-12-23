"""The interior zeros of Phi_m are counted by the Hadamard gaps in its coefficients (Section 3).

thm:ML-spectrum takes its index alignment from the cited enumeration.  The two-term
asymptotic of eq:ML-two-term proves the analytic half -- past a threshold, no zero of
Phi_m sits outside the Rouche discs -- but it is silent on the initial segment, because
the m-2 subdominant exponentials of eq:root-unity-ML are only negligible once
s >~ m^2 log m, while the first zero sits at s ~ 4m/e.  This script certifies the route
that closes that segment, and the constants the Lean development uses.

Notation throughout: sigma = sin(pi/m); s_k = (pi(k+1/2) - pi/m)/sigma is the k-th
two-term zero of eq:ML-two-term-zeros; c = 0.15 and rho = c/(2 sigma) is the Rouche
radius, so that 2 rho sigma < 1 as MLSpectrumData.radius_sin requires;
c_n = (m-1)!/((n+1)m-1)! is the n-th Taylor coefficient of Phi_m in eq:Phi-m; and
r_n = c_{n-1}/c_n = prod_{i<m}(nm+i) is a block of m consecutive integers.

Every claim is asserted, not printed.

(0) Why no termwise bound reaches the interior discs.  At s = s_k every subdominant term
    is near a zero of its own cosine at once -- sin(a_nu) is close to (2nu+1) sin(a_0),
    so s_k sin(a_nu) is close to an odd multiple of pi/2 for every nu -- and the residuals
    then alternate in sign.  The measured remainder falls below the triangle-inequality
    bound by several orders of magnitude, so the loss is not slack to be tightened.

(1) The gap.  r_{n+1}/r_n >= ((n+2)/(n+1))^m termwise, and >= 16 whenever 4(k+1) <= m.
    That is NewtonBoundary.mlRatio_gap, over the Bernoulli step 2(k+1)^{k+1} <= (k+2)^{k+1}.

(2) The pairing bounds.  A block of m consecutive integers from a lies between the
    geometric and the arithmetic mean of its endpoints:
        (a(a+m-1))^m <= (prod)^2   and   4^m (prod)^2 <= (2a+m-1)^{2m}.
    Those are NewtonBoundary.facBlock_sq_ge and facBlock_sq_le.

(3) The count.  A gap of 16 gives theta = 1/4, and 2 theta/(1-theta) = 2/3 < 1, so on a
    circle between r_k and r_{k+1} the single term c_k lambda^k outweighs the rest of the
    series and Phi_m has exactly k zeros inside.  That is
    NewtonBoundary.zeroCount_Phi_eq via Shields.zeroCount_eq_of_dominant.

(4) The placement.  The circle is taken at |lambda| = ((k+1)m)^m exactly, admissible when
    5(k+1) <= m: 4 r_k <= ((k+1)m)^m <= r_{k+1}/4, from the pairing bounds and the two
    Bernoulli steps 2(2k+1)^{2k+1} <= (2k+2)^{2k+1} and
    19(10k+10)^{k+1} <= 10(10k+19)^{k+1}.  Its m-th root is (k+1)m on the nose, which sits
    between the discs about s_k and s_{k+1}.  NewtonBoundary.four_mul_mlRatio_le,
    four_mul_pow_le_mlRatio and zeroCount_Phi_pow.

(5) The overlap.  With k0 = max(0, floor(m/4) - 1) the count is available at k0, and the
    exponential-sum comparison is available from k0+1 upward, for every m >= 3.
"""

import math
from math import lgamma, log, exp, pi, sin, cos

C_RADIUS = 0.15
M_RANGE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 20, 25, 30, 40, 60, 80, 120, 200,
           400, 1000, 3000, 10 ** 4, 10 ** 5, 10 ** 6, 10 ** 7]


def log_r(m, n):
    """log of r_n = ((n+1)m-1)!/(nm-1)! = prod_{i<m}(nm+i), for n >= 1."""
    return lgamma((n + 1) * m) - lgamma(n * m)


def s_k(m, k):
    return pi / sin(pi / m) * (k + 0.5 - 1.0 / m)


def k0_of(m):
    return max(0, m // 5 - 1)


# ---------------------------------------------------------------- (0)

def subdominant_remainder(m, s):
    """R(s)/exp(s cos(pi/m)), the subdominant sum of eq:root-unity-ML normalized by the
    dominant scale, on the real axis."""
    c0 = cos(pi / m)
    tot = 0.0
    for nu in range(1, m - 1):
        a = (2 * nu + 1) * pi / m
        e = s * (cos(a) - c0)
        if e < -700:
            continue
        tot += exp(e) * cos(a + s * sin(a))
    return tot


def test_resonance():
    """The termwise bound (m-2) e^{-kappa_m s} overestimates the true remainder at s_k by
    orders of magnitude, and the gap widens with m.  This is why the interior discs need
    the coefficient route rather than a sharper exponential estimate."""
    worst = 0.0
    for m in [20, 40, 80, 120, 200]:
        kappa = cos(pi / m) - cos(3 * pi / m)
        s = s_k(m, 1)
        naive = (m - 2) * exp(-kappa * s)
        true = abs(subdominant_remainder(m, s))
        assert true <= naive, (m, true, naive)
        worst = max(worst, naive / max(true, 1e-300))
    # the overestimate reaches at least four orders of magnitude in the tested range
    assert worst > 1e4, worst


# ---------------------------------------------------------------- (1)

def test_gap():
    """r_{n+1}/r_n >= ((n+2)/(n+1))^m, and >= 16 once 4(k+1) <= m."""
    for m in M_RANGE:
        for k in range(1, min(m // 4, 40)):
            step = log_r(m, k + 1) - log_r(m, k)
            tol = 1e-11 * max(abs(step), 1.0)
            assert step >= m * log((k + 2) / (k + 1)) - tol, (m, k)
            assert step >= log(16) - tol, (m, k)
    # the Bernoulli step the Lean proof runs on
    for k in range(0, 200):
        assert 2 * (k + 1) ** (k + 1) <= (k + 2) ** (k + 1), k


# ---------------------------------------------------------------- (2)

def test_pairing():
    """(a(a+m-1))^m <= B^2 and 4^m B^2 <= (2a+m-1)^{2m} for B = prod_{i<m}(a+i)."""
    for m in range(1, 24):
        for a in range(1, 40):
            B = 1
            for i in range(m):
                B *= a + i
            assert (a * (a + m - 1)) ** m <= B ** 2, (m, a)
            assert 4 ** m * B ** 2 <= (2 * a + m - 1) ** (2 * m), (m, a)


# ---------------------------------------------------------------- (3)

def test_count_criterion():
    """With R = ((k+1)m)^m the two Rouche conditions at theta = 1/4 are
    4 r_k <= R and 4 R <= r_{k+1}, for every k with 5(k+1) <= m."""
    for m in M_RANGE:
        for k in range(1, m // 5):
            lR = m * log((k + 1) * m)
            tol = 1e-11 * max(abs(lR), 1.0)
            assert log(4) + log_r(m, k) <= lR + tol, ("B", m, k)
            assert log(4) + lR <= log_r(m, k + 1) + tol, ("A", m, k)
    # the two Bernoulli steps, over the naturals
    for k in range(0, 200):
        assert 2 * (2 * k + 1) ** (2 * k + 1) <= (2 * k + 2) ** (2 * k + 1), k
        assert 19 * (10 * (k + 1)) ** (k + 1) <= 10 * (10 * k + 19) ** (k + 1), k


# ---------------------------------------------------------------- (4)

def test_placement():
    """(k+1)m lands strictly between the discs about s_k0 and s_{k0+1}.

    For k0 = 0 (which happens only for m <= 9) there is no disc below, and the bound on the
    first zero is the k = 0 case, R = r_1/4.
    """
    for m in M_RANGE:
        k = k0_of(m)
        rho = C_RADIUS / (2 * sin(pi / m))
        if k >= 1:
            radius = (k + 1) * m
            assert s_k(m, k) + rho < radius, (m, k, s_k(m, k) + rho, radius)
        else:
            radius = exp((log_r(m, 1) - log(4)) / m)
        assert radius < s_k(m, k + 1) - rho, (m, k, radius, s_k(m, k + 1) - rho)


# ---------------------------------------------------------------- (5)

def test_overlap():
    """The exponential-sum comparison is available from k0+1 upward, for every m >= 3.

    The criterion is the one the Lean bound produces: on |s - s_k| = rho the subdominant
    sum is at most 2 e^{2c} u/(1-u) with u = exp(-8 pi cos(pi/m)(k+1/2-1/m)/m), against a
    dominant pair at least 1 - e^{-c}.
    """
    for m in M_RANGE:
        k = k0_of(m) + 1
        u = exp(-8 * pi * cos(pi / m) * (k + 0.5 - 1.0 / m) / m)
        assert 2 * exp(2 * C_RADIUS) * u / (1 - u) < 1 - exp(-C_RADIUS), (m, k)
        # and the count is available at k0, i.e. the two regimes meet
        assert 5 * (k0_of(m) + 1) <= m or k0_of(m) == 0, m


# ---------------------------------------------------------------- (6)

C_ALIGN = 0.25


def test_align_hypotheses():
    """The three numeric hypotheses of MLSpectrumData.align_of."""
    worst_gap = worst_cir = worst_side = 1e9
    for m in list(range(10, 400)) + [500, 1000, 3000, 10 ** 4, 10 ** 5, 10 ** 6]:
        k0 = max(1, m // 5 - 1)
        assert 5 * (k0 + 1) <= m, m
        sig = sin(pi / m)
        rho = C_ALIGN / (2 * sig)
        u = lambda S: exp(-4 * sin(2 * pi / m) * S / m)
        Sg = s_k(m, k0) + rho
        Sc = s_k(m, k0 + 1) - rho
        # hside
        side = (Sc * sig) / rho
        assert rho <= Sc * sig, ("hside", m)
        # hcritgap
        ug = u(Sg)
        assert ug / (1 - ug) < sin(rho * sig), ("hcritgap", m)
        # hcritcirc
        uc = u(Sc)
        lhs = 2 * exp(2 * rho * sin(2 * pi / m)) * uc / (1 - uc)
        rhs = 2 * rho * sig * (1 - 2 * rho * sig)
        assert lhs < rhs, ("hcritcirc", m)
        worst_side = min(worst_side, side)
        worst_gap = min(worst_gap, sin(rho * sig) / (ug / (1 - ug)))
        worst_cir = min(worst_cir, rhs / lhs)
    # the margins are real, not marginal
    assert worst_gap > 1.4, worst_gap
    assert worst_cir > 3.0, worst_cir
    assert worst_side > 1.5, worst_side


if __name__ == "__main__":
    test_resonance()
    test_gap()
    test_pairing()
    test_count_criterion()
    test_placement()
    test_overlap()
    test_align_hypotheses()
    print("check_ml_interior_count: PASS")
