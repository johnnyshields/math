"""Minimum modulus off the zeros, and the growth that makes it conclusive (thm:ML-spectrum).

Equation \\ref{eq:Phi-product} is Hadamard's genus-zero factorization of Phi_m.  The formal
proof reduces it to the constancy of the entire quotient Phi_m / prod(1 - lambda/w_j), and
constancy needs a LOWER bound for the product together with the order bound for Phi_m, the two
sides combining into a bound exp(Lambda(R)) on circles of radius R with Lambda(R) = o(R).

The general theory gets the lower bound from the minimum-modulus theorem via Cartan's lemma.
For zeros on a ray it is elementary, and this script pins the arithmetic of the elementary
route.  Every claim below is asserted, not printed.

(1) The linear minorant of the logarithm, log(1 - x) >= -2x on [0, 1/2].

(2) The three-band factor bounds.  With w > 0 and |lambda| = R:
        w <= R/2      =>  |1 - lambda/w| >= 1
        w >= 2R       =>  |1 - lambda/w| >= 1 - R/w
        otherwise     =>  |1 - lambda/w| >= dist(lambda, w)/w
    and the piecewise minorant logFactorMinorant assembled from them really is a minorant.

(3) The assembled bound log|P(lambda)| >= -(2R * T(R)) - |B| * log(2R), where T(R) is the FAR
    TAIL sum over w_j >= 2R and B is the middle band.  Checked against the exact product for
    m = 2, where Phi_2(lambda) = sin(sqrt lambda)/sqrt lambda and w_j = pi^2 (j+1)^2.

(4) The far tail is charged correctly.  T(R) <= j1/(2R) + (c^m)^{-1} (j1-1)^{-1} for every
    split point j1 >= 2, resting on sum_{k} (k+n)^{-2} <= (n-1)^{-1}.  Taking j1 ~ sqrt(R)
    gives O(R^{-1/2}), so the far band costs O(R^{1/2}).  The WHOLE reciprocal sum would only
    have given O(R), which is why the sharpening is load-bearing rather than cosmetic.

(5) The middle band is short: every j with R/2 < w_j < 2R has j < ceil((2R)^{1/m}/c).

(6) The pigeonhole of RadiusSelection: with n = max(ceil(1/c), ceil((T+4)/c^2), 1) and
    S = T + 3n + 1, the count ceil(S^{1/m}/c) is at most n, so among the n+1 candidates
    T, T+3, ..., T+3n one is at distance at least 1 from every zero.

(7) Lambda(R)/R -> 0, decreasing past the transient, for m = 2..6.

(8) log x <= 8 x^{1/8} for x >= 0, the step that moves the middle band's logarithm into an
    exponent below one.

mpmath at 40 digits throughout; float64 masks the tail comparisons at the radii used here.
"""

import mpmath as mp

mp.mp.dps = 40


# ----------------------------------------------------------------------------------
# The model: m = 2, where Phi_2 and its canonical product are both in closed form.
# ----------------------------------------------------------------------------------

def zeros_m2(j):
    """The (j+1)-th zero of Phi_2(lambda) = sin(sqrt lambda)/sqrt lambda."""
    return mp.pi ** 2 * (j + 1) ** 2


def phi2(lam):
    """Phi_2(lambda) = sin(sqrt lambda)/sqrt lambda, entire in lambda."""
    s = mp.sqrt(mp.mpc(lam))
    if abs(s) < mp.mpf("1e-30"):
        return mp.mpf(1)
    return mp.sin(s) / s


# For m = 2 the growth constant is c = pi: (pi*j)^2 <= pi^2 (j+1)^2 = w_j.
C_M2 = mp.pi
M_M2 = 2


# ----------------------------------------------------------------------------------
# (1) The linear minorant of the logarithm.
# ----------------------------------------------------------------------------------

def check_log_minorant():
    for i in range(0, 501):
        x = mp.mpf(i) / 1000  # 0 .. 1/2
        assert mp.log(1 - x) >= -(2 * x) - mp.mpf("1e-30"), (x, mp.log(1 - x))
    # and it is genuinely tight only at 0
    assert mp.log(1 - mp.mpf("0.5")) < -(2 * mp.mpf("0.5")) + mp.mpf("0.31")


# ----------------------------------------------------------------------------------
# (2) The three bands, and the piecewise minorant.
# ----------------------------------------------------------------------------------

def log_factor_minorant(w, R, eta):
    """The Lean `logFactorMinorant`."""
    if w <= R / 2:
        return mp.mpf(0)
    if 2 * R <= w:
        return -(2 * R / w)
    return mp.log(eta / (2 * R))


def check_bands(radii, n_angles=24):
    eta = mp.mpf(1)
    for R in radii:
        R = mp.mpf(R)
        for a in range(n_angles):
            theta = 2 * mp.pi * a / n_angles
            lam = R * mp.exp(1j * theta)
            for j in range(0, 400):
                w = zeros_m2(j)
                d = abs(lam - w)
                if d < eta:
                    continue  # the eta-discs are excluded by hypothesis
                factor = abs(1 - lam / w)
                # band A
                if w <= R / 2:
                    assert factor >= 1 - mp.mpf("1e-30"), (R, j, factor)
                # band B
                if 2 * R <= w:
                    assert factor >= 1 - R / w - mp.mpf("1e-30"), (R, j, factor)
                # band C
                assert factor >= d / w - mp.mpf("1e-30"), (R, j, factor)
                # the assembled minorant
                assert log_factor_minorant(w, R, eta) <= mp.log(factor) + mp.mpf("1e-25"), (
                    R, j, w, factor)


# ----------------------------------------------------------------------------------
# (3) The assembled lower bound for the product.
# ----------------------------------------------------------------------------------

def far_tail(R):
    """T(R) = sum over w_j >= 2R of 1/w_j, for the m = 2 zeros (in closed form).

    w_j = pi^2 (j+1)^2 >= 2R exactly when j+1 >= sqrt(2R)/pi, so the tail is the Hurwitz
    zeta value zeta(2, k0)/pi^2 -- no truncation enters.
    """
    k0 = max(int(mp.ceil(mp.sqrt(2 * mp.mpf(R)) / mp.pi)), 1)
    return mp.zeta(2, k0) / mp.pi ** 2


def band_card(R, m=M_M2, c=C_M2):
    return int(mp.ceil((2 * mp.mpf(R)) ** (mp.mpf(1) / m) / c))


def check_product_lower_bound(radii, n_angles=16):
    for R in radii:
        R = mp.mpf(R)
        T = far_tail(R)
        K = band_card(R)
        rhs = -(2 * R * T) - K * mp.log(2 * R)
        for a in range(n_angles):
            theta = 2 * mp.pi * a / n_angles
            lam = R * mp.exp(1j * theta)
            if min(abs(lam - zeros_m2(j)) for j in range(0, 400)) < 1:
                continue
            lhs = mp.log(abs(phi2(lam)))
            assert lhs >= rhs - mp.mpf("1e-20"), (R, theta, lhs, rhs)


def check_order_bound(radii, n_angles=16):
    """||Phi_m(lambda)|| <= (m-1)! exp(||lambda||^{1/m}), the upper half of Lambda."""
    for R in radii:
        R = mp.mpf(R)
        for a in range(n_angles):
            lam = R * mp.exp(2j * mp.pi * a / n_angles)
            assert abs(phi2(lam)) <= mp.exp(R ** (mp.mpf(1) / 2)) + mp.mpf("1e-20"), (R, a)


# ----------------------------------------------------------------------------------
# (4) The far tail, charged against a split point.
# ----------------------------------------------------------------------------------

def check_tsum_inv_sq_shift():
    for n in range(2, 60):
        lhs = mp.nsum(lambda k: 1 / (mp.mpf(k) + n) ** 2, [0, mp.inf])
        assert lhs <= mp.mpf(1) / (n - 1) + mp.mpf("1e-25"), (n, lhs)


def check_far_tail_split(radii):
    m, c = M_M2, C_M2
    for R in radii:
        R = mp.mpf(R)
        T = far_tail(R)
        for j1 in [2, 5, 20, int(mp.sqrt(R)) + 2]:
            if j1 < 2:
                continue
            bound = mp.mpf(j1) / (2 * R) + (c ** m) ** -1 / mp.mpf(j1 - 1)
            assert T <= bound + mp.mpf("1e-25"), (R, j1, T, bound)
        # the sharpening is load-bearing: the split at sqrt(R) beats the whole sum
        j1 = int(mp.sqrt(R)) + 2
        sharp = 2 * R * (mp.mpf(j1) / (2 * R) + (c ** m) ** -1 / mp.mpf(j1 - 1))
        whole = 2 * R * (mp.zeta(2) / mp.pi ** 2)
        if R >= 100:
            assert sharp < whole / 2, (R, sharp, whole)


# ----------------------------------------------------------------------------------
# (5) The middle band is short.
# ----------------------------------------------------------------------------------

def check_band_short(radii):
    for R in radii:
        R = mp.mpf(R)
        K = band_card(R)
        for j in range(0, 400):
            w = zeros_m2(j)
            if w <= R / 2 or 2 * R <= w:
                continue
            assert j < K, (R, j, K)


# ----------------------------------------------------------------------------------
# (6) The pigeonhole of RadiusSelection.
# ----------------------------------------------------------------------------------

def check_pigeonhole(thresholds):
    m, c = M_M2, C_M2
    for T in thresholds:
        T = mp.mpf(T)
        n = max(int(mp.ceil(1 / c)), int(mp.ceil((T + 4) / c ** 2)), 1)
        S = T + 3 * n + 1
        M = int(mp.ceil(S ** (mp.mpf(1) / m) / c))
        assert M <= n, (T, n, M, S)
        # and a free candidate really exists among T, T+3, ..., T+3n
        free = []
        for i in range(0, n + 1):
            R = T + 3 * i
            if all(abs(R - zeros_m2(j)) >= 1 for j in range(0, 4000)):
                free.append(R)
        assert free, (T, n)


# ----------------------------------------------------------------------------------
# (7) The growth condition Lambda(R)/R -> 0.
# ----------------------------------------------------------------------------------

def log_max(R, m, c, tail):
    R = mp.mpf(R)
    return (mp.log(mp.factorial(m - 1))
            + R ** (mp.mpf(1) / m)
            + 2 * R * tail
            + mp.ceil((2 * R) ** (mp.mpf(1) / m) / c) * mp.log(2 * R))


def check_growth_condition():
    # m = 2 with the true tail
    radii = [10 ** k for k in range(2, 10)]
    vals = [log_max(R, M_M2, C_M2, far_tail(R)) / mp.mpf(R) for R in radii]
    for a, b in zip(vals, vals[1:]):
        assert b < a, (a, b)
    assert vals[-1] < mp.mpf("1e-3"), vals[-1]
    # m = 2..6 with the tail majorized at the split point j1 ~ sqrt(R)
    for m in range(2, 7):
        c = mp.mpf(1)
        prev = None
        for k in range(3, 10):
            R = mp.mpf(10) ** k
            j1 = int(mp.sqrt(R)) + 2
            tail = mp.mpf(j1) / (2 * R) + (c ** m) ** -1 / mp.mpf(j1 - 1)
            v = log_max(R, m, c, tail) / R
            if prev is not None:
                assert v < prev, (m, k, prev, v)
            prev = v
        assert prev < mp.mpf("1e-2"), (m, prev)


# ----------------------------------------------------------------------------------
# (8) log x <= 8 x^{1/8}.
# ----------------------------------------------------------------------------------

def check_log_rpow():
    for k in range(0, 200):
        x = mp.mpf(10) ** (mp.mpf(k) / 10)
        assert mp.log(x) <= 8 * x ** (mp.mpf(1) / 8) + mp.mpf("1e-25"), (x,)
    for i in range(1, 1000):
        x = mp.mpf(i) / 1000
        assert mp.log(x) <= 8 * x ** (mp.mpf(1) / 8), (x,)


def main():
    radii = [mp.mpf(r) for r in [3, 7, 12, 30, 55, 130, 400, 1100]]
    check_log_minorant()
    check_log_rpow()
    check_bands(radii)
    check_order_bound(radii)
    check_product_lower_bound(radii)
    check_tsum_inv_sq_shift()
    check_far_tail_split(radii + [mp.mpf(10) ** 4, mp.mpf(10) ** 5])
    check_band_short(radii)
    check_pigeonhole([0, 1, 5, 20, 100, 500])
    check_growth_condition()
    print("check_ml_hadamard_bounds: PASS")


if __name__ == "__main__":
    main()
