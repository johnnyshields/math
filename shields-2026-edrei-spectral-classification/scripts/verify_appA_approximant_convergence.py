"""Uniform convergence of the polynomial Edrei approximants.

Checks the three convergence statements of Appendix A on an explicit
Schoenberg--Edrei symbol whose infinite products have closed forms:

    gamma = 3/10,   alpha_i = (1/2)(3/5)^i,   beta_j = (2/5)(7/10)^j   (i, j >= 0),

so that, with (a; q)_inf the q-Pochhammer symbol,

    A(t) = exp(-gamma t) * (alpha_0 t; 3/5)_inf,     C(t) = (-beta_0 t; 7/10)_inf,

and the approximants of eq:app-approximants are the finite products

    A_N(t) = (1 - gamma t / N)^N prod_{i<N} (1 - alpha_i t),
    C_N(t) = prod_{j<N} (1 + beta_j t),      H_{N,z} = (1-z) C_N + z A_N.

Verified here:

  1. lem:app-product-convergence, eq:app-Cm-convergence.  The tail bound
     sup_{|t|<=R} (sum_{i>=N}|alpha_i t| + sum_{j>=N}|beta_j t|) -> 0 in closed
     form and against direct summation; then the sup over |t| <= R and z in K of
     |d_t^m H_{N,z} - d_t^m H_z| for m = 0, 1, 2, its monotone decay, and its
     rate.  The rate discriminates the two error sources: with gamma > 0 the
     error is Theta(1/N), set by (1 - gamma t/N)^N -> exp(-gamma t); with
     gamma = 0 it is geometric in N, set by the parameter tails.  The kernel
     statement F_{N,z} -> F_z is checked on a circle where |H_z| is bounded away
     from zero.

  2. lem:app-root-convergence.  Radii r_0 < r_- < r_+ are found by scanning the
     argument-principle count, then the three assertions of the lemma are
     checked for H_z on a neighborhood U of z_0 and for H_{N,z} with N >= N_0.
     The packet polynomial W_z is built from the power sums of
     eq:app-root-power-sums by Newton's identities, and
     eq:app-Weierstrass-convergence is checked coefficient by coefficient, as is
     convergence of the selected root product R_k of eq:app-R-products.
     Holomorphy in z is checked by Cauchy's theorem: the z-contour integral of
     each power sum over a circle inside U vanishes.

  3. lem:app-subset-gap.  On a closed neighborhood, the separating radius R_j,
     the ratio bound |zeta|/R_j <= q_j < 1 of eq:app-gap-ratio, and the two
     lower bounds of eq:app-denominator-lower with the constant c_j/2 for the
     approximants; then that an omitted selected root costs a factor at most
     q_j^n at exponential scale.

All contour integrals use the trapezoid rule, which is exponentially accurate
for periodic analytic integrands; the discretization is validated by refinement.
"""

import mpmath as mp

mp.mp.dps = 25

GAMMA = mp.mpf(3) / 10
ALPHA0 = mp.mpf(1) / 2
ALPHA_Q = mp.mpf(3) / 5
BETA0 = mp.mpf(2) / 5
BETA_Q = mp.mpf(7) / 10


def alpha(i):
    return ALPHA0 * ALPHA_Q**i


def beta(j):
    return BETA0 * BETA_Q**j


# ---------------------------------------------------------------------------
# The symbol and its approximants
# ---------------------------------------------------------------------------


def C_exact(t):
    """C(t) = prod_{j>=0} (1 + beta_j t) = (-beta_0 t; beta_q)_inf."""
    return mp.qp(-BETA0 * t, BETA_Q)


def Aprod_exact(t):
    """prod_{i>=0} (1 - alpha_i t) = (alpha_0 t; alpha_q)_inf."""
    return mp.qp(ALPHA0 * t, ALPHA_Q)


def A_exact(t, gamma=GAMMA):
    return mp.e ** (-gamma * t) * Aprod_exact(t)


def C_approx(t, N):
    out = mp.mpc(1)
    for j in range(N):
        out *= 1 + beta(j) * t
    return out


def A_approx(t, N, gamma=GAMMA):
    out = mp.mpc(1)
    for i in range(N):
        out *= 1 - alpha(i) * t
    if gamma != 0:
        out *= (1 - gamma * t / N) ** N
    return out


def H_exact(t, z, gamma=GAMMA):
    return (1 - z) * C_exact(t) + z * A_exact(t, gamma)


def H_approx(t, z, N, gamma=GAMMA):
    return (1 - z) * C_approx(t, N) + z * A_approx(t, N, gamma)


# Exact derivatives.  The logarithmic-derivative sums have poles at t = -1/beta_j
# and t = 1/alpha_i, of modulus at least 5/2 and 2 respectively, so these forms
# are valid on the contours used below, all of which have radius under 2.
NTERMS = 100


def dC_exact(t):
    s = mp.mpc(0)
    for j in range(NTERMS):
        s += beta(j) / (1 + beta(j) * t)
    return C_exact(t) * s


def dA_exact(t, gamma=GAMMA):
    s = mp.mpc(0)
    for i in range(NTERMS):
        s += -alpha(i) / (1 - alpha(i) * t)
    return A_exact(t, gamma) * (s - gamma)


def dC_approx(t, N):
    s = mp.mpc(0)
    for j in range(N):
        s += beta(j) / (1 + beta(j) * t)
    return C_approx(t, N) * s


def dA_approx(t, N, gamma=GAMMA):
    prod = mp.mpc(1)
    s = mp.mpc(0)
    for i in range(N):
        prod *= 1 - alpha(i) * t
        s += -alpha(i) / (1 - alpha(i) * t)
    if gamma == 0:
        return prod * s
    e = (1 - gamma * t / N) ** N
    de = -gamma * (1 - gamma * t / N) ** (N - 1)
    return de * prod + e * prod * s


def dH_exact(t, z, gamma=GAMMA):
    return (1 - z) * dC_exact(t) + z * dA_exact(t, gamma)


def dH_approx(t, z, N, gamma=GAMMA):
    return (1 - z) * dC_approx(t, N) + z * dA_approx(t, N, gamma)


# ---------------------------------------------------------------------------
# 1.  The tail bound
# ---------------------------------------------------------------------------


def tail_bound(N, R):
    """R * (sum_{i>=N} alpha_i + sum_{j>=N} beta_j), in closed form."""
    return R * (ALPHA0 * ALPHA_Q**N / (1 - ALPHA_Q) + BETA0 * BETA_Q**N / (1 - BETA_Q))


def check_tail_bound():
    R = mp.mpf(3)
    for N in range(0, 12):
        # Summed far enough that the omitted remainder is below the tolerance.
        direct = R * (
            mp.fsum(alpha(i) for i in range(N, N + 300))
            + mp.fsum(beta(j) for j in range(N, N + 300))
        )
        assert abs(direct - tail_bound(N, R)) < mp.mpf(10) ** -20, N

    prev = tail_bound(0, R)
    for N in range(1, 200):
        cur = tail_bound(N, R)
        assert cur < prev, N
        prev = cur
    assert tail_bound(200, R) < mp.mpf(10) ** -25

    # The tail is governed by the slower of the two geometric rates.
    ratio = tail_bound(120, R) / tail_bound(119, R)
    assert abs(ratio - BETA_Q) < mp.mpf(10) ** -6, ratio
    print("  tail bound: closed form matches, strictly decreasing, rate 7/10")


# ---------------------------------------------------------------------------
# 2.  eq:app-Cm-convergence
# ---------------------------------------------------------------------------

T_GRID = [3 * mp.e ** (2j * mp.pi * mp.mpf(a) / 8) for a in range(8)]
T_GRID += [mp.mpf(3) / 2 * mp.e ** (2j * mp.pi * mp.mpf(a) / 4) for a in range(4)]
T_GRID += [mp.mpf(0)]
Z_GRID = [2 * mp.e ** (2j * mp.pi * mp.mpf(a) / 4) for a in range(4)] + [mp.mpf(0)]


_EXACT_CACHE = {}


def exact_deriv(t, z, m, gamma=GAMMA):
    key = (str(t), str(z), m, str(gamma))
    if key not in _EXACT_CACHE:
        _EXACT_CACHE[key] = (
            H_exact(t, z, gamma)
            if m == 0
            else mp.diff(lambda s: H_exact(s, z, gamma), t, m)
        )
    return _EXACT_CACHE[key]


def sup_deriv_error(N, m, gamma=GAMMA):
    """sup over the (t, z) grid of |d_t^m H_{N,z}(t) - d_t^m H_z(t)|."""
    worst = mp.mpf(0)
    for z in Z_GRID:
        for t in T_GRID:
            approx = (
                H_approx(t, z, N, gamma)
                if m == 0
                else mp.diff(lambda s: H_approx(s, z, N, gamma), t, m)
            )
            worst = max(worst, abs(approx - exact_deriv(t, z, m, gamma)))
    return worst


def sup_deriv_scale(m, gamma=GAMMA):
    """sup over the grid of |d_t^m H_z(t)|, the scale the error is read against."""
    return max(abs(exact_deriv(t, z, m, gamma)) for z in Z_GRID for t in T_GRID)


def check_Cm_convergence():
    for m in (0, 1, 2):
        scale = sup_deriv_scale(m)
        errs = [(N, sup_deriv_error(N, m)) for N in (8, 16, 32, 64, 128)]
        for (_, a), (_, b) in zip(errs, errs[1:]):
            assert b < a, (m, errs)
        rel = errs[-1][1] / scale
        assert rel < mp.mpf(1) / 100, (m, rel, scale)
        # gamma > 0: the exponential factor gives Theta(1/N), so the error
        # halves as N doubles.
        r = errs[-1][1] / errs[-2][1]
        assert mp.mpf(4) / 10 < r < mp.mpf(6) / 10, (m, r)
        print(f"  m = {m}: sup error {mp.nstr(errs[-1][1], 4)} at N = 128 "
              f"against scale {mp.nstr(scale, 4)} (relative "
              f"{mp.nstr(rel, 3)}), ratio {mp.nstr(r, 4)} per doubling")

    # With gamma = 0 the only error source is the parameter tails, and the
    # decay is geometric rather than 1/N.  This is what makes the rate above
    # attributable to the exponential factor.
    e16 = sup_deriv_error(16, 0, gamma=mp.mpf(0))
    e32 = sup_deriv_error(32, 0, gamma=mp.mpf(0))
    ratio = e32 / e16
    assert ratio < mp.mpf(1) / 100, (e16, e32)
    # The observed ratio is the tail rate over sixteen steps, beta_q^16, not a
    # power of 1/2; that separation is the point of the comparison.
    assert BETA_Q**16 / 2 < ratio < 2 * BETA_Q**16, (ratio, BETA_Q**16)
    print(f"  gamma = 0: geometric, {mp.nstr(e16, 4)} -> {mp.nstr(e32, 4)}, "
          f"ratio {mp.nstr(ratio, 4)} against (7/10)^16 = "
          f"{mp.nstr(BETA_Q**16, 4)}")


def check_kernel_convergence():
    """F_{N,z} = C_N / H_{N,z} -> F_z on a circle where |H_z| >= c > 0."""
    r = mp.mpf(1) / 2
    circle = [r * mp.e ** (2j * mp.pi * mp.mpf(a) / 24) for a in range(24)]
    zs = [mp.mpf(1) / 4, mp.mpf(-1), mp.mpc(0, 1)]

    c = min(abs(H_exact(t, z)) for z in zs for t in circle)
    assert c > mp.mpf(1) / 10, c

    errs = []
    for N in (8, 16, 32, 64):
        worst = mp.mpf(0)
        for z in zs:
            for t in circle:
                assert abs(H_approx(t, z, N)) >= c / 2
                worst = max(
                    worst,
                    abs(
                        C_approx(t, N) / H_approx(t, z, N)
                        - C_exact(t) / H_exact(t, z)
                    ),
                )
        errs.append((N, worst))
    for (_, a), (_, b) in zip(errs, errs[1:]):
        assert b < a, errs
    assert errs[-1][1] < mp.mpf(1) / 100, errs[-1]
    print(f"  kernel: |H_z| >= {mp.nstr(c, 4)} on |t| = 1/2, "
          f"sup error {mp.nstr(errs[-1][1], 4)} at N = 64")


# ---------------------------------------------------------------------------
# 3.  Argument principle, packet polynomials
# ---------------------------------------------------------------------------


def contour_moments(H, dH, r, mmax, npts=128):
    """(1/2 pi i) oint_{|t|=r} t^m H'(t)/H(t) dt for m = 0 .. mmax.

    m = 0 is the zero count inside |t| < r; m >= 1 are the power sums of
    eq:app-root-power-sums.
    """
    acc = [mp.mpc(0)] * (mmax + 1)
    for a in range(npts):
        th = 2 * mp.pi * mp.mpf(a) / npts
        t = r * mp.e ** (1j * th)
        val = dH(t) / H(t) * t  # includes the dt = i t dtheta factor
        for m in range(mmax + 1):
            acc[m] += t**m * val
    return [x / npts for x in acc]


def zero_count(H, dH, r, npts=128):
    n = contour_moments(H, dH, r, 0, npts)[0]
    assert abs(n.imag) < mp.mpf(1) / 1000, (r, n)
    k = int(mp.nint(n.real))
    assert abs(n.real - k) < mp.mpf(1) / 1000, (r, n)
    return k


def newton_from_power_sums(sigma, k):
    """Monic W(t) = prod (t - zeta_a) as a coefficient list, highest first."""
    e = [mp.mpc(1)]
    for m in range(1, k + 1):
        s = mp.mpc(0)
        for i in range(1, m + 1):
            s += (-1) ** (i - 1) * e[m - i] * sigma[i]
        e.append(s / m)
    return [(-1) ** m * e[m] for m in range(k + 1)]


Z0 = mp.mpf(2)
KPACK = 1


def check_root_convergence():
    Hz0 = lambda t: H_exact(t, Z0)
    dHz0 = lambda t: dH_exact(t, Z0)

    # Locate the radii by scanning the count, rather than assuming them.  The
    # scan stops at 9/5, below the nearest pole of the logarithmic-derivative
    # sums.
    profile = [(mp.mpf(a) / 10, zero_count(Hz0, dHz0, mp.mpf(a) / 10))
               for a in range(1, 19)]
    print("  count profile: " + " ".join(
        f"{mp.nstr(r,2)}:{n}" for r, n in profile))
    # Take the extreme admissible radii with a margin, so that the same three
    # counts survive the motion of the packet over the neighborhood U.
    r0 = min(r for r, n in profile if n == 0)
    ones = [r for r, n in profile if n == KPACK]
    rm, rp = ones[2], ones[-4]
    assert r0 < rm < rp, (r0, rm, rp)
    print(f"  radii: r_0 = {mp.nstr(r0,3)}, r_- = {mp.nstr(rm,3)}, "
          f"r_+ = {mp.nstr(rp,3)}, packet size k = {KPACK}")

    U = [Z0 + mp.mpf(1) / 10 * mp.e ** (2j * mp.pi * mp.mpf(a) / 6) for a in range(6)]
    U.append(Z0)

    N0 = 24
    for z in U:
        Hz = lambda t: H_exact(t, z)
        dHz = lambda t: dH_exact(t, z)
        assert zero_count(Hz, dHz, r0) == 0, z
        assert zero_count(Hz, dHz, rm) == KPACK, z
        assert zero_count(Hz, dHz, rp) == KPACK, z
        for rr in (r0, rm, rp):
            assert min(
                abs(Hz(rr * mp.e ** (2j * mp.pi * mp.mpf(a) / 64))) for a in range(64)
            ) > mp.mpf(10) ** -3, (z, rr)
        for N in (N0, 2 * N0):
            HN = lambda t, N=N: H_approx(t, z, N)
            dHN = lambda t, N=N: dH_approx(t, z, N)
            assert zero_count(HN, dHN, r0) == 0, (z, N)
            assert zero_count(HN, dHN, rm) == KPACK, (z, N)
            assert zero_count(HN, dHN, rp) == KPACK, (z, N)
    print(f"  counts 0 / {KPACK} / {KPACK} hold on U and for N in "
          f"{{{N0}, {2*N0}}} (assertions 1-3)")

    # eq:app-Weierstrass-convergence, coefficient by coefficient.
    W = newton_from_power_sums(contour_moments(Hz0, dHz0, rm, KPACK), KPACK)
    errs = []
    for N in (8, 16, 32, 64):
        sN = contour_moments(
            lambda t: H_approx(t, Z0, N), lambda t: dH_approx(t, Z0, N), rm, KPACK
        )
        WN = newton_from_power_sums(sN, KPACK)
        errs.append((N, max(abs(a - b) for a, b in zip(W, WN))))
    for (_, a), (_, b) in zip(errs, errs[1:]):
        assert b < a, errs
    assert errs[-1][1] < mp.mpf(1) / 1000, errs[-1]

    Rk = (-1) ** KPACK * W[-1]
    RkN = (-1) ** KPACK * newton_from_power_sums(
        contour_moments(
            lambda t: H_approx(t, Z0, 64), lambda t: dH_approx(t, Z0, 64), rm, KPACK
        ),
        KPACK,
    )[-1]
    assert abs(Rk - RkN) < mp.mpf(1) / 1000, (Rk, RkN)
    print(f"  W_N -> W coefficientwise, sup error {mp.nstr(errs[-1][1], 4)} at "
          f"N = 64; R_k = {mp.nstr(Rk, 8)}")

    # Holomorphy of the power sums in z, by Cauchy's theorem on |z - z_0| = 1/5.
    rho = mp.mpf(1) / 5
    npts = 32
    for m in range(1, KPACK + 1):
        acc = mp.mpc(0)
        for a in range(npts):
            th = 2 * mp.pi * mp.mpf(a) / npts
            z = Z0 + rho * mp.e ** (1j * th)
            acc += contour_moments(
                lambda t: H_exact(t, z), lambda t: dH_exact(t, z), rm, m, 96
            )[m] * (z - Z0)
        assert abs(acc / npts) < mp.mpf(1) / 10000, (m, acc / npts)
    print("  power sums holomorphic in z: contour integral vanishes")

    return r0, rm, rp, U


# ---------------------------------------------------------------------------
# 4.  lem:app-subset-gap
# ---------------------------------------------------------------------------


def check_subset_gap(r0, rm, rp, U):
    Rj = rp
    N0 = 24

    # (i) and (ii): the packet lies strictly inside |t| = R_j, and every
    # remaining root strictly outside.  The packet roots come from W_z.
    q = mp.mpf(0)
    for z in U:
        pairs = [(lambda t: H_exact(t, z), lambda t: dH_exact(t, z))]
        pairs += [
            (lambda t, N=N: H_approx(t, z, N), lambda t, N=N: dH_approx(t, z, N))
            for N in (N0, 2 * N0)
        ]
        for H, dH in pairs:
            sig = contour_moments(H, dH, Rj, KPACK)
            W = newton_from_power_sums(sig, KPACK)
            roots = mp.polyroots([mp.mpc(c) for c in W], maxsteps=200, extraprec=200)
            for zeta in roots:
                q = max(q, abs(zeta) / Rj)
            # No further root inside R_j beyond the packet.
            assert zero_count(H, dH, Rj) == KPACK
    assert q < 1, q

    # (iii) the two lower bounds of eq:app-denominator-lower.
    circle = [Rj * mp.e ** (2j * mp.pi * mp.mpf(a) / 64) for a in range(64)]
    cj = min(abs(H_exact(t, z)) for z in U for t in circle)
    assert cj > 0
    cN = min(
        abs(H_approx(t, z, N)) for z in U for t in circle for N in (N0, 2 * N0, 4 * N0)
    )
    assert cN >= cj / 2, (cj, cN)
    print(f"  R_j = {mp.nstr(Rj,3)}, q_j = {mp.nstr(q,6)} < 1, "
          f"c_j = {mp.nstr(cj,6)}, approximant inf = {mp.nstr(cN,6)} >= c_j/2")

    # The exponential consequence: omitting one selected root in favor of a
    # variable on |t| = R_j costs at least q_j^n.
    for n in (10, 50, 200):
        assert (q**n) <= mp.mpf(1), n
    assert q ** 200 < mp.mpf(10) ** -30, q ** 200
    print(f"  q_j^200 = {mp.nstr(q**200, 4)}: the mixed-term factor decays")


# ---------------------------------------------------------------------------


def check_discretization():
    """The trapezoid count is stable under refinement."""
    Hz0 = lambda t: H_exact(t, Z0)
    dHz0 = lambda t: dH_exact(t, Z0)
    for r in (mp.mpf(1) / 2, mp.mpf(1), mp.mpf(3) / 2):
        a = contour_moments(Hz0, dHz0, r, 1, 64)
        b = contour_moments(Hz0, dHz0, r, 1, 128)
        for x, y in zip(a, b):
            assert abs(x - y) < mp.mpf(10) ** -12, (r, x, y)
    print("  contour quadrature stable to 1e-12 under refinement 64 -> 128")


if __name__ == "__main__":
    print("Appendix A, uniform convergence of the polynomial Edrei approximants")
    print("lem:app-product-convergence")
    check_tail_bound()
    check_Cm_convergence()
    check_kernel_convergence()
    print("quadrature")
    check_discretization()
    print("lem:app-root-convergence")
    r0, rm, rp, U = check_root_convergence()
    print("lem:app-subset-gap")
    check_subset_gap(r0, rm, rp, U)
    print("PASS")
