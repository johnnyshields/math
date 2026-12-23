"""The Rouche circle for the zeros of `Phi_m(s^m)` (`eq:ML-zero-asymptotic`).

`eq:root-unity-ML` writes `s^{m-1} Phi_m(s^m) m = -(m-1)! S(s)` with
`S(s) = sum_{nu<m} omega_nu exp(s omega_nu)`.  Split `S = T + R` into the dominant pair
`eq:ML-two-term` and the `m-2` subdominant terms.  `T` vanishes at the two-term zero `s_j`,
so it factors there:

    T(s_j + z) = omega_0 exp((s_j+z) omega_0) (1 - exp(-2i sigma z)),   sigma = sin(pi/m),

and the second factor vanishes exactly on the lattice `z in (pi/sigma) Z`.  On `|z| = rho`
its linear term gives

    |1 - exp(-2i sigma z)| >= 2 rho sigma (1 - 2 rho sigma)     (2 rho sigma <= 1),

while the remainder obeys `|R(s)| <= (m-2) exp(Re s cos(3pi/m) + |Im s|)` for `Re s >= 0`.
Comparing the two exponents leaves `|R| < |T|` on the circle as soon as

    (m-2) e^{2 rho} e^{-kappa_m (s_j - rho)} < 2 rho sigma (1 - 2 rho sigma),

which is the threshold `mlCircleThreshold`.  Rouche then transfers the zero count: `T` has
exactly one zero in the disc, hence so does `S`, hence so does `Phi_m(s^m)`.

Checked here, in mpmath:

1. The factorization of `T` at `s_j + z` for complex `z`.
2. That `1 - exp(-2i sigma z)` vanishes exactly on `(pi/sigma) Z`, so a disc of radius below
   `pi/sigma` catches only `z = 0`.
3. The lower bound on `|T|` over the circle `|z| = rho`.
4. The remainder bound `|R(s)| <= (m-2) exp(Re s cos(3pi/m) + |Im s|)`.
5. `|R| < |T|` on the circle above the threshold, and the threshold's numeric value.
6. The zero counts themselves, by the argument principle: the contour integral of `T'/T` and
   of `S'/S` around `|z - s_j| = rho` is `1` in both cases.
"""

import mpmath as mp

mp.mp.dps = 50

MS = [3, 4, 5, 6, 7, 9, 12]
JS = [1, 2, 3, 5, 8]
RHO = mp.mpf(1) / 2


def omega(m, nu):
    return mp.exp((2 * nu + 1) * mp.pi * 1j / m)


def sigma(m):
    return mp.sin(mp.pi / m)


def kappa(m):
    return mp.cos(mp.pi / m) - mp.cos(3 * mp.pi / m)


def s_zero(m, j):
    return mp.pi / sigma(m) * (j + mp.mpf(1) / 2 - mp.mpf(1) / m)


def S(m, s):
    return mp.fsum(omega(m, nu) * mp.exp(s * omega(m, nu)) for nu in range(m))


def dS(m, s):
    return mp.fsum(omega(m, nu) ** 2 * mp.exp(s * omega(m, nu)) for nu in range(m))


def T(m, s):
    return omega(m, 0) * mp.exp(s * omega(m, 0)) + omega(m, m - 1) * mp.exp(
        s * omega(m, m - 1)
    )


def dT(m, s):
    return omega(m, 0) ** 2 * mp.exp(s * omega(m, 0)) + omega(m, m - 1) ** 2 * mp.exp(
        s * omega(m, m - 1)
    )


def R(m, s):
    return mp.fsum(omega(m, nu) * mp.exp(s * omega(m, nu)) for nu in range(1, m - 1))


def scale(m, s):
    """The dominant magnitude `e^{Re(s) cos(pi/m)}` every residual is measured against."""
    return mp.exp(mp.re(s) * mp.cos(mp.pi / m))


def circle_threshold(m, rho):
    """`mlCircleThreshold m rho` of the Lean development."""
    sig = sigma(m)
    return mp.log((m - 2) * mp.exp(2 * rho) / (2 * rho * sig * (1 - 2 * rho * sig))) / kappa(m)


def winding(f, df, centre, rho, n=400):
    """`(2 pi i)^{-1} * contour integral of f'/f` over `|z - center| = rho`, by the
    trapezoid rule on the parametrized circle -- spectrally accurate for a periodic
    analytic integrand, which `f'/f` is when `f` has no zero on the circle."""
    total = mp.mpf(0) * 1j
    for k in range(n):
        theta = 2 * mp.pi * k / n
        z = centre + rho * mp.exp(1j * theta)
        total += df(z) / f(z) * 1j * rho * mp.exp(1j * theta)
    return total * (2 * mp.pi / n) / (2 * mp.pi * 1j)


def main():
    tol = mp.mpf(10) ** (-30)
    zs = [mp.mpf(0), mp.mpf("0.3") + mp.mpf("0.4") * 1j, mp.mpf("-0.5") * 1j,
          mp.mpf("-0.2") + mp.mpf("0.1") * 1j]

    # 1. The factorization of T at s_j + z.
    for m in MS:
        sig = sigma(m)
        for j in JS:
            sj = s_zero(m, j)
            for z in zs:
                lhs = T(m, sj + z)
                rhs = (omega(m, 0) * mp.exp((sj + z) * omega(m, 0))
                       * (1 - mp.exp(-2 * sig * 1j * z)))
                assert abs(lhs - rhs) < tol * scale(m, sj + z), (m, j, z, abs(lhs - rhs))

    # 2. The zeros of `1 - exp(-2i sigma z)` are exactly the lattice `(pi/sigma) Z`.
    for m in MS:
        sig = sigma(m)
        step = mp.pi / sig
        for k in [-2, -1, 0, 1, 2]:
            assert abs(1 - mp.exp(-2 * sig * 1j * (k * step))) < tol, (m, k)
        # and nothing strictly inside one spacing of the origin
        for frac in ["0.1", "0.35", "0.5", "0.7", "0.95"]:
            z = mp.mpf(frac) * step
            assert abs(1 - mp.exp(-2 * sig * 1j * z)) > mp.mpf(10) ** (-8), (m, frac)

    # 3. The lower bound on |T| over the circle |z| = rho.
    for m in MS:
        sig = sigma(m)
        assert 2 * RHO * sig <= 1, m
        for j in JS:
            sj = s_zero(m, j)
            for k in range(120):
                theta = 2 * mp.pi * k / 120
                z = RHO * mp.exp(1j * theta)
                lower = (mp.exp((sj + mp.re(z)) * mp.cos(mp.pi / m) - mp.im(z) * sig)
                         * (2 * RHO * sig * (1 - 2 * RHO * sig)))
                assert lower <= abs(T(m, sj + z)) * (1 + tol), (m, j, k)

    # 4. The remainder bound on complex arguments of nonnegative real part.
    for m in MS:
        for s in [mp.mpf(0), mp.mpf(1) + 2j, mp.mpf("6.5") - mp.mpf("1.3") * 1j,
                  mp.mpf(20) + mp.mpf("0.7") * 1j]:
            bound = (m - 2) * mp.exp(mp.re(s) * mp.cos(3 * mp.pi / m) + abs(mp.im(s)))
            assert abs(R(m, s)) <= bound * (1 + tol), (m, s, abs(R(m, s)), bound)

    # 5. |R| < |T| on the circle above the threshold, and 6. the two zero counts.
    for m in MS:
        thr = circle_threshold(m, RHO)
        first = None
        margin = None
        for j in JS:
            sj = s_zero(m, j)
            if sj - RHO <= thr:
                continue
            if first is None:
                first = j
            worst = None
            for k in range(240):
                theta = 2 * mp.pi * k / 240
                z = RHO * mp.exp(1j * theta)
                rr, tt = abs(R(m, sj + z)), abs(T(m, sj + z))
                assert rr < tt, (m, j, k, rr, tt)
                ratio = rr / tt
                if worst is None or ratio > worst:
                    worst = ratio
            if margin is None:
                margin = worst
            # The argument principle: one zero of T, and one of S, inside the circle.
            nT = winding(lambda z: T(m, z), lambda z: dT(m, z), sj, RHO)
            nS = winding(lambda z: S(m, z), lambda z: dS(m, z), sj, RHO)
            assert abs(nT - 1) < mp.mpf("1e-10"), (m, j, nT)
            assert abs(nS - 1) < mp.mpf("1e-10"), (m, j, nS)
        print(f"m={m:2d}  kappa={mp.nstr(kappa(m), 8)}  circle threshold s-rho>"
              f"{mp.nstr(thr, 8)}  first j={first}  max|R|/|T|={mp.nstr(margin, 4)}")

    print("ALL PASS")


if __name__ == "__main__":
    main()
