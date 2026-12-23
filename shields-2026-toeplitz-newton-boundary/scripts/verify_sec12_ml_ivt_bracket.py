"""Sign-change bracketing for the zeros of `Phi_m(s^m)` (`eq:ML-zero-asymptotic`).

`eq:root-unity-ML` writes `s^{m-1} Phi_m(s^m) m = -(m-1)! S(s)` with
`S(s) = sum_{nu<m} omega_nu exp(s omega_nu)`.  For real `s` the exponents pair into
conjugates, so `S` is real-valued on the real line.  Split `S = T + R` with `T` the
dominant pair `eq:ML-two-term` and `R` the `m-2` subdominant terms; then

    T(s_j + t) = -2 (-1)^j exp((s_j+t) cos(pi/m)) sin(t sin(pi/m)),
    |R(s)|    <= (m-2) exp(s cos(pi/m)) exp(-kappa_m s).

So `T` changes sign across `s_j` while `|R| < |T|` at both endpoints as soon as

    (m-2) exp(-kappa_m (s_j - rho)) < 2 sin(rho sin(pi/m)),

and the intermediate value theorem puts a real zero of `S` in `(s_j-rho, s_j+rho)`.
Taking `rho` shrinking gives the `O(e^{-kappa_m s})` placement.

Checked here, in mpmath:

1. `S` is real on the real line, and `S = T + R` termwise.
2. The closed-form value of `T(s_j + t)` above.
3. The remainder bound on `|R|`.
4. The endpoint sign comparison at the fixed radius `rho = 1/2`, above the stated
   threshold `s_j > kappa_m^{-1} log((m-2)/(2 sin(rho sin(pi/m)))) + rho`.
5. The shrinking-radius form: `rho_j = pi (m-2) exp(-kappa_m (s_j - 1)) / (4 sin(pi/m))`
   still brackets a sign change, so the zero sits within `O(e^{-kappa_m s_j})` of `s_j`.
6. The bracketed zero of `S` is a zero of `Phi_m(s^m)`, cross-checked against the
   power series of `Phi_m`.
"""

import mpmath as mp

mp.mp.dps = 60

MS = [3, 4, 5, 6, 7, 9, 12]
JS = [1, 2, 3, 5, 8, 13]
RHO = mp.mpf(1) / 2


def omega(m, nu):
    return mp.exp((2 * nu + 1) * mp.pi * 1j / m)


def S(m, s):
    return mp.fsum(omega(m, nu) * mp.exp(s * omega(m, nu)) for nu in range(m))


def T(m, s):
    return omega(m, 0) * mp.exp(s * omega(m, 0)) + omega(m, m - 1) * mp.exp(
        s * omega(m, m - 1)
    )


def R(m, s):
    return mp.fsum(omega(m, nu) * mp.exp(s * omega(m, nu)) for nu in range(1, m - 1))


def kappa(m):
    return mp.cos(mp.pi / m) - mp.cos(3 * mp.pi / m)


def s_zero(m, j):
    return mp.pi / mp.sin(mp.pi / m) * (j + mp.mpf(1) / 2 - mp.mpf(1) / m)


def Phi(m, lam):
    """`Phi_m(lam) = (m-1)! sum_j (-lam)^j / (mj+m-1)!` of `eq:Phi-m`.

    Summed to a fixed depth well past the maximal term rather than through
    `nsum`, whose acceleration is not meant for a strongly alternating series."""
    n = int(4 * abs(lam) ** (mp.mpf(1) / m)) + 60
    return mp.factorial(m - 1) * mp.fsum(
        (-lam) ** j / mp.factorial(m * j + m - 1) for j in range(n)
    )


def scale(m, s):
    """The dominant magnitude `e^{s cos(pi/m)}` that every term is measured against."""
    return mp.exp(s * mp.cos(mp.pi / m))


def bisect(m, lo, hi, steps=200):
    """The zero of `S` bracketed by a sign change, found on the normalized function
    `S(s)/e^{s cos(pi/m)}`.  Normalizing matters: `S` itself runs to `10^24` here, so
    an absolute residual tolerance is meaningless against it."""
    f = lambda s: mp.re(S(m, s)) / scale(m, s)
    flo = f(lo)
    assert flo * f(hi) < 0, (m, lo, hi)
    for _ in range(steps):
        mid = (lo + hi) / 2
        fmid = f(mid)
        if fmid == 0:
            return mid
        if flo * fmid < 0:
            hi = mid
        else:
            lo, flo = mid, fmid
    return (lo + hi) / 2


def main():
    tol = mp.mpf(10) ** (-40)

    # 1. S is real on the real line, and splits as T + R.
    for m in MS:
        for s in [mp.mpf(0), mp.mpf(1) / 3, mp.mpf(4), mp.mpf("11.7")]:
            v = S(m, s)
            assert abs(mp.im(v)) < tol * scale(m, s), (m, s, mp.im(v))
            assert abs(v - (T(m, s) + R(m, s))) < tol * scale(m, s), (m, s)

    # 2. Closed form of T at s_j + t.
    for m in MS:
        for j in JS:
            sj = s_zero(m, j)
            for t in [mp.mpf(0), RHO, -RHO, mp.mpf("0.13"), mp.mpf("-0.41")]:
                lhs = T(m, sj + t)
                rhs = (
                    -2
                    * (-1) ** j
                    * scale(m, sj + t)
                    * mp.sin(t * mp.sin(mp.pi / m))
                )
                assert abs(mp.im(lhs)) < tol * scale(m, sj + t), (m, j, t)
                assert abs(mp.re(lhs) - rhs) < tol * scale(m, sj + t), (m, j, t)

    # 3. Remainder bound.
    for m in MS:
        for s in [mp.mpf(0), mp.mpf(1), mp.mpf("6.5"), mp.mpf(20)]:
            bound = (m - 2) * mp.exp(s * mp.cos(mp.pi / m)) * mp.exp(-kappa(m) * s)
            assert abs(R(m, s)) <= bound * (1 + tol), (m, s, abs(R(m, s)), bound)

    # 4. Fixed radius rho = 1/2: threshold, endpoint comparison, sign change, IVT zero.
    sigma = lambda m: mp.sin(mp.pi / m)
    for m in MS:
        thr = mp.log((m - 2) / (2 * mp.sin(RHO * sigma(m)))) / kappa(m) + RHO
        first = None
        for j in JS:
            sj = s_zero(m, j)
            if sj <= thr:
                continue
            if first is None:
                first = j
            lo, hi = sj - RHO, sj + RHO
            for s in (lo, hi):
                assert abs(R(m, s)) < abs(T(m, s)), (m, j, s)
            slo, shi = mp.re(S(m, lo)), mp.re(S(m, hi))
            assert slo * shi < 0, (m, j, slo, shi)
            root = bisect(m, lo, hi)
            assert lo < root < hi, (m, j, root)
            # 6. and it is a zero of Phi_m(s^m).  `eq:root-unity-ML` scales
            # `Phi_m(s^m)` against `S(s)` by `(m-1)! / (m s^{m-1})`.
            phi_scale = mp.factorial(m - 1) * scale(m, root) / (m * root ** (m - 1))
            assert abs(Phi(m, root**m)) < mp.mpf(10) ** (-25) * phi_scale, (
                m, j, Phi(m, root**m), phi_scale)
        print(f"m={m:2d}  kappa={mp.nstr(kappa(m), 8)}  threshold s>{mp.nstr(thr, 8)}"
              f"  first bracketed j={first}")

    # 5. Shrinking radius: the O(e^{-kappa_m s}) placement.
    for m in MS:
        for j in JS:
            sj = s_zero(m, j)
            rho_j = mp.pi * (m - 2) * mp.exp(-kappa(m) * (sj - 1)) / (4 * sigma(m))
            if rho_j >= RHO:
                continue
            lo, hi = sj - rho_j, sj + rho_j
            for s in (lo, hi):
                assert abs(R(m, s)) < abs(T(m, s)), (m, j, s, abs(R(m, s)), abs(T(m, s)))
            assert mp.re(S(m, lo)) * mp.re(S(m, hi)) < 0, (m, j)
            root = bisect(m, lo, hi)
            assert abs(root - sj) < rho_j, (m, j, abs(root - sj), rho_j)

    print("ALL PASS")


if __name__ == "__main__":
    main()
