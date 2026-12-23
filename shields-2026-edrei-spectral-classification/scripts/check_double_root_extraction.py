"""The rank-one extraction when two selected roots have merged.

`prop:app-local-extraction` assumes the selected roots simple.  At a Morse collision two of them
merge, the pencil acquires a **double** zero, and the Andreief kernel a double pole.
`Deformation.local_extraction_rank_one_double` is the extraction there, resting on
`Shields.circleIntegral_deform_double_pole_of_quotient`: writing `H_p(t) = (t-zeta)^2 h(t)` with
`h` nonvanishing near `zeta`, the extracted term is `-F'(zeta)` for `F(t) = t^{-n-1} C(t)/h(t)`.

Two pencils are used, because one of them cannot exercise the error bound at all.

**A.  The rational pencil**, the one whose collision `check_uniform_residue_bound.py` measures from
the other side: `A = t^2`, `C = (t-1)(t-3)`, so `H_p = t^2 - 4(1-p)t + 3(1-p)` and at `p = 1/4`

    H = t^2 - 3t + 9/4 = (t - 3/2)^2,

a double root at `zeta = 3/2` with cofactor `h == 1`.  Here `C/H -> 1` at infinity, so
`t^{-n-1}C/H` decays like `t^{-n-1}` and its residue at infinity vanishes for every `n >= 1`.  The
outer integral is therefore **exactly zero** there, and the extraction reads `D_n = -F'(zeta)` with
no error at all.  That makes this pencil the sharpest available test of the *constants*: a wrong
sign, a factor of `2 pi i`, or `F(zeta)` in place of `F'(zeta)` would show up as a residual at the
fiftieth digit rather than be absorbed into an inequality.  It also makes its error bound vacuous,
which is why it is not the whole test.

**B.  A transcendental pencil** with the same double root: `C = e^{t/8}`, `A = 4(t-3/2)^2 -
3e^{t/8}`, again at `p = 1/4`, so `H = (t-3/2)^2` exactly and `h == 1`.  `C/H` now has an essential
singularity at infinity, the outer term does not vanish, and `eq:app-local-error` has something to
bound.  The Lean statement asks only that `A` and `C` be entire, so this is inside its hypotheses.

Checked, across both: the root is double and is the only zero in the annulus (by the argument
principle, not by inspection); the simple-root formula is unavailable because `H'(zeta)` is exactly
zero; the residue is `F'(zeta)`, against an independently derived closed form; the extraction
identity holds; and in B the error obeys `M_b(|zeta|/R)^n/|zeta|^n`, is nonzero, and falls by
about the factor `R` per unit of `n`.
"""

import mpmath as mp

mp.mp.dps = 50

ZETA = mp.mpf(3) / 2
R0, ROUT = mp.mpf(1), mp.mpf(4)


# ---------------------------------------------------------------- pencil A (rational)
def C_A(t):
    return (t - 1) * (t - 3)


def H_A(t):
    return (t - ZETA) ** 2


def dF_A(n):
    """F'(ZETA) for F(t) = t^{-n-1}(t^2-4t+3), by hand: C(zeta) = -3/4 and C'(zeta) = -1."""
    return mp.mpf("0.75") * (n + 1) * ZETA ** (-n - 2) - ZETA ** (-n - 1)


# ---------------------------------------------------------------- pencil B (transcendental)
def C_B(t):
    return mp.e ** (t / 8)


def H_B(t):
    return (t - ZETA) ** 2


def dF_B(n):
    """F'(ZETA) for F(t) = t^{-n-1} e^{t/8}."""
    return mp.e ** (ZETA / 8) * ((-n - 1) * ZETA ** (-n - 2) + ZETA ** (-n - 1) / 8)


def contour_integral(f, center, radius):
    """(1/2 pi i) times the closed contour integral of f about `center`."""
    def integrand(s):
        z = center + radius * mp.expjpi(2 * s)
        dz = 2 * mp.pi * mp.j * radius * mp.expjpi(2 * s)
        return f(z) * dz
    nodes = [0, mp.mpf(1) / 4, mp.mpf(1) / 2, mp.mpf(3) / 4, 1]
    return mp.quad(integrand, nodes) / (2 * mp.pi * mp.j)


def kernel(Cf, Hf, n):
    return lambda t: t ** (-n - 1) * Cf(t) / Hf(t)


def check_double_root(name, Cf, Hf):
    print(f"   [{name}] H(zeta) = {mp.nstr(Hf(ZETA), 4)}"
          f"   H'(zeta) = {mp.nstr(mp.diff(Hf, ZETA), 4)}"
          f"   H''(zeta) = {mp.nstr(mp.diff(Hf, ZETA, 2), 6)}")
    assert abs(Hf(ZETA)) < mp.mpf(10) ** -40, "H(zeta) must vanish"
    assert abs(mp.diff(Hf, ZETA)) < mp.mpf(10) ** -30, "H'(zeta) must vanish"
    assert abs(mp.diff(Hf, ZETA, 2)) > mp.mpf(1), "the zero must be of order exactly two"
    count = contour_integral(lambda t: mp.diff(Hf, t) / Hf(t), mp.mpc(0), ROUT) \
        - contour_integral(lambda t: mp.diff(Hf, t) / Hf(t), mp.mpc(0), R0)
    print(f"   [{name}] zeros strictly between |t| = {R0} and |t| = {ROUT}: {mp.nstr(count, 6)}")
    assert abs(count - 2) < mp.mpf(10) ** -10, \
        f"expected the double zero and nothing else, got {count}"
    assert abs(Cf(ZETA)) > mp.mpf(10) ** -6, "the numerator must not vanish with the denominator"


def main():
    print(__doc__)

    # ---------------------------------------------------------------- 1
    print("1. zeta = 3/2 is a double zero of both pencils, and the only zero in the annulus.")
    check_double_root("A", C_A, H_A)
    check_double_root("B", C_B, H_B)

    # ---------------------------------------------------------------- 2
    print()
    print("2. The simple-root formula is unavailable: its denominator is exactly zero.")
    print(f"   C_A(zeta) = {mp.nstr(C_A(ZETA), 6)},  H_A'(zeta) = {mp.nstr(mp.diff(H_A, ZETA), 4)}")
    print("   so C(zeta)/H'(zeta) is 0-division: the order-two statement is a separate theorem,")
    print("   not a rearrangement of the simple-pole one.")

    # ---------------------------------------------------------------- 3, 4
    print()
    print("3-4. Pencil A: the residue is F'(zeta), and the extraction is EXACT for n >= 1.")
    for n in (0, 1, 2, 3, 5, 8):
        res_num = contour_integral(kernel(C_A, H_A, n), ZETA, mp.mpf("0.25"))
        res_cf = dF_A(n)
        assert abs(res_num - res_cf) < mp.mpf(10) ** -20, \
            f"n = {n}: residue {res_num} != F'(zeta) {res_cf}"
        Dn = contour_integral(kernel(C_A, H_A, n), mp.mpc(0), R0)
        e = contour_integral(kernel(C_A, H_A, n), mp.mpc(0), ROUT)
        resid = abs(Dn - (-res_cf + e))
        print(f"   n = {n}:  F'(zeta) = {mp.nstr(res_cf, 10)}   |e| = {mp.nstr(abs(e), 6)}"
              f"   |D_n + F'(zeta) - e| = {mp.nstr(resid, 4)}")
        assert resid < mp.mpf(10) ** -20, f"n = {n}: the extraction identity fails by {resid}"
        if n >= 1:
            assert abs(e) < mp.mpf(10) ** -30, \
                f"n = {n}: the outer term should vanish for a rational symbol, got {abs(e)}"
            assert abs(Dn + res_cf) < mp.mpf(10) ** -20, \
                f"n = {n}: D_n = -F'(zeta) should be exact, off by {abs(Dn + res_cf)}"
    print("   the outer term vanishes identically for n >= 1, so D_n = -F'(zeta) exactly;")
    print("   the sign and the 2 pi i are pinned to the fiftieth digit, not to an inequality.")

    # ---------------------------------------------------------------- 5
    print()
    print("5. Pencil B: the error is nonzero, and obeys eq:app-local-error.")
    Mb = max(abs(C_B(ROUT * mp.expjpi(mp.mpf(2 * j) / 720))
                 / H_B(ROUT * mp.expjpi(mp.mpf(2 * j) / 720)))
             for j in range(720))
    print(f"   M_b = sup_(|t| = {ROUT}) |C/H| = {mp.nstr(Mb, 8)}")
    prev_e = None
    for n in (0, 1, 2, 3, 5, 8):
        res_num = contour_integral(kernel(C_B, H_B, n), ZETA, mp.mpf("0.25"))
        res_cf = dF_B(n)
        assert abs(res_num - res_cf) < mp.mpf(10) ** -20, \
            f"n = {n}: residue {res_num} != F'(zeta) {res_cf}"
        Dn = contour_integral(kernel(C_B, H_B, n), mp.mpc(0), R0)
        e = contour_integral(kernel(C_B, H_B, n), mp.mpc(0), ROUT)
        resid = abs(Dn - (-res_cf + e))
        assert resid < mp.mpf(10) ** -20, f"n = {n}: the extraction identity fails by {resid}"
        bound = Mb * (abs(ZETA) / ROUT) ** n / abs(ZETA) ** n
        assert abs(e) <= bound, f"n = {n}: |e| = {abs(e)} exceeds the bound {bound}"
        assert abs(e) > mp.mpf(10) ** -30, f"n = {n}: e vanishes, the bound would be vacuous"
        print(f"   n = {n}:  F'(zeta) = {mp.nstr(res_cf, 10)}   |e| = {mp.nstr(abs(e), 6)}"
              f"   bound = {mp.nstr(bound, 6)}   slack = {mp.nstr(bound / abs(e), 5)}")
        if prev_e is not None:
            # The bound guarantees decay at rate R; the true error decays at least that fast.
            ratio = (prev_e / abs(e)) ** (mp.mpf(1) / (n - prev_n))
            assert ratio > ROUT * mp.mpf("0.95"), \
                f"n = {n}: |e| fell by only {ratio} per step, below the guaranteed R = {ROUT}"
        prev_e, prev_n = abs(e), n
    print(f"   |e| falls by at least the factor R = {ROUT} per unit of n, which is the rate")
    print("   eq:app-local-error guarantees.  It falls faster, and the slack therefore grows:")
    print("   e is the sum of the two residues inside the outer circle and they partly cancel,")
    print("   whereas the ML estimate sees only the sup on the contour.  The bound is an upper")
    print("   bound on a quantity with cancellation, so looseness here is expected, not a defect.")

    print()
    print("ALL PASS")


if __name__ == "__main__":
    main()
