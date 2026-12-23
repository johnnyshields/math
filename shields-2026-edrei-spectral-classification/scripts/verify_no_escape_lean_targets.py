r"""Paper section 7 (Meromorphic exterior asymptotics) -- lem:no-escape, finite-zero half.

Checks the exact statements the Lean module `EdreiClass.NoEscape` proves, which close
the two steps `EdreiClass.Switching` records as out of reach: the reduction of a finite
zero count to `A + qC = P e^{ct}` (Hadamard at order one) and the removal of the
exponential factor (the paper's indicator comparison).

With `A(t) = e^{-gamma t} prod_i (1 - alpha_i t)` and `C(t) = prod_j (1 + beta_j t)`,
the module's four ray bounds and two exponential-type bounds are

    norm_numerA_pos_le        |A( r)| <= prod(1 + alpha_i r) / e^{gamma r}     (r >= 0)
    exp_le_norm_numerA_neg    |A(-r)| >= e^{gamma r}                           (r >= 0)
    one_le_norm_denomC_pos    |C( r)| >= 1                                     (r >= 0)
    norm_denomC_neg_le        |C(-r)| <= prod(1 + beta_j r)                    (r >= 0)
    norm_numerA_le_exp        |A( z)| <= e^{(gamma + sum alpha_i)|z|}
    norm_denomC_le_exp        |C( z)| <= e^{(sum beta_j)|z|}

and the contradiction of `no_escape_of_gamma_pos` runs through the PRODUCT over the two
rays.  That is the one step worth checking numerically on its own: if `F = A + qC` were
`P e^{cz+c0}` then

    F(r) * F(-r) = P(r) P(-r) e^{2 c0}

is a polynomial in r -- the exponential cancels identically, whatever c is -- while the
two ray bounds force |F(r) F(-r)| >= (|q|/2)(e^{gamma r}/2).  So the check is that
|F(r)F(-r)| outgrows every polynomial, which is what makes the factorization impossible.
No indicator function appears anywhere.

Also checked: gamma > 0 is load-bearing (at gamma = 0 with no parameters, A + qC is a
nonzero constant, with no zeros at all), and the conclusion itself -- the zero count of
A + qC inside |z| < R, read off the argument principle, grows without bound.

Arbitrary precision (mpmath).
"""

import mpmath as mp

mp.mp.dps = 30

CASES = [
    ("gamma=1, no parameters", mp.mpf(1), [], []),
    ("gamma=0.7, a=b=3", mp.mpf("0.7"), ["1", "0.5", "0.25"], ["0.9", "0.3", "0.1"]),
    ("gamma=2, a=4 b=2", mp.mpf(2), ["2", "1", "0.5", "0.2"], ["1.5", "0.05"]),
    ("gamma=0.25, a=1 b=5", mp.mpf("0.25"), ["3"],
     ["2", "1.1", "0.6", "0.31", "0.02"]),
]

QS = [mp.mpf(1), mp.mpf(-1), mp.mpf(-3), mp.mpc(2, 1), mp.mpc(0, "0.5")]


def make(gamma, alphas, betas):
    gamma = mp.mpf(gamma)
    al = [mp.mpf(a) for a in alphas]
    be = [mp.mpf(b) for b in betas]

    def A(t):
        out = mp.exp(-gamma * t)
        for a in al:
            out *= 1 - a * t
        return out

    def C(t):
        out = mp.mpf(1)
        for b in betas:
            out *= 1 + mp.mpf(b) * t
        return out

    def linprod(al_or_be, r):
        out = mp.mpf(1)
        for c in al_or_be:
            out *= 1 + c * r
        return out

    return gamma, al, be, A, C, linprod


def check_ray_bounds():
    """The four ray bounds and the two exponential-type bounds."""
    print("=" * 74)
    print("1. Ray bounds and exponential type (the six growth lemmas)")
    print("=" * 74)
    for name, gamma, alphas, betas in CASES:
        gamma, al, be, A, C, linprod = make(gamma, alphas, betas)
        suma, sumb = mp.fsum(al) if al else mp.mpf(0), mp.fsum(be) if be else mp.mpf(0)
        for r in [mp.mpf(x) for x in ("0", "0.01", "1", "3.7", "20", "200", "5000")]:
            # norm_numerA_pos_le
            lhs, rhs = abs(A(r)), linprod(al, r) / mp.exp(gamma * r)
            assert lhs <= rhs * (1 + mp.mpf("1e-25")), \
                ("norm_numerA_pos_le", name, r, lhs, rhs)
            # exp_le_norm_numerA_neg
            lhs, rhs = mp.exp(gamma * r), abs(A(-r))
            assert lhs <= rhs * (1 + mp.mpf("1e-25")), \
                ("exp_le_norm_numerA_neg", name, r, lhs, rhs)
            # one_le_norm_denomC_pos
            assert abs(C(r)) >= 1 - mp.mpf("1e-25"), \
                ("one_le_norm_denomC_pos", name, r, abs(C(r)))
            # norm_denomC_neg_le
            lhs, rhs = abs(C(-r)), linprod(be, r)
            assert lhs <= rhs * (1 + mp.mpf("1e-25")), \
                ("norm_denomC_neg_le", name, r, lhs, rhs)
        # the two exponential-type bounds, off the real axis as well
        for z in [mp.mpc(0, 0), mp.mpc(1, 1), mp.mpc(-4, 7), mp.mpc(0, 30),
                  mp.mpc(50, -12), mp.mpc(-300, 300)]:
            nz = abs(z)
            assert abs(A(z)) <= mp.exp((gamma + suma) * nz) * (1 + mp.mpf("1e-25")), \
                ("norm_numerA_le_exp", name, z)
            assert abs(C(z)) <= mp.exp(sumb * nz) * (1 + mp.mpf("1e-25")), \
                ("norm_denomC_le_exp", name, z)
        print("  [ok] %-28s  gamma=%s  a=%d  b=%d"
              % (name, mp.nstr(gamma, 6), len(al), len(be)))
    print()


def check_product_cancellation():
    """|F(r) F(-r)| outgrows every polynomial, so `P(r)P(-r)e^{2c0}` is impossible."""
    print("=" * 74)
    print("2. The product over the two rays: exponential factor cancels, growth does not")
    print("=" * 74)
    for name, gamma, alphas, betas in CASES:
        gamma, al, be, A, C, linprod = make(gamma, alphas, betas)
        for q in QS:
            aq = abs(q)

            def F(t):
                return A(t) + q * C(t)

            # the two ray bounds of the Lean proof, at a radius where they have bitten
            rows = []
            for r in [mp.mpf(x) for x in ("40", "80", "160", "320")]:
                fp, fm = abs(F(r)), abs(F(-r))
                assert fp >= aq / 2, ("positive ray", name, q, r, fp, aq / 2)
                assert fm >= mp.exp(gamma * r) / 2, \
                    ("negative ray", name, q, r, fm, mp.exp(gamma * r) / 2)
                rows.append((r, fp * fm))
            # superpolynomial growth of the product: the ratio to r^N blows up for
            # every N, so no polynomial P(r)P(-r)e^{2c0} can equal it
            for N in (0, 1, 5, 20, 60):
                ratios = [prod / r ** N for r, prod in rows]
                assert ratios[-1] > ratios[-2] > 0, \
                    ("product/r^N not increasing", name, q, N, ratios)
                assert ratios[-1] > 10 * ratios[-2], \
                    ("product/r^N not superpolynomial", name, q, N, ratios)
            print("  [ok] %-28s q=%-12s |F(r)F(-r)| beats r^N for N up to 60"
                  % (name, mp.nstr(q, 6)))
    print()


def check_gamma_positive_is_load_bearing():
    """At gamma = 0 with no parameters, A + qC is a nonzero constant: no zeros."""
    print("=" * 74)
    print("3. gamma > 0 is load-bearing, not decoration")
    print("=" * 74)
    gamma, al, be, A, C, _ = make(mp.mpf(0), [], [])
    q = mp.mpf(1)
    for t in [mp.mpc(0, 0), mp.mpc(3, -4), mp.mpc(-100, 55)]:
        val = A(t) + q * C(t)
        assert abs(val - 2) < mp.mpf("1e-25"), ("gamma=0 control", t, val)
    print("  [ok] gamma=0, a=b=0, q=1:  A + qC == 2 identically, zero set EMPTY.")
    print("       So `no_escape_of_gamma_pos` would be false without `0 < gamma`;")
    print("       the gamma=0 branch needs the coefficient obstruction instead,")
    print("       which is `EdreiClass.no_escape_coefficients`.")
    # and the same data with gamma > 0 does have zeros
    gamma, al, be, A, C, _ = make(mp.mpf(1), [], [])
    root = mp.mpc(0, mp.pi)  # e^{-t} + 1 = 0 at t = i*pi*(2k+1)
    assert abs(A(root) + q * C(root)) < mp.mpf("1e-25"), ("gamma=1 root", root)
    print("  [ok] gamma=1, a=b=0, q=1:  e^{-t}+1 vanishes at t = i*pi (and every")
    print("       odd multiple), so the zero set is infinite -- the smallest")
    print("       instance of `infinite_setOf_levelRoot`.")
    print()


def zero_count(F, R):
    r"""Argument principle: N(R) = (1/2 pi) \int_0^{2pi} (F'/F)(z) z dtheta, z = R e^{i th}."""
    def integrand(th):
        z = R * mp.exp(mp.mpc(0, 1) * th)
        return (mp.diff(F, z) / F(z)) * z
    val = mp.quad(integrand, [0, mp.pi / 2, mp.pi, 3 * mp.pi / 2, 2 * mp.pi])
    return (val / (2 * mp.pi)).real


def check_zero_count_grows():
    """The conclusion: the number of zeros in |z| < R grows without bound."""
    print("=" * 74)
    print("4. The conclusion: the zero count of A + qC in |z| < R is unbounded")
    print("=" * 74)
    radii = [mp.mpf(x) for x in ("5", "12", "25", "50")]
    for name, gamma, alphas, betas in CASES[:3]:
        gamma, al, be, A, C, _ = make(gamma, alphas, betas)
        for q in (mp.mpf(1), mp.mpf(-1)):

            def F(t, q=q, A=A, C=C):
                return A(t) + q * C(t)

            counts = []
            for R in radii:
                # a zero sitting close to the contour spoils the quadrature, not the
                # mathematics: nudge the radius outward until the count is integral
                for attempt in range(8):
                    Rq = R * (1 + mp.mpf("0.017") * attempt)
                    val = zero_count(F, Rq)
                    near = mp.nint(val)
                    if abs(val - near) < mp.mpf("1e-6"):
                        break
                else:
                    raise AssertionError(
                        ("zero count not an integer at any nearby radius", name, q, R, val))
                counts.append(int(near))
            assert counts == sorted(counts) and counts[-1] > counts[0], \
                ("zero count not growing", name, q, counts)
            assert counts[-1] >= 8, ("zero count too small to be convincing", name, q, counts)
            print("  [ok] %-24s q=%-6s  N at R ~ 5, 12, 25, 50 = %s"
                  % (name, mp.nstr(q, 4), counts))
    print("       Counts grow with R on every tested symbol, so the zero set is")
    print("       infinite -- the conclusion of `infinite_setOf_levelRoot`.")
    print()


def main():
    check_ray_bounds()
    check_product_cancellation()
    check_gamma_positive_is_load_bearing()
    check_zero_count_grows()
    print("=" * 74)
    print("VERDICT: every growth bound the Lean module states holds on the tested")
    print("  symbols; the product over the two rays cancels the exponential factor")
    print("  of P e^{cz+c0} while outgrowing every polynomial, which is the whole")
    print("  content of the finite-zero half for gamma > 0; and gamma > 0 is")
    print("  necessary, not cosmetic.  ALL PASS")
    print("=" * 74)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
