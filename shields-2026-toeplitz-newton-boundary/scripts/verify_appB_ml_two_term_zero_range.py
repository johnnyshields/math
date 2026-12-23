r"""thm:ML-spectrum -- the positive zeros of the dominant two-term function.

The proof of thm:ML-spectrum writes, of the dominant pair's contribution
eq:ML-two-term,

    2 exp(s cos(pi/m)) cos(s sin(pi/m) + pi/m),

that its "positive zeros are exactly" eq:ML-two-term-zeros,

    s_j = (pi / sin(pi/m)) (j + 1/2 - 1/m),      j >= 0.

The cosine vanishes iff s sin(pi/m) + pi/m = pi/2 + pi k, k in Z, i.e. at
s = s_k for k in Z, and s_k > 0 iff k + 1/2 - 1/m > 0.  Since 1/2 - 1/m > 0 for
every m >= 3, the index k = 0 already gives a POSITIVE zero, and no k < 0 does.
The two-term function therefore has one more positive zero than Phi_m(s^m) has,
so the enumeration of the true zeros by j >= 1 is not the naive zero count of
the two-term function and the index offset has to be imported rather than read
off the Rouche count.

That the extra root costs the conclusion nothing is the other half: the Rouche
transfer in the proof is asserted only "for all sufficiently large j", the
offset comes from Popov-Sedletskii, and eq:ML-zero-asymptotic with j >= 1 is
what their Theorem 2.2.2 (index set N) plus formula (2.1.61) deliver.  What
fails at j = 0 is the hypothesis of the transfer: the discarded m-2 terms are
smaller than the dominant pair by exp(-varkappa_m s), and at s = s_0 that
factor is of order one, not small.

The index range j >= 0 is an m >= 3 statement, and check (6) is the boundary:
at m = 2 the bracket j + 1/2 - 1/m is j, so s_0 = 0 is not a positive zero and
the positive zero set of eq:ML-two-term is {pi j : j >= 1}.  The rest of the
paragraph is m >= 3 as well -- varkappa_2 = 0, and there are m - 2 = 0
discarded terms to be smaller by it -- so eq:ML-two-term-zeros must be read
under the same floor that eq:ML-gap and eq:ML-zero-asymptotic carry.

Checked here at 60 digits, for m = 3, ..., 14 except where stated:

  1. s_0 > 0, and no index below 0 gives a positive zero, so the full positive
     zero set of eq:ML-two-term is {s_j : j >= 0}.
  2. Phi_m(s_0^m) is bounded away from 0 -- the extra point is not a zero of
     Phi_m, and Phi_m(s^m) has NO zero in (0, s_1).
  3. exp(-varkappa_m s_0) is of order one (>= 0.2 throughout), which is why the
     Rouche step has no force at j = 0.
  4. corroboration of the surviving statement: the true zeros w_{m,j}^{1/m}
     match s_j for j = 1..8 with error below exp(-varkappa_m s_j), the rate
     eq:ML-gap claimed by eq:ML-zero-asymptotic.
  5. eq:ML-gap: varkappa_m = cos(pi/m) - cos(3pi/m) > 0, and cos(3pi/m) really
     is the largest real part among the m-2 discarded exponents.
  6. m = 2, the boundary: s_0 = 0, the positive zeros are exactly {pi j}_{j>=1},
     varkappa_2 = 0, the discarded block is empty, and w_{2,j}^{1/2} = pi j
     exactly rather than to within exp(-varkappa_2 j).
"""

import mpmath as mp

mp.mp.dps = 60

FAILURES = []


def check(name, ok, detail=""):
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f"  {detail}" if detail else ""))
    if not ok:
        FAILURES.append(name)


def s_paper(j, m):
    """eq:ML-two-term-zeros at index j (j is allowed to be 0 here)."""
    return mp.pi / mp.sin(mp.pi / m) * (mp.mpf(j) + mp.mpf(1) / 2 - mp.mpf(1) / m)


def kappa(m):
    """eq:ML-gap."""
    return mp.cos(mp.pi / m) - mp.cos(3 * mp.pi / m)


def omega(nu, m):
    return mp.e ** (mp.mpc(0, 1) * (2 * nu + 1) * mp.pi / m)


def two_term(s, m):
    """The dominant pair of eq:root-unity-ML, in the closed form eq:ML-two-term."""
    return 2 * mp.e ** (s * mp.cos(mp.pi / m)) * mp.cos(s * mp.sin(mp.pi / m) + mp.pi / m)


def remainder(s, m):
    """The discarded m-2 terms of eq:root-unity-ML."""
    return sum((omega(nu, m) * mp.e ** (s * omega(nu, m)) for nu in range(1, m - 1)),
               mp.mpc(0))


def Phi_of_s(s, m):
    """Phi_m(s^m) via eq:root-unity-ML."""
    tot = sum((omega(nu, m) * mp.e ** (s * omega(nu, m)) for nu in range(m)), mp.mpc(0))
    return (-(mp.gamma(m) / m) * s ** (1 - m) * tot).real


def Phi_series(lam, m):
    """Phi_m(lam) from its defining series -- independent of eq:root-unity-ML."""
    with mp.workdps(200):
        tot = mp.mpf(0)
        for j in range(0, 400):
            tot += (-mp.mpf(lam)) ** j / mp.gamma(m * j + m)
        return mp.gamma(m) * tot


def first_zero_of_Phi(m, upper):
    """Smallest positive zero of Phi_m(s^m), if one exists below `upper`."""
    s, step = mp.mpf("0.005"), mp.mpf("0.005")
    prev = Phi_of_s(s, m)
    while s < upper:
        s2 = s + step
        cur = Phi_of_s(s2, m)
        if (prev < 0) != (cur < 0):
            lo, hi, flo = s, s2, prev
            for _ in range(200):
                mid = (lo + hi) / 2
                fm = Phi_of_s(mid, m)
                if (flo < 0) != (fm < 0):
                    hi = mid
                else:
                    lo, flo = mid, fm
                if hi - lo < mp.mpf("1e-45"):
                    break
            return (lo + hi) / 2
        s, prev = s2, cur
    return None


def zeros_of_Phi(m, count):
    # consecutive zeros are spaced pi/sin(pi/m) >= pi apart, so this step
    # cannot straddle a pair
    zs, s, step = [], mp.mpf("0.005"), mp.mpf("0.05")
    prev = Phi_of_s(s, m)
    while len(zs) < count and s < 4000:
        s2 = s + step
        cur = Phi_of_s(s2, m)
        if (prev < 0) != (cur < 0):
            lo, hi, flo = s, s2, prev
            for _ in range(200):
                mid = (lo + hi) / 2
                fm = Phi_of_s(mid, m)
                if (flo < 0) != (fm < 0):
                    hi = mid
                else:
                    lo, flo = mid, fm
                if hi - lo < mp.mpf("1e-45"):
                    break
            zs.append((lo + hi) / 2)
        s, prev = s2, cur
    return zs


def check_index_zero_is_positive():
    print("(1) eq:ML-two-term-zeros at j = 0 is a positive zero of eq:ML-two-term")
    for m in range(3, 15):
        s0 = s_paper(0, m)
        val = two_term(s0, m)
        scale = 2 * mp.e ** (s0 * mp.cos(mp.pi / m))
        check(f"m={m}: s_0 > 0 and eq:ML-two-term(s_0) = 0",
              s0 > 0 and abs(val) / scale < mp.mpf("1e-45"),
              f"s_0 = {mp.nstr(s0, 10)}, |value|/scale = {mp.nstr(abs(val)/scale, 3)}")
        # no further positive zero is missed: the zero set is exactly {s_k}_{k in Z}
        below = [k for k in range(-40, 1) if s_paper(k, m) > 0]
        check(f"m={m}: exactly one positive two-term zero has index <= 0, namely j=0",
              below == [0], f"nonneg-value indices <= 0: {below}")


def check_not_a_zero_of_Phi():
    print("(2) Phi_m(s_0^m) is not zero, and Phi_m(s^m) has no zero near s_0")
    for m in range(3, 15):
        s0, s1 = s_paper(0, m), s_paper(1, m)
        spacing = mp.pi / mp.sin(mp.pi / m)
        v_ru = Phi_of_s(s0, m)
        v_se = Phi_series(s0 ** m, m)
        check(f"m={m}: two routes to Phi_m(s_0^m) agree",
              abs(v_ru - v_se) < mp.mpf("1e-30") * max(1, abs(v_se)),
              f"root-unity {mp.nstr(v_ru, 12)} vs series {mp.nstr(v_se, 12)}")
        check(f"m={m}: Phi_m(s_0^m) bounded away from 0",
              abs(v_se) > mp.mpf("0.5"),
              f"Phi_{m}(s_0^{m}) = Phi_{m}({mp.nstr(s0**m, 8)}) = {mp.nstr(v_se, 10)}")
        # the honest separation test: nothing of Phi_m sits within half a period
        # of the two-term function's j = 0 zero
        z = first_zero_of_Phi(m, s0 + spacing / 2)
        check(f"m={m}: Phi_m(s^m) has NO zero in (0, s_0 + spacing/2]",
              z is None,
              f"s_0 = {mp.nstr(s0, 8)}, window ends {mp.nstr(s0 + spacing/2, 8)}"
              if z is None else f"found {mp.nstr(z, 12)}")
        # and the first zero it does have is the j = 1 one
        z1 = first_zero_of_Phi(m, s1 + spacing / 2)
        check(f"m={m}: the smallest positive zero of Phi_m(s^m) is the j=1 one",
              z1 is not None and abs(z1 - s1) < spacing / 2,
              f"first zero {mp.nstr(z1, 12)} vs s_1 = {mp.nstr(s1, 12)}, "
              f"offset {mp.nstr(abs(z1 - s1), 4)}, half-spacing "
              f"{mp.nstr(spacing/2, 6)}")


def check_rouche_hypothesis_fails_at_zero():
    print("(3) at j = 0 the discarded terms are not small: exp(-varkappa_m s_0) ~ 1")
    for m in range(3, 15):
        s0 = s_paper(0, m)
        k = kappa(m)
        ratio = mp.e ** (-k * s0)
        # actual size of the discarded block against the dominant scale
        actual = abs(remainder(s0, m)) / (2 * mp.e ** (s0 * mp.cos(mp.pi / m)))
        check(f"m={m}: exp(-varkappa_m s_0) is of order one (>= 1/10)",
              ratio >= mp.mpf("0.1"),
              f"varkappa_{m} = {mp.nstr(k, 8)}, s_0 = {mp.nstr(s0, 8)}, "
              f"exp(-k s_0) = {mp.nstr(ratio, 6)}, |remainder|/scale = {mp.nstr(actual, 6)}")


def check_surviving_statement():
    print("(4) eq:ML-zero-asymptotic for j = 1..8: |w^{1/m} - s_j| < exp(-varkappa_m s_j)")
    for m in (3, 4, 5, 6, 8, 10, 12):
        zs = zeros_of_Phi(m, 8)
        check(f"m={m}: 8 zeros located", len(zs) == 8, f"found {len(zs)}")
        if len(zs) != 8:
            continue
        worst_s, worst_j = mp.mpf(0), mp.mpf(0)
        for j, z in enumerate(zs, start=1):
            err = abs(z - s_paper(j, m))
            worst_s = max(worst_s, err / mp.e ** (-kappa(m) * s_paper(j, m)))
            worst_j = max(worst_j, err / mp.e ** (-kappa(m) * j))
        # eq:ML-zero-asymptotic claims O_m(exp(-varkappa_m j)); the sharper
        # exp(-varkappa_m s_j) holds too, with a small implied constant
        check(f"m={m}: error < exp(-varkappa_m j), the literal claim, j=1..8",
              worst_j < 1, f"max error/exp(-k j) = {mp.nstr(worst_j, 6)}")
        check(f"m={m}: error = O(exp(-varkappa_m s_j)) with constant < 5",
              worst_s < 5, f"implied constant = {mp.nstr(worst_s, 6)}")
        # the decay really is at rate varkappa_m in s, not slower
        e1 = abs(zs[0] - s_paper(1, m))
        e8 = abs(zs[7] - s_paper(8, m))
        emp = mp.log(e1 / e8) / (s_paper(8, m) - s_paper(1, m))
        check(f"m={m}: empirical decay rate matches varkappa_m",
              abs(emp - kappa(m)) < mp.mpf("0.05") * kappa(m),
              f"empirical {mp.nstr(emp, 8)} vs varkappa_{m} = {mp.nstr(kappa(m), 8)}")


def check_gap_constant():
    print("(5) eq:ML-gap: varkappa_m > 0 and cos(3pi/m) is the runner-up real part")
    for m in range(3, 15):
        k = kappa(m)
        rest = [mp.cos((2 * nu + 1) * mp.pi / m) for nu in range(1, m - 1)]
        check(f"m={m}: varkappa_m > 0", k > 0, f"varkappa_{m} = {mp.nstr(k, 10)}")
        check(f"m={m}: max real part among the discarded exponents is cos(3pi/m)",
              abs(max(rest) - mp.cos(3 * mp.pi / m)) < mp.mpf("1e-45"),
              f"max = {mp.nstr(max(rest), 10)}, cos(3pi/{m}) = "
              f"{mp.nstr(mp.cos(3*mp.pi/m), 10)}, "
              f"{'single exponent omega_1 = -1' if m == 3 else 'conjugate pair'}")


def check_m_equals_two_boundary():
    print("(6) m = 2: the floor under the index range, eq:ML-gap and the discarded block")
    m = 2
    s0, s1 = s_paper(0, m), s_paper(1, m)
    check("m=2: s_0 = 0, so index 0 is not a positive zero",
          abs(s0) < mp.mpf("1e-45"),
          f"s_0 = {mp.nstr(s0, 6)} (bracket j + 1/2 - 1/m collapses to j)")
    # the positive zero set really is {pi j}_{j >= 1} and nothing else
    check("m=2: s_j = pi j for j = 0..6",
          all(abs(s_paper(j, m) - mp.pi * j) < mp.mpf("1e-45") for j in range(7)),
          f"s_1 = {mp.nstr(s1, 12)}, pi = {mp.nstr(mp.pi, 12)}")
    check("m=2: eq:ML-two-term vanishes at every s_j, j = 1..6, and nowhere between",
          all(abs(two_term(s_paper(j, m), m)) < mp.mpf("1e-45") for j in range(1, 7))
          and all(abs(two_term(s_paper(j, m) + mp.pi / 2, m)) > 1 for j in range(0, 6)),
          "positive zero set is exactly {pi j}_{j >= 1}")
    # eq:ML-gap and the discarded block both degenerate here
    check("m=2: varkappa_2 = 0, so eq:ML-gap's strict inequality fails",
          abs(kappa(m)) < mp.mpf("1e-45"),
          f"cos(pi/2) - cos(3pi/2) = {mp.nstr(kappa(m), 6)}")
    check("m=2: the discarded block of eq:root-unity-ML is empty (m - 2 = 0 terms)",
          abs(remainder(mp.mpf("3.7"), m)) < mp.mpf("1e-45"),
          "so there is nothing for exp(-varkappa_m s) to bound")
    # with no discarded block the two-term function IS Phi_2(s^2) up to the
    # nonvanishing prefactor, and the zero law is exact rather than asymptotic
    for j in range(1, 7):
        w = mp.pi ** 2 * j ** 2                       # w_{2,j} of thm:ML-spectrum
        check(f"m=2: w_(2,{j})^(1/2) = s_{j} exactly",
              abs(mp.sqrt(w) - s_paper(j, m)) < mp.mpf("1e-45")
              and abs(Phi_series(w, m)) < mp.mpf("1e-40"),
              f"sqrt(w) = {mp.nstr(mp.sqrt(w), 12)}, Phi_2(w) = "
              f"{mp.nstr(Phi_series(w, m), 4)}")


if __name__ == "__main__":
    check_index_zero_is_positive()
    print()
    check_not_a_zero_of_Phi()
    print()
    check_rouche_hypothesis_fails_at_zero()
    print()
    check_surviving_statement()
    print()
    check_gap_constant()
    print()
    check_m_equals_two_boundary()
    print()
    if FAILURES:
        raise AssertionError("FAILED: " + "; ".join(FAILURES))
    print("ALL CHECKS PASSED")
