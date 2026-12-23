#!/usr/bin/env python3
r"""Paper section 9 (`sec:bands`), `prop:two-cluster`, `lem:edge-normal-form`,
`eq:two-cluster`, `eq:edge-theta`, `eq:edge-uniformizer`, `eq:edge-morse`,
`eq:edge-analytic`, `eq:Cpm`, `eq:beta-shift`, `eq:sinc-upper`, `eq:root-upper`.

Checks every identity `EdreiClass/TwoCluster.lean` states, on an exact edge model in which
the Morse coordinate is available in closed form, so that each claim is evaluated rather
than approximated:

    f(t) = m + kappa (t - tau)^2,   m = 1 - 1/pc,   f''(tau) = 2 kappa,
    psi(u) = tau + u,               f(psi(u)) = m + kappa u^2,
    p(u)   = 1/(1/pc - kappa u^2),
    g(t)   = t^{-k} prod_{nu<k} (t - t_nu)^2,
    A_+(u) = W g(psi(u)) / (p(u) f'(psi(u))),
    R_+(u) = R_I psi(u),            R_I = prod_{nu<k} t_nu,
    D_n(u) = A_+(u) R_+(u)^{-n} + A_+(-u) R_+(-u)^{-n}.

The model has no remainder, so `eq:two-cluster` holds with error zero and every deviation
measured below is the genuine `O(1/n)` of the microscopic limit.

Lean declarations checked: `divSine`, `divSine_neg`, `two_cluster_eq_divSine`,
`edgeProfileFn`, `hasDerivAt_edgeProfileFn`, `tendsto_zero_of_nat_mul`,
`tendsto_nat_mul_sub_of_hasDerivAt`, `tendsto_edgeRatio`,
`tendsto_edgeRatio_edgeProfile`, `edgeTheta`, `edgeTheta_neg`,
`two_mul_I_mul_edgeTheta`, `edgeTheta_eq_im`, `hasDerivAt_edgeTheta`,
`exists_edgeInverse`, `edgeParam`, `edgeParam_neg`, `edgeParam_level`, `edgeParam_sub`,
`scaleConst_div_pi_sq`, `tendsto_nat_sq_mul_edgeParam`, `amplitude_mul_eq`,
`tendsto_rem_of_geometric`, `tendsto_rem_div_divSine_zero`,
`tendsto_div_add_of_negligible`, `tendsto_edgeRatio_of_twoCluster`.
"""

from mpmath import mp, mpf, mpc, exp, log, sqrt, sin, pi, diff, findroot, tan

mp.dps = 60

I = mpc(0, 1)

# ---------------------------------------------------------------- the edge model

TAU = mpf('1.3')
KAPPA = mpf('0.7')
PC = mpf('0.4')
K = 3
INNER = [mpf('0.3'), mpf('-0.5')]          # the k-1 inner selected branches
R_I = INNER[0] * INNER[1]
W = mpf(1)

M_LEVEL = 1 - 1 / PC
C_EDGE = pi ** 2 / 2 * PC ** 2 * (2 * KAPPA) * TAU ** 2      # eq:Cpm
BETA = None                                                   # filled in below


def f(t):
    return M_LEVEL + KAPPA * (t - TAU) ** 2


def fprime(t):
    return 2 * KAPPA * (t - TAU)


def psi(u):
    return TAU + u


def g(t):
    out = t ** (-K)
    for tn in INNER:
        out *= (t - tn) ** 2
    return out


def p_of_u(u):
    return 1 / (1 / PC - KAPPA * u ** 2)


def amp_plus(u):
    return W * g(psi(u)) / (p_of_u(u) * fprime(psi(u)))


def R_plus(u):
    return R_I * psi(u)


def Lg(u):
    """A branch of log R_+ in the Morse coordinate."""
    return log(mpc(R_I)) + log(mpc(psi(u)))


def D_n(u, n):
    return amp_plus(u) * R_plus(u) ** (-n) + amp_plus(-u) * R_plus(-u) ** (-n)


def D_n_edge(n):
    """`D_n` at the edge itself, where both amplitudes are separately singular.

    Only the sum extends; its value is `W H'(0)/(kappa p_*)` with
    `H(u) = g(psi(u)) R_+(u)^{-n}`.
    """
    H = lambda u: g(psi(u)) * R_plus(u) ** (-n)
    return W * diff(H, mpf(0)) / (KAPPA * PC)


def theta_of_u(u):
    """eq:edge-theta, on the branch of `Lg` above."""
    return (Lg(u) - Lg(-u)) / (2 * I)


def u_of_lam(lam, n):
    """The Morse coordinate at the edge scaling `p = p_* - lam/n^2`."""
    pn = PC - mpf(lam) / mpf(n) ** 2
    return sqrt(mpc((1 / PC - 1 / pn) / KAPPA))


def divSine(Phi, th):
    if th == 0:
        return -2 * I * diff(Phi, mpc(0))
    return (Phi(th) - Phi(-th)) / (I * th)


def check(name, ok, detail=""):
    assert ok, f"FAIL {name}: {detail}"


# ------------------------------------------------- 1. divSine: evenness, removability

def test_divSine():
    Phi = lambda z: (1 + 2 * z + z ** 3) * exp(-3 * z)
    for th in [mpc('0.31', '0.17'), mpc('-0.4', '0.05'), mpf('0.22')]:
        check("divSine_neg", abs(divSine(Phi, -th) - divSine(Phi, th)) < mpf('1e-45'),
              f"theta={th}")
    # the removable value is the limit
    lim = divSine(Phi, mpf(0))
    near = divSine(Phi, mpf('1e-20'))
    check("divSine removable value", abs(lim - near) < mpf('1e-35'),
          f"{lim} vs {near}")


# ------------------------- 2. two_cluster_eq_divSine: eq:two-cluster -> eq:edge-analytic

def test_two_cluster_identity():
    Amp = lambda z: (2 - z + 3 * z ** 2) / (1 + z ** 2)
    P = lambda z: exp(-5 * z) * (1 + z)
    Phi = lambda z: I * z * Amp(z) * P(z)
    for th in [mpc('0.13', '0.09'), mpf('-0.27'), mpc('0.05', '-0.4')]:
        lhs = Amp(th) * P(th) + Amp(-th) * P(-th)
        rhs = divSine(Phi, th)
        check("two_cluster_eq_divSine", abs(lhs - rhs) < mpf('1e-45'),
              f"theta={th}: {lhs} vs {rhs}")


# --------------------------------------- 3. the model realizes eq:two-cluster exactly

def test_model_is_two_cluster():
    """`D_n` in the model is literally the two-cluster sum, and equals the divided sine
    of `Phi_n(theta) = A(theta) R_+(theta)^{-n}` with `A(theta) = i theta A_+`."""
    for n in [8, 17]:
        for u in [mpc(0, '0.06'), mpc(0, '-0.09'), mpf('0.05')]:
            th = theta_of_u(u)
            # A and R_+ read as functions of theta, through the local inverse u(theta)
            uof = lambda z: findroot(lambda w: theta_of_u(w) - z, mpc(z) * TAU * I)
            A = lambda z: I * z * amp_plus(uof(z)) if z != 0 else None
            Phi = lambda z: A(z) * exp(-mpf(n) * Lg(uof(z)))
            lhs = D_n(u, n)
            rhs = (Phi(th) - Phi(-th)) / (I * th)
            check("model = divSine of the edge profile",
                  abs(lhs - rhs) / abs(lhs) < mpf('1e-30'),
                  f"n={n}, u={u}: {lhs} vs {rhs}")


# -------------------------------------------------- 4. edgeParam: eq:edge-morse

def test_edgeParam():
    for u in [mpf('0.11'), mpc(0, '0.23'), mpc('0.07', '-0.13')]:
        # the level equation, exactly
        check("edgeParam_level", abs(f(psi(u)) - (1 - 1 / p_of_u(u))) < mpf('1e-45'),
              f"u={u}")
        # evenness
        check("edgeParam_neg", abs(p_of_u(-u) - p_of_u(u)) < mpf('1e-45'), f"u={u}")
        # the exact Morse form
        lhs = p_of_u(u) - PC
        rhs = PC ** 2 * KAPPA * u ** 2 / (1 - PC * KAPPA * u ** 2)
        check("edgeParam_sub", abs(lhs - rhs) < mpf('1e-45'), f"u={u}: {lhs} vs {rhs}")
    # `n^2 (p_* - p(u_n)) -> -p_*^2 kappa M^2` for `n u_n -> M`
    M = mpc('0.3', '0.8')
    errs = []
    for n in [100, 400, 1600]:
        u = M / mpf(n)
        val = mpf(n) ** 2 * (PC - p_of_u(u))
        errs.append(abs(val - (-(PC ** 2 * KAPPA * M ** 2))))
    check("tendsto_nat_sq_mul_edgeParam", errs[0] > errs[1] > errs[2] and errs[2] < mpf('1e-6'),
          f"errors {errs}")


# --------------------------------------------------- 5. eq:Cpm and its Morse reading

def test_scaleConst():
    lhs = C_EDGE / pi ** 2
    rhs = PC ** 2 * KAPPA * TAU ** 2                    # p_*^2 kappa tau^2
    check("scaleConst_div_pi_sq", abs(lhs - rhs) < mpf('1e-45'), f"{lhs} vs {rhs}")


# ------------------------------------- 6. edgeTheta: oddness, derivative, normalization

def test_edgeTheta():
    for u in [mpf('0.09'), mpc('0.05', '0.11'), mpc(0, '0.2')]:
        check("edgeTheta_neg", abs(theta_of_u(-u) + theta_of_u(u)) < mpf('1e-45'), f"u={u}")
        check("two_mul_I_mul_edgeTheta",
              abs(2 * I * theta_of_u(u) - (Lg(u) - Lg(-u))) < mpf('1e-45'), f"u={u}")
    # theta'(0) = Lg'(0)/i, with Lg'(0) = psi'(0)/psi(0) = 1/tau
    lprime = diff(Lg, mpc(0))
    check("Lg'(0)", abs(lprime - 1 / TAU) < mpf('1e-40'), f"{lprime}")
    tprime = diff(theta_of_u, mpc(0))
    check("hasDerivAt_edgeTheta", abs(tprime - lprime / I) < mpf('1e-40'),
          f"{tprime} vs {lprime / I}")
    # the normalization: in the theta coordinate, d(log R_+)/d(theta) at the edge is i
    uof = lambda z: findroot(lambda w: theta_of_u(w) - z, mpc(z) * TAU * I)
    dnorm = diff(lambda z: Lg(uof(z)), mpc(0))
    check("exists_edgeInverse normalization", abs(dnorm - I) < mpf('1e-25'),
          f"d(Lg o uof)(0) = {dnorm}, expected i")
    # eq:edge-uniformizer: t_pm = tau(1 pm i theta + a theta^2 + O(theta^3)) with
    # a = tau f'''(tau)/(6 f''(tau)) = 0 here, so psi(u(theta)) = tau(1 + i theta) + O(theta^3)
    for th in [mpf('0.02'), mpf('0.01')]:
        dev = abs(psi(uof(th)) - TAU * (1 + I * th))
        check("eq:edge-uniformizer", dev < 3 * abs(th) ** 3,
              f"theta={th}: deviation {dev}")
    # Theta = Theta_* + theta on the band side (edgeTheta_eq_im)
    y = mpf('0.13')
    u = I * y
    lhs = theta_of_u(u)
    rhs = Lg(u).imag - Lg(mpf(0)).imag
    check("edgeTheta_eq_im", abs(lhs - rhs) < mpf('1e-40'), f"{lhs} vs {rhs}")


# ----------------------------------- 7. amplitude_mul_eq: the residue-denominator zero

def test_amplitude():
    for u in [mpf('0.07'), mpc('0.03', '-0.09')]:
        lhs = u * (W * g(psi(u)) / (p_of_u(u) * fprime(psi(u))))
        rhs = W * g(psi(u)) * diff(psi, u) / (2 * KAPPA * p_of_u(u))
        check("amplitude_mul_eq", abs(lhs - rhs) < mpf('1e-40'), f"u={u}: {lhs} vs {rhs}")
    # A(theta) = i theta A_+ has a finite nonzero limit at the edge
    uof = lambda z: findroot(lambda w: theta_of_u(w) - z, mpc(z) * TAU * I)
    vals = [I * th * amp_plus(uof(th)) for th in [mpf('1e-3'), mpf('1e-4'), mpf('1e-5')]]
    predicted = diff(Lg, mpc(0)) * W * g(TAU) * mpf(1) / (2 * KAPPA * PC)
    devs = [abs(v - predicted) for v in vals]
    check("A(0) from the extension, first order in theta",
          all(mpf('8') < a / b < mpf('12') for a, b in zip(devs, devs[1:]))
          and devs[-1] < mpf('1e-4'),
          f"{devs} against {predicted}")
    check("A(0) != 0", abs(predicted) > mpf('1e-6'), f"{predicted}")


# --------------------------------- 8. eq:beta-shift, and the divided sine at lambda = 0

def test_beta_shift():
    global BETA
    beta_g = -TAU * diff(g, TAU) / g(TAU)
    beta_paper = K - 2 * TAU * sum(1 / (TAU - tn) for tn in INNER)   # f''' = 0 here
    check("eq:beta-shift", abs(beta_g - beta_paper) < mpf('1e-35'),
          f"{beta_g} vs {beta_paper}")
    BETA = beta_g
    # D_n at the edge is proportional to (n + beta), exactly
    for n in [10, 25, 60]:
        lhs = D_n_edge(n)
        rhs = -W * R_I ** (-n) * TAU ** (-n) * g(TAU) / (KAPPA * PC * TAU) * (mpf(n) + BETA)
        check("divSine at lambda=0 is proportional to n + beta",
              abs(lhs - rhs) / abs(lhs) < mpf('1e-35'), f"n={n}: {lhs} vs {rhs}")


# ----------------------------------------------------- 9. eq:sinc-upper, the headline

def sinc(x):
    return 1 if x == 0 else sin(x) / x


def test_sinc_limit():
    for lam in [mpf('0.5'), mpf('2.0'), mpf('7.0')]:
        target = sinc(pi * sqrt(lam / C_EDGE))
        errs = []
        for n in [200, 400, 800, 1600]:
            u = u_of_lam(lam, n)
            ratio = D_n(u, n) / D_n_edge(n)
            check("ratio is real on the band side", abs(ratio.imag) < mpf('1e-25'),
                  f"lam={lam}, n={n}: {ratio}")
            errs.append(abs(ratio.real - target))
        check("tendsto_edgeRatio decreasing", all(a > b for a, b in zip(errs, errs[1:])),
              f"lam={lam}: {errs}")
        check("tendsto_edgeRatio rate O(1/n)",
              all(mpf('1.6') < a / b < mpf('2.6') for a, b in zip(errs, errs[1:])),
              f"lam={lam}: ratios {[a / b for a, b in zip(errs, errs[1:])]}")
        check("tendsto_edgeRatio_edgeProfile", errs[-1] < mpf('1e-2'),
              f"lam={lam}: final error {errs[-1]}")
    # n theta_n -> pi sqrt(lam/C), which is the L of `tendsto_edgeRatio`
    lam = mpf('2.0')
    L = pi * sqrt(lam / C_EDGE)
    devs = []
    for n in [200, 800, 3200]:
        th = theta_of_u(u_of_lam(lam, n))
        devs.append(abs(mpf(n) * th - L))
    check("n theta_n -> pi sqrt(lam/C)", devs[0] > devs[1] > devs[2] and devs[2] < mpf('1e-4'),
          f"{devs}")


# ------------------------------------------- 10. eq:root-upper, including the beta shift

def test_root_upper():
    """The `j`-th zero of `D_n` below the edge sits at `p_* - j^2 C/(n+beta)^2`.

    The shift is what this measures: dropping `beta` leaves an `O(n^{-3})` error, keeping
    it leaves `O(n^{-4})`, so the two are separated by their rates and not by one value.
    """
    def Dreal(y, n):
        """Normalized by the edge value, so the root search runs at scale 1 rather than
        at the `|R_+(0)|^{-n}` of the raw determinant."""
        return (D_n(I * y, n) / D_n_edge(n)).real

    for j in [1, 2]:
        errs_shift, errs_noshift = [], []
        for n in [120, 240, 480, 960]:
            # bracket the j-th zero by the two half-way phase points of eq:edge-sine,
            # which is the pair `p_1, p_2` of `lem:edge-zeros`
            thlo = (mpf(j) - mpf(1) / 2) * pi / (mpf(n) + BETA)
            thhi = (mpf(j) + mpf(1) / 2) * pi / (mpf(n) + BETA)
            ylo, yhi = TAU * tan(thlo), TAU * tan(thhi)
            check("lem:edge-zeros sign change",
                  Dreal(ylo, n) * Dreal(yhi, n) < 0, f"j={j}, n={n}")
            y = findroot(lambda t: Dreal(t, n), (ylo, yhi), solver='bisect',
                         tol=mpf('1e-50'))
            gap = PC - p_of_u(I * y)
            pred_shift = mpf(j) ** 2 * C_EDGE / (mpf(n) + BETA) ** 2
            pred_plain = mpf(j) ** 2 * C_EDGE / mpf(n) ** 2
            errs_shift.append(abs(gap - pred_shift))
            errs_noshift.append(abs(gap - pred_plain))
        check("eq:root-upper with the beta shift is sharper",
              all(a < b for a, b in zip(errs_shift, errs_noshift)),
              f"j={j}: {errs_shift} vs {errs_noshift}")
        rate_shift = [a / b for a, b in zip(errs_shift, errs_shift[1:])]
        rate_plain = [a / b for a, b in zip(errs_noshift, errs_noshift[1:])]
        check("shifted error is O(n^-4)",
              all(mpf('13') < r < mpf('20') for r in rate_shift),
              f"j={j}: halving ratios {rate_shift} (expected about 16)")
        check("unshifted error is only O(n^-3)",
              all(mpf('6') < r < mpf('10') for r in rate_plain),
              f"j={j}: halving ratios {rate_plain} (expected about 8)")


# ----------------------------------------- 11. the remainder of eq:two-cluster drops out

def test_remainder():
    """`tendsto_rem_of_geometric` and `tendsto_rem_div_divSine_zero`: an
    `O(q^n |R_+(0)|^{-n})` remainder is negligible against the divided sine at the edge,
    which is of size `n |R_+(0)|^{-n}`."""
    q = mpf('0.8')
    Kc = mpf('3.0')
    for n in [50, 100, 200, 400]:
        E = R_plus(mpf(0)) ** (-n)
        rem = Kc * q ** n * E                      # a worst-case remainder
        ratio = abs(rem / D_n_edge(n))
        if n == 50:
            prev = ratio
        else:
            check("remainder/divSine decreasing", ratio < prev, f"n={n}")
            prev = ratio
    check("remainder is negligible", prev < mpf('1e-30'), f"final {prev}")


def main():
    test_divSine()
    test_two_cluster_identity()
    test_model_is_two_cluster()
    test_edgeParam()
    test_scaleConst()
    test_edgeTheta()
    test_amplitude()
    test_beta_shift()
    test_sinc_limit()
    test_root_upper()
    test_remainder()
    print("verify_lean_two_cluster: PASS")


if __name__ == "__main__":
    main()
