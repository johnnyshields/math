r"""Paper section 9 (Generic bi-infinite bands and two sinc edges) -- lem:edge-normal-form.

The third-order data of the edge normal form, which `verify_edge_uniformizer_expansion.py`
derives symbolically and the Lean module `EdreiClass.EdgeResidues` proves.  Checked here on
the concrete symbol of eq:fAC,

    A(t) = e^{-gamma t} prod_i (1 - alpha_i t),   C(t) = prod_j (1 + beta_j t),   f = A/C,

with R(z) = -z f'(z)/f(z) the Pick function of eq:PickR.

(1) pickDeriv2:   R''(z) = 2 sum_i alpha_i^2/(1-alpha_i z)^3 - 2 sum_j beta_j^2/(1+beta_j z)^3.
    Note R'' does not involve gamma: the exponential contributes the linear term gamma z to
    R, which survives one differentiation and not two.

(2) iteratedDeriv_two_symbolF (already in the tree, rechecked as the base case):
        f''(tau) = -f(tau) R'(tau)/tau        at a critical point.

(3) iteratedDeriv_three_symbolF (new):
        f'''(tau) = -f(tau) (tau R''(tau) - 2 R'(tau))/tau^2   at a critical point.

(4) morse_deriv_one_sq and morse_deriv_two.  With psi the Morse inverse of
    Confluence.exists_morse_inverse -- f(psi(u)) = f(tau) + kappa u^2, psi(0) = tau --
        f''(tau) psi'(0)^2 = 2 kappa,
        psi''(0) = -f'''(tau) psi'(0)^2/(3 f''(tau)).

(5) edgeCubic_eq: the cubic coefficient of eq:edge-uniformizer, read in the Morse
    coordinate as a = -tau psi''(0)/(2 psi'(0)^2), equals tau f'''(tau)/(6 f''(tau)).

(6) innerLogDeriv_eq: for g(t) = t^{-k} prod_nu (t - t_nu)^2,
        tau g'(tau)/g(tau) = -k + 2 tau sum_nu 1/(tau - t_nu).

Every claim is an assert.  Arbitrary precision (mpmath); derivatives by mp.diff, which is
exact to working precision on these analytic functions.
"""

import mpmath as mp

mp.mp.dps = 40

CASES = [
    # (gamma, alphas, betas)
    (mp.mpf(0), ["1", "0.5", "0.25"], ["0.9", "0.3"]),
    (mp.mpf("0.7"), ["2", "1", "0.4"], ["1.3", "0.6", "0.05"]),
    (mp.mpf(2), ["3", "0.8"], ["0.7"]),
    (mp.mpf("0.25"), ["1.5", "0.9", "0.35", "0.1"], ["2.2", "0.45"]),
]

TOL = mp.mpf(10) ** (-20)


def make(gamma, alphas, betas):
    al = [mp.mpf(a) for a in alphas]
    be = [mp.mpf(b) for b in betas]

    def A(t):
        out = mp.exp(-gamma * t)
        for a in al:
            out *= 1 - a * t
        return out

    def C(t):
        out = mp.mpf(1)
        for b in be:
            out *= 1 + b * t
        return out

    def f(t):
        return A(t) / C(t)

    def R(z):
        out = gamma * z
        for a in al:
            out += a * z / (1 - a * z)
        for b in be:
            out += b * z / (1 + b * z)
        return out

    def Rp(z):
        out = gamma
        for a in al:
            out += a / (1 - a * z) ** 2
        for b in be:
            out += b / (1 + b * z) ** 2
        return out

    def Rpp(z):
        out = mp.mpf(0)
        for a in al:
            out += 2 * a ** 2 / (1 - a * z) ** 3
        for b in be:
            out -= 2 * b ** 2 / (1 + b * z) ** 3
        return out

    return al, be, A, C, f, R, Rp, Rpp


def critical_points(R, al, be):
    """Real critical points of f, one in each zero gap and each pole gap.

    Located as zeros of the Pick function R = -z f'/f rather than of f' directly:
    R is a bounded rational function on each gap interior, while f' blows up at a pole.
    """
    xs = sorted(1 / a for a in al)
    ys = sorted(1 / b for b in be)
    taus = []
    dl = mp.mpf(10) ** (-3)

    def bracket(lo, hi, sign):
        a = sign * (lo + dl * (hi - lo))
        b = sign * (hi - dl * (hi - lo))
        a, b = min(a, b), max(a, b)
        assert R(a) * R(b) < 0, (a, b, R(a), R(b))
        return mp.findroot(R, (a, b), solver='bisect', tol=mp.mpf(10) ** (-60),
                           maxsteps=400)

    for lo, hi in zip(xs, xs[1:]):
        taus.append(bracket(lo, hi, 1))
    for lo, hi in zip(ys, ys[1:]):
        taus.append(bracket(lo, hi, -1))
    return taus


for gamma, alphas, betas in CASES:
    al, be, A, C, f, R, Rp, Rpp = make(gamma, alphas, betas)

    # --- (1) R, R', R'' against numerical differentiation -----------------
    for z in [mp.mpf("0.13"), mp.mpf("-0.37"), mp.mpc("0.2", "0.11")]:
        assert abs(R(z) - (-z * mp.diff(f, z) / f(z))) < TOL, ("R", z)
        assert abs(Rp(z) - mp.diff(R, z)) < TOL, ("R'", z)
        assert abs(Rpp(z) - mp.diff(R, z, 2)) < TOL, ("R''", z)

    taus = critical_points(R, al, be)
    assert taus, (alphas, betas)

    for tau in taus:
        fp = mp.diff(f, tau)
        assert abs(fp) < mp.mpf(10) ** (-15), ("critical", tau, fp)
        f2 = mp.diff(f, tau, 2)
        f3 = mp.diff(f, tau, 3)
        ft = f(tau)

        # --- (2) f''(tau) = -f R'/tau ------------------------------------
        assert abs(f2 - (-(ft * Rp(tau)) / tau)) < mp.mpf(10) ** (-15), ("f2", tau)

        # --- (3) f'''(tau) = -f (tau R'' - 2R')/tau^2 --------------------
        want3 = -(ft * (tau * Rpp(tau) - 2 * Rp(tau))) / tau ** 2
        assert abs(f3 - want3) < mp.mpf(10) ** (-13), ("f3", tau, f3, want3)

        # --- (4) the Morse inverse psi ----------------------------------
        kappa = f2 / 2

        def psi(u, tau=tau, ft=ft, kappa=kappa, f=f):
            """Local inverse of f(t) = f(tau) + kappa u^2 with psi(0) = tau."""
            if u == 0:
                return tau
            # the branch through tau: Newton from the quadratic approximation
            return mp.findroot(lambda t: f(t) - (ft + kappa * u ** 2), tau + u)

        h = mp.mpf(10) ** (-8)
        psi1 = mp.diff(psi, 0, 1, h=h)
        psi2 = mp.diff(psi, 0, 2, h=h)
        # psi'(0) = 1 by the normalization of exists_morse_inverse
        assert abs(psi1 - 1) < mp.mpf(10) ** (-6), ("psi'", tau, psi1)
        # f''(tau) psi'(0)^2 = 2 kappa
        assert abs(f2 * psi1 ** 2 - 2 * kappa) < mp.mpf(10) ** (-6), ("morse1", tau)
        # psi''(0) = -f'''(tau) psi'(0)^2/(3 f''(tau))
        want_psi2 = -(f3 * psi1 ** 2) / (3 * f2)
        assert abs(psi2 - want_psi2) < mp.mpf(10) ** (-4) * max(1, abs(want_psi2)), \
            ("morse2", tau, psi2, want_psi2)

        # --- (5) the cubic coefficient ----------------------------------
        a_morse = -(tau * psi2) / (2 * psi1 ** 2)
        a_closed = tau * f3 / (6 * f2)
        assert abs(a_morse - a_closed) < mp.mpf(10) ** (-4) * max(1, abs(a_closed)), \
            ("edgeCubic", tau, a_morse, a_closed)

        # the paper's own reduction, exactly
        assert abs((tau * f3 / (2 * f2) - a_closed) - tau * f3 / (3 * f2)) < TOL

    print(f"gamma={gamma}, a={len(al)}, b={len(be)}: "
          f"{len(taus)} critical points, (1)-(5) OK")

# --- (6) the inner-cluster logarithmic derivative -------------------------
INNER = [
    (3, [mp.mpf("0.2"), mp.mpf("-0.5")], mp.mpf("1.3")),
    (5, [mp.mpf("0.1"), mp.mpf("0.9"), mp.mpf("-2.0"), mp.mpf("0.33")], mp.mpf("-0.7")),
    (1, [], mp.mpf("2.5")),
    (7, [mp.mpc("0.3", "0.4"), mp.mpc("0.3", "-0.4")], mp.mpf("0.8")),
]
for k, ts, tau in INNER:
    def g(w, k=k, ts=ts):
        out = mp.mpf(1)
        for tv in ts:
            out *= (w - tv) ** 2
        return out / w ** k

    lhs = tau * mp.diff(g, tau) / g(tau)
    rhs = -mp.mpf(k) + 2 * tau * sum((tau - tv) ** -1 for tv in ts)
    assert abs(lhs - rhs) < mp.mpf(10) ** (-15), (k, ts, tau, lhs, rhs)

print("(6) inner-cluster logarithmic derivative: OK")
print("ALL PASS")
