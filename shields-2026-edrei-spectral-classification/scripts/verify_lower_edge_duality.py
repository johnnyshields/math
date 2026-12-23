r"""Paper section 9 (Generic bi-infinite bands and two sinc edges) -- thm:two-sinc,
eq:root-lower, and section 4 (Exact exterior Edrei duality) -- eq:dual-symbol.

The lower edge is obtained from the upper by exterior duality, and this checks the four
statements the Lean module `EdreiClass.LowerEdge` proves.

(0) The dual symbol of eq:fAC is again of the form eq:fAC, with the two parameter families
    swapped:  f(t) = e^{-g t} prod(1-a_i t)/prod(1+b_j t)  ==>
              f^v(t) = 1/f(-t) = e^{-g t} prod(1-b_j t)/prod(1+a_i t).
    So gamma is fixed and alpha <-> beta.  (Not a Lean statement; it is what makes the
    transport a statement about the same class, and it fixes what "the dual" is here.)

(1) iteratedDeriv_two_dualSymbol / iteratedDeriv_three_dualSymbol.  At a critical point tau
    of f with f(tau) != 0,
        (f^v)''(-tau)  = -f''(tau)/f(tau)^2,
        (f^v)'''(-tau) =  f'''(tau)/f(tau)^2,
    and (f^v)'(-tau) = 0.

(2) scaleConst_duality:  C_{k,-}^f = C_{k,+}^{f^v}.  With p_* = 1/(1-f(tau)),
        C_{k,-}^f     = -(pi^2/2) p_*^2 f''(tau) tau^2,
        C_{k,+}^{f^v} =  (pi^2/2) (1-p_*)^2 (f^v)''(-tau) tau^2,
    equal because (1-p_*)^2/f(tau)^2 = p_*^2.

(3) betaShift_duality:  beta_{k,-}^f = beta_{k,+}^{f^v}, for
        beta = k + tau f'''/(3 f'') - 2 tau sum_nu 1/(tau - t_nu),
    with the dual data (-tau, -f''/c^2, f'''/c^2, -t_nu) and c = f(tau).

(4) root_lower_of_root_upper: the index and endpoint reflection
        rho_{n,j}^f = 1 - rho_{n,n-k+1-j}^{f^v},   p_{k,-}^f = 1 - p_{k,+}^{f^v}
    give the identity
        rho_{n,n-k+1-j}^f - p_{k,-}^f = p_{k,+}^{f^v} - rho_{n,j}^{f^v},
    including the index arithmetic n-k+1-(n-k+1-j) = j in the natural numbers.

Every claim is an assert.  Arbitrary precision (mpmath) for (0)-(3), exact integers and
rationals for (4).
"""

from fractions import Fraction

import mpmath as mp

mp.mp.dps = 40

CASES = [
    # (gamma, alphas, betas)
    (mp.mpf(0), ["1", "0.5", "0.25"], ["0.9", "0.3"]),
    (mp.mpf("0.7"), ["2", "1", "0.4"], ["1.3", "0.6", "0.05"]),
    (mp.mpf("0.25"), ["1.5", "0.9", "0.35", "0.1"], ["2.2", "0.45"]),
]


def make(gamma, alphas, betas):
    al = [mp.mpf(a) for a in alphas]
    be = [mp.mpf(b) for b in betas]

    def f(t):
        out = mp.exp(-gamma * t)
        for a in al:
            out *= 1 - a * t
        for b in be:
            out /= 1 + b * t
        return out

    def R(z):
        out = gamma * z
        for a in al:
            out += a * z / (1 - a * z)
        for b in be:
            out += b * z / (1 + b * z)
        return out

    return al, be, f, R


def critical_points(R, al, be):
    """Zeros of the Pick function, one per zero gap and per pole gap."""
    xs = sorted(1 / a for a in al)
    ys = sorted(1 / b for b in be)
    taus = []
    dl = mp.mpf(10) ** (-3)

    def bracket(lo, hi, sign):
        a = sign * (lo + dl * (hi - lo))
        b = sign * (hi - dl * (hi - lo))
        a, b = min(a, b), max(a, b)
        assert R(a) * R(b) < 0, (a, b)
        return mp.findroot(R, (a, b), solver='bisect', tol=mp.mpf(10) ** (-60),
                           maxsteps=400)

    for lo, hi in zip(xs, xs[1:]):
        taus.append(bracket(lo, hi, 1))
    for lo, hi in zip(ys, ys[1:]):
        taus.append(bracket(lo, hi, -1))
    return taus


for gamma, alphas, betas in CASES:
    al, be, f, R = make(gamma, alphas, betas)
    # --- (0) the dual is eq:fAC with alpha and beta swapped ---------------
    _, _, fdual_direct, Rdual = make(gamma, betas, alphas)

    def fdual(t, f=f):
        return 1 / f(-t)

    for t in [mp.mpf("0.11"), mp.mpf("-0.23"), mp.mpc("0.07", "0.19")]:
        assert abs(fdual(t) - fdual_direct(t)) < mp.mpf(10) ** (-25), ("dual form", t)

    taus = critical_points(R, al, be)
    assert taus

    for tau in taus:
        c = f(tau)
        f2 = mp.diff(f, tau, 2)
        f3 = mp.diff(f, tau, 3)

        # --- (1) the dual derivatives at the reflected critical point ----
        d1 = mp.diff(fdual, -tau, 1)
        d2 = mp.diff(fdual, -tau, 2)
        d3 = mp.diff(fdual, -tau, 3)
        assert abs(d1) < mp.mpf(10) ** (-14), ("dual critical", tau, d1)
        assert abs(d2 - (-f2 / c ** 2)) < mp.mpf(10) ** (-12) * max(1, abs(d2)), \
            ("dual f''", tau, d2, -f2 / c ** 2)
        assert abs(d3 - (f3 / c ** 2)) < mp.mpf(10) ** (-10) * max(1, abs(d3)), \
            ("dual f'''", tau, d3, f3 / c ** 2)

        # --- (2) the edge constants --------------------------------------
        pstar = 1 / (1 - c)
        C_lower = -(mp.pi ** 2 / 2) * pstar ** 2 * f2 * tau ** 2
        # the dual data: p -> 1-p, tau -> -tau, f'' -> -f''/c^2
        C_upper_dual = (mp.pi ** 2 / 2) * (1 - pstar) ** 2 * (-f2 / c ** 2) * (-tau) ** 2
        assert abs(C_lower - C_upper_dual) < mp.mpf(10) ** (-25) * max(1, abs(C_lower)), \
            ("scaleConst", tau, C_lower, C_upper_dual)
        # and the identity that makes it work
        assert abs((1 - pstar) ** 2 / c ** 2 - pstar ** 2) < mp.mpf(10) ** (-25)

        # --- (3) the endpoint shift --------------------------------------
        k = 5
        inner = [mp.mpf("0.13"), mp.mpf("-0.42"), mp.mpc("0.3", "0.2"),
                 mp.mpc("0.3", "-0.2")]

        def beta_shift(kk, tt, ff2, ff3, ts):
            return (mp.mpf(kk) + tt * ff3 / (3 * ff2)
                    - 2 * tt * sum((tt - tv) ** -1 for tv in ts))

        b_lower = beta_shift(k, tau, f2, f3, inner)
        b_upper_dual = beta_shift(k, -tau, -f2 / c ** 2, f3 / c ** 2,
                                  [-tv for tv in inner])
        assert abs(b_lower - b_upper_dual) < mp.mpf(10) ** (-25) * max(1, abs(b_lower)), \
            ("betaShift", tau, b_lower, b_upper_dual)

    print(f"gamma={gamma}, a={len(al)}, b={len(be)}: "
          f"{len(taus)} critical points, (0)-(3) OK")

# --- (4) the index and endpoint reflection --------------------------------
# rho / rhod are arbitrary rational tables tied only by eq:zero-reflection.
for k in range(1, 5):
    for n in range(k, k + 8):
        m = n - k + 1                       # the number of finite zeros of P_{n,k}
        rhod = {j: Fraction(1, 3) + Fraction(j, 7 * (n + 2)) for j in range(0, m + 1)}
        pp = Fraction(5, 9)
        pm = 1 - pp
        # eq:zero-reflection
        rho = {i: 1 - rhod[m - i] for i in range(0, m + 1)}
        for j in range(0, m + 1):
            assert m - (m - j) == j, (n, k, j)
            lhs = rho[m - j] - pm
            rhs = pp - rhod[j]
            assert lhs == rhs, (n, k, j, lhs, rhs)
            # and with eq:root-upper substituted, the remainder rides along
            C, beta, rem = Fraction(3, 2), Fraction(1, 4), Fraction(1, 101)
            upper = Fraction(j ** 2) * C / (Fraction(n) + beta) ** 2 + rem
            if rhs == upper:
                assert lhs == upper

print("(4) index and endpoint reflection: OK")
print("ALL PASS")
