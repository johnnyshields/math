r"""Paper sections 7 and 8 -- sec:exterior-asymptotics, sec:riesz.

Every identity `EdreiClass/Rigidity.lean` states, in the exact form the Lean
statements assert it, so that a formal statement cannot silently drift from the
manuscript.  Five groups:

  A  eq:PickR and eq:Rprime, the keystone identity `im_pickR`.
     With f(t) = A(t)/C(t), A(t) = exp(-gamma t) prod_i (1 - alpha_i t) and
     C(t) = prod_j (1 + beta_j t), the Pick function R(z) = -z f'(z)/f(z) is
         R(z) = gamma z + sum_i alpha_i z/(1 - alpha_i z)
                        + sum_j beta_j z/(1 + beta_j z) ,
     and its imaginary part factors through a single real weight:
         Im R(z) = Im(z) * ( gamma + sum_i alpha_i/|1 - alpha_i z|^2
                                   + sum_j beta_j/|1 + beta_j z|^2 ) .
     One identity carries both halves of lem:pick-rigidity: the weight is
     strictly positive, so Im R > 0 on the open upper half-plane, and on the
     real axis the same weight is R'(x), which is eq:Rprime.

  B  lem:pick-rigidity, nondegeneracy: `iteratedDeriv_two_symbolF`.
     At a critical point tau (f'(tau) = 0, tau nonzero, A(tau) and C(tau)
     nonzero),
         f''(tau) = -f(tau) R'(tau) / tau ,
     which is nonzero because R'(tau) is the strictly positive weight of A.
     Checked against a second-difference evaluation of f'' at the critical
     point, and the sign is checked against thm:principal-pair: f(tau) < 0
     gives f''(tau) > 0 for tau > 0 and f''(tau) < 0 for tau < 0.

  C  lem:radial-rank, step 1: `iteratedDeriv_two_levelFn`.
     For the level function g_c = A - c C of the proof of lem:radial-rank, at
     the critical level c = f(tau),
         g_c(tau) = 0 ,  g_c'(tau) = 0 ,  g_c''(tau) = C(tau) f''(tau) ,
     so tau is a zero of g_c of multiplicity exactly two.

  D  cor:phase-density and eq:phase-law: `branch_logDeriv_eq`.
     Along the band branch zeta(p) solving f(zeta(p)) = 1 - 1/p,
         zeta'(p)/zeta(p) = 1 / ( p (1-p) R(zeta(p)) ) ,
     whence theta'(p) = Im(zeta'/zeta) < 0 and the density -theta'/pi > 0.
     Each branch is started at a critical parameter, where the double root of
     group C splits as tau +- sqrt(2 delta / f''(tau)) and leaves the axis on
     the side opposing the sign of f''(tau), then continued in p by Newton;
     zeta' is checked against a central difference in p.

  E  prop:collision-filter, the combinatorial half: `prod_range_swap_eq`.
     Exchanging ranks i and i+1 leaves the selected product over the first k
     ranks unchanged when i+1 < k or k <= i, and moves the selected rank set
     exactly when i+1 = k.

mpmath at 50 digits throughout: the second derivative in B and C is compared
against a finite difference, and float64 cannot separate an O(h^2) remainder
from the quantity itself at the step sizes where the difference is accurate.
"""

from mpmath import mp, mpf, mpc, diff, findroot, exp, im, re, sqrt, pi

mp.dps = 50

TOL = mpf(10) ** (-30)
TOL_FD = mpf(10) ** (-18)


# ---------------------------------------------------------------------------
# The symbol of eq:fAC and the Pick function of eq:PickR.
# ---------------------------------------------------------------------------

def numer_A(gamma, alphas, z):
    """A(t) = exp(-gamma t) prod_i (1 - alpha_i t)."""
    out = exp(-mpf(gamma) * z)
    for a in alphas:
        out *= 1 - mpf(a) * z
    return out


def denom_C(betas, z):
    """C(t) = prod_j (1 + beta_j t)."""
    out = mpc(1)
    for b in betas:
        out *= 1 + mpf(b) * z
    return out


def symbol_f(gamma, alphas, betas, z):
    return numer_A(gamma, alphas, z) / denom_C(betas, z)


def pick_R(gamma, alphas, betas, z):
    """R(z) = gamma z + sum alpha_i z/(1-alpha_i z) + sum beta_j z/(1+beta_j z)."""
    out = mpf(gamma) * z
    for a in alphas:
        out += mpf(a) * z / (1 - mpf(a) * z)
    for b in betas:
        out += mpf(b) * z / (1 + mpf(b) * z)
    return out


def pick_deriv(gamma, alphas, betas, z):
    """R'(z) = gamma + sum alpha_i/(1-alpha_i z)^2 + sum beta_j/(1+beta_j z)^2."""
    out = mpc(gamma)
    for a in alphas:
        out += mpf(a) / (1 - mpf(a) * z) ** 2
    for b in betas:
        out += mpf(b) / (1 + mpf(b) * z) ** 2
    return out


def pick_weight(gamma, alphas, betas, z):
    """gamma + sum alpha_i/|1-alpha_i z|^2 + sum beta_j/|1+beta_j z|^2, real."""
    out = mpf(gamma)
    for a in alphas:
        out += mpf(a) / abs(1 - mpf(a) * z) ** 2
    for b in betas:
        out += mpf(b) / abs(1 + mpf(b) * z) ** 2
    return out


def level_fn(gamma, alphas, betas, c, z):
    """g_c = A - c C, the level function of the proof of lem:radial-rank."""
    return numer_A(gamma, alphas, z) - c * denom_C(betas, z)


# Three finite-parameter symbols of eq:fAC.  The third has gamma = 0 and
# unequal family sizes, so the nondegeneracy hypothesis of pickWeight_pos
# (`0 < gamma or a != 0 or b != 0`) is exercised through its second disjunct.
SYMBOLS = [
    (mpf("0.7"), [mpf("0.4"), mpf("1.3"), mpf("2.9")], [mpf("0.6"), mpf("1.7")]),
    (mpf(0), [mpf("0.25"), mpf("0.8")], [mpf("0.5"), mpf("1.1"), mpf("3.2")]),
    (mpf("1.5"), [mpf("2.0")], [mpf("0.3")]),
]


# ---------------------------------------------------------------------------
# A.  im_pickR, pickWeight_pos, im_pickR_pos / im_pickR_neg, pickDeriv_ofReal.
# ---------------------------------------------------------------------------

def check_A():
    probes = [
        mpc("0.3", "0.9"), mpc("-1.2", "0.4"), mpc("2.5", "-1.8"),
        mpc("-0.05", "3.0"), mpc("0.8", "-0.02"),
    ]
    for gamma, alphas, betas in SYMBOLS:
        # R = -z f'/f, the definition of eq:PickR, against the summed form.
        for z in probes:
            f = symbol_f(gamma, alphas, betas, z)
            fp = diff(lambda w: symbol_f(gamma, alphas, betas, w), z)
            lhs = -z * fp / f
            rhs = pick_R(gamma, alphas, betas, z)
            assert abs(lhs - rhs) < TOL, ("eq:PickR", gamma, z, lhs, rhs)

        # The keystone: Im R(z) = Im(z) * weight(z), and weight > 0.
        for z in probes:
            w = pick_weight(gamma, alphas, betas, z)
            assert w > 0, ("pickWeight_pos", gamma, z, w)
            lhs = im(pick_R(gamma, alphas, betas, z))
            rhs = im(z) * w
            assert abs(lhs - rhs) < TOL, ("im_pickR", gamma, z, lhs, rhs)
            # im_pickR_pos / im_pickR_neg read off the same identity.
            if im(z) > 0:
                assert lhs > 0, ("im_pickR_pos", gamma, z, lhs)
            if im(z) < 0:
                assert lhs < 0, ("im_pickR_neg", gamma, z, lhs)

        # pickDeriv_ofReal: on the real axis R' is the weight, hence eq:Rprime.
        for x in [mpf("0.35"), mpf("-0.7"), mpf("1.9"), mpf("-2.6")]:
            rp = pick_deriv(gamma, alphas, betas, mpc(x, 0))
            w = pick_weight(gamma, alphas, betas, mpc(x, 0))
            assert abs(im(rp)) < TOL, ("pickDeriv_ofReal imaginary", gamma, x, rp)
            assert abs(re(rp) - w) < TOL, ("pickDeriv_ofReal", gamma, x, rp, w)
            assert w > 0, ("eq:Rprime positivity", gamma, x, w)

            # ... and it really is the derivative of R there.
            num = diff(lambda t: pick_R(gamma, alphas, betas, t), mpc(x, 0))
            assert abs(num - rp) < TOL, ("R' numeric", gamma, x, num, rp)
    return "A  eq:PickR, im_pickR, pickWeight_pos, eq:Rprime"


# ---------------------------------------------------------------------------
# Critical points: solve f'(tau) = 0 on the real axis.
# ---------------------------------------------------------------------------

def critical_points(gamma, alphas, betas):
    """Real tau with f'(tau) = 0, found as zeros of the logarithmic derivative.

    lem:pick-rigidity says every nonzero critical point is real, so a real
    search is exhaustive for the nonzero ones; the poles -1/beta_j and the
    zeros 1/alpha_i bracket the intervals to search.
    """
    def logderiv(x):
        out = -mpf(gamma)
        for a in alphas:
            out -= mpf(a) / (1 - mpf(a) * x)
        for b in betas:
            out -= mpf(b) / (1 + mpf(b) * x)
        return out

    poles = sorted([1 / mpf(a) for a in alphas] + [-1 / mpf(b) for b in betas])
    found = []
    edges = [poles[0] - 4] + poles + [poles[-1] + 4]
    for lo, hi in zip(edges[:-1], edges[1:]):
        n = 40
        prev_x = None
        prev_v = None
        for m in range(n + 1):
            x = lo + (hi - lo) * mpf(m) / n
            # stay off the poles themselves
            if any(abs(x - p) < mpf("1e-6") for p in poles):
                prev_x, prev_v = None, None
                continue
            v = logderiv(x)
            if prev_v is not None and prev_v * v < 0:
                try:
                    r = findroot(logderiv, (prev_x, x), solver="bisect", tol=mpf(10) ** -40)
                except Exception:
                    prev_x, prev_v = x, v
                    continue
                r = mpf(r)
                if abs(r) > mpf("1e-8") and all(abs(r - q) > mpf("1e-20") for q in found):
                    found.append(r)
            prev_x, prev_v = x, v
    return found


# ---------------------------------------------------------------------------
# B.  iteratedDeriv_two_symbolF and its nonvanishing.
# ---------------------------------------------------------------------------

def check_B():
    seen = 0
    for gamma, alphas, betas in SYMBOLS:
        for tau in critical_points(gamma, alphas, betas):
            tz = mpc(tau, 0)
            f = symbol_f(gamma, alphas, betas, tz)
            fp = diff(lambda w: symbol_f(gamma, alphas, betas, w), tz)
            assert abs(fp) < TOL_FD, ("critical point", gamma, tau, fp)

            f2 = diff(lambda w: symbol_f(gamma, alphas, betas, w), tz, 2)
            claim = -(f * pick_deriv(gamma, alphas, betas, tz)) / tz
            assert abs(f2 - claim) < TOL_FD * max(1, abs(f2)), (
                "iteratedDeriv_two_symbolF", gamma, tau, f2, claim)
            assert abs(claim) > mpf("1e-12"), (
                "iteratedDeriv_two_symbolF_ne_zero", gamma, tau, claim)

            # thm:principal-pair sign: f(tau) < 0 gives f'' > 0 for tau > 0.
            if re(f) < 0:
                if tau > 0:
                    assert re(claim) > 0, ("f'' sign, tau>0", gamma, tau, claim)
                else:
                    assert re(claim) < 0, ("f'' sign, tau<0", gamma, tau, claim)
            seen += 1
    assert seen >= 3, ("too few critical points exercised", seen)
    return "B  iteratedDeriv_two_symbolF, nondegeneracy and sign (%d points)" % seen


# ---------------------------------------------------------------------------
# C.  iteratedDeriv_two_levelFn: multiplicity exactly two at tau.
# ---------------------------------------------------------------------------

def check_C():
    seen = 0
    for gamma, alphas, betas in SYMBOLS:
        for tau in critical_points(gamma, alphas, betas):
            tz = mpc(tau, 0)
            c = symbol_f(gamma, alphas, betas, tz)
            g = lambda w: level_fn(gamma, alphas, betas, c, w)

            assert abs(g(tz)) < TOL_FD, ("levelFn_self_eq_zero", gamma, tau, g(tz))
            g1 = diff(g, tz)
            assert abs(g1) < TOL_FD, ("deriv_levelFn_eq_zero", gamma, tau, g1)

            g2 = diff(g, tz, 2)
            f2 = diff(lambda w: symbol_f(gamma, alphas, betas, w), tz, 2)
            claim = denom_C(betas, tz) * f2
            assert abs(g2 - claim) < TOL_FD * max(1, abs(g2)), (
                "iteratedDeriv_two_levelFn", gamma, tau, g2, claim)
            assert abs(g2) > mpf("1e-12"), ("levelFn_order_two", gamma, tau, g2)

            # No pole of f is a level root: g_c(-1/beta_j) = A(-1/beta_j) != 0.
            for b in betas:
                pole = mpc(-1 / mpf(b), 0)
                assert abs(g(pole) - numer_A(gamma, alphas, pole)) < TOL_FD
                assert abs(g(pole)) > mpf("1e-12"), (
                    "levelFn_ne_zero_of_denomC_eq_zero", gamma, b, g(pole))
            seen += 1
    assert seen >= 3, ("too few critical points exercised", seen)
    return "C  iteratedDeriv_two_levelFn, multiplicity exactly two (%d points)" % seen


# ---------------------------------------------------------------------------
# D.  branch_logDeriv_eq and the phase sign.
# ---------------------------------------------------------------------------

def band_branch(gamma, alphas, betas, p, seed):
    """Solve f(zeta) = 1 - 1/p for zeta in the open upper half-plane."""
    target = 1 - 1 / mpf(p)
    return findroot(lambda w: symbol_f(gamma, alphas, betas, w) - target, seed)


def band_seed(gamma, alphas, betas, tau, f2, p):
    """A first guess for the off-axis level root at parameter p.

    Near a critical point tau the level function g_c has a double zero, so at
    level c = f(tau) + delta the two roots split as
    tau +- sqrt(2 delta / f''(tau)); when delta and f''(tau) have opposite
    signs the displacement is purely imaginary and the pair leaves the axis.
    """
    delta = (1 - 1 / mpf(p)) - re(symbol_f(gamma, alphas, betas, mpc(tau, 0)))
    w = sqrt(mpc(2 * delta / f2, 0))
    return mpc(tau, 0) + (w if im(w) > 0 else -w)


def check_D():
    seen = 0
    branches = 0
    for gamma, alphas, betas in SYMBOLS:
        for tau in critical_points(gamma, alphas, betas):
            tz = mpc(tau, 0)
            cstar = re(symbol_f(gamma, alphas, betas, tz))
            f2 = re(diff(lambda w: symbol_f(gamma, alphas, betas, w), tz, 2))
            # q(p) = 1 - 1/p is negative on (0,1), so only a negative critical
            # level sits on the band at all.
            if cstar >= 0:
                continue
            pstar = 1 / (1 - cstar)
            if not (0 < pstar < 1):
                continue
            # delta has the sign of p - pstar, so the off-axis side of the
            # critical parameter is the one opposing the sign of f''(tau).
            direction = -1 if f2 > 0 else 1
            reach = min(pstar, 1 - pstar)
            z = None
            hit = 0
            for frac in [mpf("0.02"), mpf("0.05"), mpf("0.10"), mpf("0.20")]:
                p = pstar + direction * frac * reach
                seed = z if z is not None else band_seed(
                    gamma, alphas, betas, tau, f2, p)
                z = band_branch(gamma, alphas, betas, p, seed)
                assert im(z) > 0, ("branch left the upper half-plane", tau, p, z)

                resid = symbol_f(gamma, alphas, betas, z) - (1 - 1 / p)
                assert abs(resid) < TOL_FD, ("branch equation", tau, p, resid)

                # zeta'(p) by central difference along the branch
                h = mpf(10) ** -14
                zp_plus = band_branch(gamma, alphas, betas, p + h, z)
                zp_minus = band_branch(gamma, alphas, betas, p - h, z)
                zprime = (zp_plus - zp_minus) / (2 * h)

                R = pick_R(gamma, alphas, betas, z)
                claim = 1 / (p * (1 - p) * R)
                got = zprime / z
                assert abs(got - claim) < mpf("1e-16") * max(1, abs(claim)), (
                    "branch_logDeriv_eq", tau, p, got, claim)

                # im_branch_logDeriv_neg, and the density of eq:phase-law.
                assert im(R) > 0, ("Im R > 0 on the branch", tau, p, R)
                theta_prime = im(got)
                assert theta_prime < 0, ("im_branch_logDeriv_neg", tau, p, theta_prime)
                assert -theta_prime / pi > 0, ("phase_density_pos", tau, p, theta_prime)

                # theta' really is the derivative of arg zeta(p)
                num = (mp.atan2(im(zp_plus), re(zp_plus))
                       - mp.atan2(im(zp_minus), re(zp_minus))) / (2 * h)
                assert abs(num - theta_prime) < mpf("1e-14") * max(1, abs(theta_prime)), (
                    "theta' = Im(zeta'/zeta)", tau, p, num, theta_prime)
                seen += 1
                hit += 1
            if hit:
                branches += 1
    assert branches >= 3, ("too few branches exercised", branches)
    assert seen >= 12, ("too few band points exercised", seen)
    return "D  branch_logDeriv_eq, theta' < 0, density > 0 (%d branches, %d points)" % (
        branches, seen)


# ---------------------------------------------------------------------------
# E.  prop:collision-filter, the combinatorial half.
# ---------------------------------------------------------------------------

def check_E():
    def swap(i, r):
        if r == i:
            return i + 1
        if r == i + 1:
            return i
        return r

    values = [mpc(1, 0), mpc(2, 1), mpc(-3, 2), mpc("0.5", -1), mpc(4, 0),
              mpc(-1, -2), mpc("2.5", 3), mpc(7, 0)]

    checked_eq = 0
    checked_ne = 0
    for k in range(1, 7):
        for i in range(0, 7):
            sel = set(range(k))
            img = {swap(i, r) for r in range(k)}
            prod_swapped = mpc(1)
            prod_plain = mpc(1)
            for r in range(k):
                prod_swapped *= values[swap(i, r)]
                prod_plain *= values[r]
            if i + 1 < k or k <= i:
                assert img == sel, ("range_image_swap_eq", k, i, img, sel)
                assert abs(prod_swapped - prod_plain) < TOL, (
                    "prod_range_swap_eq", k, i, prod_swapped, prod_plain)
                checked_eq += 1
            else:
                assert i + 1 == k, ("case split exhaustive", k, i)
                assert img != sel, ("range_image_swap_ne", k, i, img, sel)
                checked_ne += 1
    assert checked_ne == 6, ("one interface per k", checked_ne)

    # The interface really can move the product: exhibit a k, i and values
    # for which the swapped product differs, so the filter is not vacuous.
    witnessed = False
    for k in range(1, 7):
        i = k - 1
        prod_swapped = mpc(1)
        prod_plain = mpc(1)
        for r in range(k):
            prod_swapped *= values[swap(i, r)]
            prod_plain *= values[r]
        if abs(prod_swapped - prod_plain) > mpf("1e-6"):
            witnessed = True
    assert witnessed, "interface swap never changed the product"
    return "E  prop:collision-filter combinatorics (%d invariant, %d interface)" % (
        checked_eq, checked_ne)


def main():
    for check in (check_A, check_B, check_C, check_D, check_E):
        print(check())
    print("verify_lean_rigidity.py: PASS")


if __name__ == "__main__":
    main()
