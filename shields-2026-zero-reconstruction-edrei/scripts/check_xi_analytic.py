#!/usr/bin/env python3
"""The analytic layer of eq:Xi-mu, against the moment series.

Checks the identities behind `EdreiRecon.XiAnalytic`, which bridges the formal power
series of `EdreiRecon.XiTransform` to the analytic Xi_mu the paper defines.

Sections
  (i)   the moment sequence of a probability measure on [0,1] satisfies m_0 = 1 and
        0 <= m_l <= 1, the two facts the interchange bound consumes
  (ii)  M_mu(w) = int dmu(p)/(1-wp) = sum_l m_l w^l
  (iii) L_mu(w) = -int log(1-wp) dmu(p) = sum_{l>=1} m_l w^l / l
  (iv)  L_mu'(w) = int p dmu(p)/(1-wp) = sum_{l>=1} m_l w^{l-1}, and w*L' = M - 1
  (v)   Xi_mu(w) = w*exp(L_mu(w)), the paper's eq:Xi-mu, agrees with the exponential of
        the moment series
  (vi)  the domination bound is the one the Lean proof uses, |w|^l, and it is sharp in
        the sense that the series diverges at |w| = 1 for the measure delta_1
  (vii) determinacy: Xi separates the six measures, and the margin the exp-injectivity
        step consumes -- |L| <= log(6/5) < 1 on |w| = 1/6, so two exponents differ by
        less than 2 < 2*pi and the branch 2*pi*i cannot be reached

All arithmetic is mpmath at 40 digits; no float64 anywhere.
"""

import sys

import mpmath as mp

mp.mp.dps = 40


# ---------------------------------------------------------------- measures
# each measure is (name, moment function, integrator against a function of p)
def discrete(name, atoms):
    """atoms: list of (p, weight) with weights summing to one."""
    tot = sum(w for _, w in atoms)
    assert abs(tot - 1) < mp.mpf(10) ** (-30), (name, tot)

    def mom(l):
        return sum(w * mp.mpf(p) ** l for p, w in atoms)

    def integ(g):
        return sum(w * g(mp.mpf(p)) for p, w in atoms)

    return name, mom, integ


def uniform():
    def mom(l):
        return mp.mpf(1) / (l + 1)

    def integ(g):
        return mp.quad(g, [0, 1])

    return "uniform on [0,1]", mom, integ


def beta_two():
    """density 2p on [0,1]: m_l = 2/(l+2)."""
    def mom(l):
        return mp.mpf(2) / (l + 2)

    def integ(g):
        return mp.quad(lambda p: 2 * p * g(p), [0, 1])

    return "density 2p on [0,1]", mom, integ


MEASURES = [
    discrete("delta_{1/2}", [(mp.mpf(1) / 2, mp.mpf(1))]),
    discrete("delta_1", [(mp.mpf(1), mp.mpf(1))]),
    discrete("delta_0", [(mp.mpf(0), mp.mpf(1))]),
    discrete("two atoms", [(mp.mpf(1) / 3, mp.mpf(1) / 4),
                           (mp.mpf(4) / 5, mp.mpf(3) / 4)]),
    uniform(),
    beta_two(),
]

WS = [mp.mpf(1) / 3, mp.mpf(-1) / 2, mp.mpf(9) / 10,
      mp.mpc(mp.mpf(1) / 2, mp.mpf(1) / 3),
      mp.mpc(mp.mpf(-2) / 5, mp.mpf(7) / 10),
      mp.mpc(0, mp.mpf(19) / 20)]

TOL = mp.mpf(10) ** (-28)
NTERMS = 400


def series_M(mom, w):
    return mp.nsum(lambda l: mom(int(l)) * w ** int(l), [0, mp.inf])


def series_L(mom, w):
    return mp.nsum(lambda l: mom(int(l)) * w ** int(l) / int(l), [1, mp.inf])


def series_dL(mom, w):
    return mp.nsum(lambda l: mom(int(l) + 1) * w ** int(l), [0, mp.inf])


def section_i():
    print("(i) the moment sequence")
    for name, mom, _ in MEASURES:
        assert abs(mom(0) - 1) < TOL, name
        for l in range(0, 12):
            v = mom(l)
            assert v >= -TOL and v <= 1 + TOL, (name, l, v)
    print(f"    m_0 = 1 and 0 <= m_l <= 1 for l <= 11, on all {len(MEASURES)} measures")


def section_ii():
    print("(ii) the moment transform")
    n = 0
    for name, mom, integ in MEASURES:
        for w in WS:
            lhs = integ(lambda p: 1 / (1 - w * p))
            rhs = series_M(mom, w)
            assert abs(lhs - rhs) < TOL, (name, w, lhs, rhs)
            n += 1
    print(f"    int dmu/(1-wp) == sum_l m_l w^l at {n} (measure, w) pairs, to 1e-28")


def section_iii():
    print("(iii) the exponent")
    n = 0
    for name, mom, integ in MEASURES:
        for w in WS:
            lhs = -integ(lambda p: mp.log(1 - w * p))
            rhs = series_L(mom, w)
            assert abs(lhs - rhs) < TOL, (name, w, lhs, rhs)
            n += 1
    print(f"    -int log(1-wp) dmu == sum_(l>=1) m_l w^l/l at {n} pairs, to 1e-28")


def section_iv():
    print("(iv) the derivative, and w*L' = M - 1")
    n = 0
    for name, mom, integ in MEASURES:
        for w in WS:
            dl = integ(lambda p: p / (1 - w * p))
            assert abs(dl - series_dL(mom, w)) < TOL, (name, w)
            m = integ(lambda p: 1 / (1 - w * p))
            assert abs(w * dl - (m - 1)) < TOL, (name, w, w * dl, m - 1)
            n += 1
    print(f"    int p dmu/(1-wp) == sum_(l>=1) m_l w^(l-1), and w*L' == M - 1,"
          f" at {n} pairs")


def section_v():
    print("(v) eq:Xi-mu")
    n = 0
    for name, mom, integ in MEASURES:
        for w in WS:
            xi_paper = w * mp.exp(-integ(lambda p: mp.log(1 - w * p)))
            xi_series = w * mp.exp(series_L(mom, w))
            assert abs(xi_paper - xi_series) < TOL, (name, w)
            n += 1
    print(f"    w*exp(-int log(1-wp) dmu) == w*exp(sum_(l>=1) m_l w^l/l) at {n} pairs")


def section_vi():
    print("(vi) the domination bound")
    # |m_l w^l| <= |w|^l and sum_l |w|^l = (1-|w|)^{-1}, which is what the Lean proof
    # integrates against a probability measure.
    n = 0
    for name, mom, _ in MEASURES:
        for w in WS:
            r = abs(w)
            for l in range(0, 40):
                assert abs(mom(l) * w ** l) <= r ** l + TOL, (name, w, l)
            tot = mp.nsum(lambda l: r ** int(l), [0, mp.inf])
            assert abs(tot - 1 / (1 - r)) < TOL, (w, tot)
            n += 1
    print(f"    |m_l w^l| <= |w|^l for l < 40 and sum_l |w|^l == (1-|w|)^(-1),"
          f" at {n} pairs")
    # at |w| = 1 the bound fails to be summable, and for delta_1 the series itself
    # diverges: sum_l 1 = infinity, so the disk |w| < 1 is not a convenience
    _, mom1, _ = MEASURES[1]
    partial = sum(mom1(l) * mp.mpf(1) ** l for l in range(0, 200))
    assert partial == 200, partial
    print(f"    and at w = 1 the series for delta_1 has partial sums l -> infinity"
          f" ({int(partial)} after 200 terms), so |w| < 1 is not a convenience")


def section_vii():
    print("(vii) determinacy, and the margin the exp step uses")
    # Xi separates distinct measures: for every pair, some w in the disk sees a difference.
    seen = 0
    for i in range(len(MEASURES)):
        for j in range(i + 1, len(MEASURES)):
            _, momi, integi = MEASURES[i]
            _, momj, integj = MEASURES[j]
            gap = max(abs((mp.mpf(1) / 4) * mp.exp(-integi(lambda p: mp.log(1 - w * p)))
                          - (mp.mpf(1) / 4) * mp.exp(-integj(lambda p: mp.log(1 - w * p))))
                      for w in [mp.mpf(1) / 4])
            assert gap > mp.mpf(10) ** (-20), (i, j, gap)
            seen += 1
    print(f"    Xi_mu(1/4) separates all {seen} pairs of the six measures,"
          f" so the injectivity statement is not vacuous")

    # the exp step: on |w| <= 1/6 the exponent is bounded by log(6/5), so two exponents
    # differ by less than 2*log(6/5) < 2 < 2*pi and the 2*pi*i branch cannot be reached.
    bound = mp.log(mp.mpf(6) / 5)
    assert bound < 1, bound
    assert 2 * bound < 2 < 2 * mp.pi
    worst = mp.mpf(0)
    n = 0
    for name, mom, integ in MEASURES:
        for t in range(12):
            w = (mp.mpf(1) / 6) * mp.exp(2j * mp.pi * t / 12)
            v = abs(-integ(lambda p: mp.log(1 - w * p)))
            worst = max(worst, v)
            assert v <= bound + TOL, (name, w, v, bound)
            n += 1
    print(f"    |L_mu(w)| <= log(6/5) = {mp.nstr(bound, 8)} on |w| = 1/6"
          f" (worst {mp.nstr(worst, 8)} over {n} points)")
    print(f"    so two exponents differ by at most {mp.nstr(2 * bound, 8)} < 2 < 2*pi ="
          f" {mp.nstr(2 * mp.pi, 8)}, and exp is injective there")

    # L_mu(0) = 0, which is what puts both exponents inside that ball
    for name, mom, integ in MEASURES:
        assert abs(-integ(lambda p: mp.log(1 - 0 * p))) < TOL, name
    print(f"    and L_mu(0) = 0 on all {len(MEASURES)} measures, which is what puts them there")


def main():
    section_i()
    section_ii()
    section_iii()
    section_iv()
    section_v()
    section_vi()
    section_vii()
    print()
    print("All assertions passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
