r"""Ordered moduli on the band, at the ranks and the parameters (i) does not reach.

Paper sections: 6 (`sec:exterior`), `thm:exterior-cluster`(i) with
\eqref{eq:uniform-exterior-gap}; 9 (`sec:bulk-clock`), `lem:bulk-two-channel`
with \eqref{eq:bulk-gap}; 12 (`sec:0f1`), `cor:neutral-staircase-global`.

`thm:exterior-cluster`(i) states continuity of the two ordered moduli `s_k` and
`s_{k+1}`, on `Omega_r = hatC \ [0,p_r]`.  Its proof establishes more, and says
so: "The annulus argument uses only Rouche's theorem for `h(t) - 1/z`, so every
ordered modulus is continuous on `C \ {0}`, the domain `Omega_r` entering only
through the separation \eqref{eq:uniform-exterior-gap}."

`lem:bulk-two-channel` consumes the wider fact twice.  Its proof reads the
chain `s_{k-1}(p) < s_k(p) = s_{k+1}(p) < s_{k+2}(p)` on `(0,p_r)`, then takes
"Continuity of the ordered moduli on the compact `I`" to produce the `q_0 < 1`
of \eqref{eq:bulk-gap} from `sup_I s_{k-1}/s_k` and `sup_I s_{k+1}/s_{k+2}`,
and again to place a radius `R_{p_0}` between `sup s_{k-1}` and `inf s_k`.  Both
appeals sit outside what (i) states, in two independent ways: the ranks are
`k-1` and `k+2`, and the parameter set is `I` compactly inside `(0,p_r)`, which
is disjoint from `Omega_r`.

This script exhibits that gap concretely on the neutral model
`f(t) = cos(2 sqrt t) = phi_{1/2}(t)` of `cor:neutral-staircase-global`, a
member of \eqref{eq:product-intro} with `gamma = 0`, simple positive zeros
`x_nu = ((2nu-1)pi/4)^2` and summable reciprocals, where every ordered modulus
is available in closed form:

    level roots of f(t) = 1 - 1/p:   t_{j,±} = (varpi_j ± i y(p))^2,  j >= 1,
    varpi_j = (2j-1)pi/2,            y(p) = arccosh(1/sqrt(2p)),
    so  s_{2j-1}(p) = s_{2j}(p) = varpi_j^2 + y(p)^2,   and  p_r = 1/2.

Five checks, at rank `k = 3` (`r = 2`) on `I = [1/10, 2/5]` compactly inside
`(0, 1/2)`:

  1.  The closed form solves the level equation, and the enumeration is
      complete --- checked independently by the argument principle, which
      counts the solutions of `h(t) = 1/p` inside a circle without using the
      closed form at all.
  2.  `I` meets `Omega_r` nowhere, so (i) as written supplies nothing on it at
      any rank.  That is the load-bearing observation, and it is asserted here
      rather than left to the prose.
  3.  The chain `s_2 < s_3 = s_4 < s_5` holds throughout `I`, so the ranks
      `lem:bulk-two-channel` reads are `k-1 = 2` and `k+2 = 5`.
  4.  The two ratios of \eqref{eq:bulk-gap} are bounded away from `1` on `I`,
      with the explicit `q_0` the lemma's proof takes as the larger sup.  The
      sup is finite and below one because the six moduli are continuous on a
      compact set; a computation cannot supply that continuity, and this is a
      witness that the fact is used and non-vacuous, not a proof of it.
  5.  The same six moduli exist and vary continuously at a point of `Omega_r`
      as well, so the domain `C \ {0}` of the proof's wider claim covers both
      the band and the exterior domain.

mpmath only, 30 digits.
"""

import mpmath as mp

mp.mp.dps = 30

TOL = mp.mpf(10) ** -22

K = 3                       # the odd exterior rank; r = 2
P_R = mp.mpf(1) / 2         # p_r for the neutral model, cor:neutral-staircase-global
I_LO = mp.mpf(1) / 10
I_HI = mp.mpf(2) / 5
GRID = [I_LO + (I_HI - I_LO) * mp.mpf(m) / 80 for m in range(81)]


def f(t):
    """The neutral symbol phi_{1/2}(t) = cos(2 sqrt t), entire in t."""
    return mp.cos(2 * mp.sqrt(t))


def h(t):
    return 1 - f(t)


def varpi(j):
    """varpi_j = (2j-1)pi/2 of cor:neutral-staircase-global."""
    return (2 * j - 1) * mp.pi / 2


def y_of(p):
    """y(p) = arccosh(1/sqrt(2p)), real and positive for 0 < p < 1/2."""
    return mp.acosh(1 / mp.sqrt(2 * p))


def level_roots(p, jmax):
    """The roots t_{j,±} = (varpi_j ± i y)^2 for j = 1..jmax."""
    y = y_of(p)
    out = []
    for j in range(1, jmax + 1):
        out.append((varpi(j) + 1j * y) ** 2)
        out.append((varpi(j) - 1j * y) ** 2)
    return out


def ordered_moduli(p, count):
    """s_1 <= s_2 <= ... from the closed form: s_{2j-1} = s_{2j} = varpi_j^2 + y^2."""
    y = y_of(p)
    vals = []
    for j in range(1, count // 2 + 2):
        m = varpi(j) ** 2 + y ** 2
        vals.append(m)
        vals.append(m)
    return vals[:count]


# ------------------------------------------------- 1. the closed form and its
#                                                      completeness


def hprime(t):
    """h'(t) = sin(2 sqrt t)/sqrt t, entire, used only by the argument principle."""
    return mp.sin(2 * mp.sqrt(t)) / mp.sqrt(t)


def solution_count_inside(p, R, samples=1200):
    """(1/2pi i) oint_{|t|=R} h'/(h - 1/p) dt, by the argument principle.

    Independent of the closed form: it uses only h and h'.  With t = R e^{i th}
    the integral is (1/2pi) int_0^{2pi} t h'(t)/(h(t) - 1/p) d th, and the
    trapezoid rule on a circle is spectrally accurate for a meromorphic
    integrand with no zero of the denominator near the contour, so the answer is
    asserted to be within 10^{-6} of an integer.
    """
    target = 1 / p
    total = mp.mpf(0) * 1j
    for m in range(samples):
        t = R * mp.exp(2j * mp.pi * mp.mpf(m) / samples)
        total += t * hprime(t) / (h(t) - target)
    val = total / samples
    n = mp.nint(mp.re(val))
    assert abs(val - n) < mp.mpf(10) ** -6, ("winding number not an integer", p, R, val)
    return int(n)


def check_closed_form():
    for p in (GRID[0], GRID[40], GRID[-1]):
        target = 1 / p
        for t in level_roots(p, 6):
            assert abs(h(t) - target) < TOL * max(1, abs(target)), \
                ("closed-form root fails the level equation", p, t, h(t))
        s = ordered_moduli(p, 6)
        # A radius strictly between s_2 and s_3 must enclose exactly 2 roots,
        # between s_4 and s_5 exactly 4, and between s_6 and s_7 exactly 6.
        for expect, lo, hi in ((2, s[1], s[2]), (4, s[3], s[4]),
                              (6, s[5], varpi(4) ** 2 + y_of(p) ** 2)):
            R = mp.sqrt(lo * hi)
            got = solution_count_inside(p, R)
            assert got == expect, ("root count disagrees with the closed form",
                                   p, R, got, expect)
    print("1. closed form t_{j,+-} = (varpi_j +- i y)^2 solves h(t) = 1/p, and the"
          " argument principle")
    print("   confirms 2, 4 and 6 solutions inside the separating circles --- the"
          " enumeration is complete")


# ---------------------------------------- 2. I is disjoint from Omega_r


def check_band_outside_omega():
    """Omega_r = hatC \\ [0,p_r], so no point of I lies in it."""
    for p in GRID:
        # p lies in the closed segment [0, p_r] that Omega_r removes.
        assert 0 <= p <= P_R, p
        assert p > 0, p
    print("2. I = [%s, %s] lies inside [0, p_r] = [0, 1/2], hence in the set"
          " Omega_r removes:" % (mp.nstr(I_LO, 4), mp.nstr(I_HI, 4)))
    print("   thm:exterior-cluster(i) as stated says nothing about any ordered"
          " modulus on I")


# --------------------------------- 3/4. the chain and the eq:bulk-gap constant


def check_chain_and_gap():
    worst_low = mp.mpf(0)
    worst_high = mp.mpf(0)
    for p in GRID:
        s = ordered_moduli(p, 6)
        s2, s3, s4, s5 = s[1], s[2], s[3], s[4]
        assert s2 < s3, ("s_{k-1} < s_k fails", p, s2, s3)
        assert abs(s3 - s4) < TOL * s3, ("s_k = s_{k+1} fails", p, s3, s4)
        assert s4 < s5, ("s_{k+1} < s_{k+2} fails", p, s4, s5)
        worst_low = max(worst_low, s2 / s3)
        worst_high = max(worst_high, s4 / s5)
    q0 = max(worst_low, worst_high)
    assert q0 < 1, q0
    print("3. s_2 < s_3 = s_4 < s_5 at every one of the %d grid parameters,"
          " so lem:bulk-two-channel" % len(GRID))
    print("   reads ranks k-1 = 2 and k+2 = 5, which (i) does not mention")
    print("4. sup_I s_2/s_3 = %s,  sup_I s_4/s_5 = %s,  so q_0 = %s < 1 in"
          " eq:bulk-gap"
          % (mp.nstr(worst_low, 10), mp.nstr(worst_high, 10), mp.nstr(q0, 10)))
    # Continuity witness: the six moduli are Lipschitz on I with a modest
    # constant, so the sup above is attained and finite.  The proof of the
    # continuity is the paper's Rouche annulus argument, not this bound.
    for idx in range(6):
        lip = max(abs(ordered_moduli(q, 6)[idx] - ordered_moduli(p, 6)[idx])
                  / (q - p)
                  for p, q in zip(GRID, GRID[1:]))
        assert lip < 200, ("modulus %d not Lipschitz on I" % (idx + 1), lip)
    print("   all six moduli Lipschitz on I (constant under 200), so each sup is"
          " attained and below one")


# --------------------------------------- 5. the same moduli on Omega_r


def check_exterior_point():
    """At a point of Omega_r the six moduli exist and move continuously too."""
    # z off [0,1/2], so z is in Omega_r; the level is c = 1 - 1/z.
    base = mp.mpf(3) / 4 + 1j * mp.mpf(1) / 5
    prev = None
    for eps in (mp.mpf(0), mp.mpf(10) ** -3, mp.mpf(10) ** -4):
        z = base + eps
        target = 1 / z
        # Roots of cos(2 sqrt t) = 1 - 1/z: s = ±arccos(c) + 2 pi n, t = s^2/4.
        c = 1 - target
        a = mp.acos(c)
        ts = []
        for n in range(0, 5):
            ts.append((a + 2 * mp.pi * n) ** 2 / 4)
            ts.append((-a + 2 * mp.pi * (n + 1)) ** 2 / 4)
        for t in ts:
            assert abs(h(t) - target) < TOL * max(1, abs(target)), (z, t)
        mods = sorted(abs(t) for t in ts)[:6]
        if prev is not None:
            assert max(abs(x - w) for x, w in zip(mods, prev)) < mp.mpf(1) / 10, \
                ("moduli jumped under a 10^-3 move of z", z, mods, prev)
        prev = mods
    print("5. at z = %s in Omega_r the first six moduli exist and move by less"
          % mp.nstr(base, 6))
    print("   than 0.1 under a 10^-3 move of z, so C \\ {0} covers the band and"
          " the exterior domain alike")


if __name__ == "__main__":
    check_closed_form()
    check_band_outside_omega()
    check_chain_and_gap()
    check_exterior_point()
    print()
    print("PASS")
