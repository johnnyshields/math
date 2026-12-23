r"""Paper section 9 -- sec:bands: the facts the Lean module EdreiClass.ZeroCounting uses
to turn eq:sinc-upper into the index matching of eq:root-upper.

verify_lean_sinc_edge.py covers the existence half: a sign change plus the
intermediate value theorem puts a zero of the approximant near each lattice point
j^2 C.  What that leaves open is the index matching -- that the zero found near
j^2 C is the j-th one, and that no other zero intrudes.  The Lean module closes it
with a Hurwitz-type argument over the reals, whose hypotheses are checked here.

CHECKED HERE, each as a failing assertion.

  (1) sincLineDeriv is the derivative of sincLine.  For s != 0,
      d/ds sinc(pi s) = (pi s cos(pi s) - sin(pi s))/(pi s^2), against mpmath's
      numerical derivative.

  (2) The lattice zeros are simple.  sincLineDeriv(j) = cos(pi j)/j = (-1)^j / j,
      nonzero for every j >= 1.  Simplicity is what licenses the uniqueness
      argument; without it a perturbation can split one zero into several.

  (3) The window radius delta is not free, and delta < 1/2 alone is not enough.
      sincLineDeriv vanishes at the roots of tan(u) = u, the smallest of which is
      at s = 1.4302966..., inside the window [1/2, 3/2] that delta = 1/2 would
      give around j = 1.  Any delta < 0.4302966 works for every j; delta = 0.44
      already fails at j = 1.  This is the content of the Lean existence lemma
      exists_delta_sincLineDeriv_ne_zero, which chooses delta by continuity
      rather than by the disjointness bound.

  (4) edgeProfileDeriv is the derivative of edgeProfile in lambda, and the
      square-root change of variable carries the s-window [u,v] onto the
      lambda-window [u^2 C, v^2 C].

  (5) Window arithmetic.  For 0 < delta < 1/2 the windows around consecutive
      lattice points are disjoint and ordered, each lattice point lies strictly
      inside its own window, and lambda = k^2 C <= (J+delta)^2 C forces k <= J.

  (6) Uniform convergence alone does NOT control the zero count.  x + sin(i^2 x)/i
      converges uniformly to x on [-1,1] with a growing number of zeros; the
      derivatives do not converge.  This is why the Lean statements carry
      convergence of the derivatives as a hypothesis, and it is the one place
      where the hypothesis list could look padded but is not.

  (7) End to end.  For a perturbed family F_i = edgeProfile + g/i whose
      derivatives also converge, each window carries exactly one zero, the range
      between the windows carries none, and the zeros increase with j -- the
      conclusion of eventually_root_enumeration on a concrete instance.

  (8) Why the convergence hypotheses are quantified over [a,b] with a > 0.  The
      one-sided derivative of the edge profile at lambda = 0 is -pi^2/(6 C), while
      the formula edgeProfileDeriv evaluates to 0 there under Lean's convention
      that a division by zero is zero.  Quantifying the derivative hypothesis over
      intervals straddling 0 would ask for a uniform limit that jumps, which risks
      vacuity; every window the proof uses has a > 0 anyway.
"""

import mpmath as mp

mp.mp.dps = 30

TOL = mp.mpf(10) ** (-20)


def sinc(x):
    """Real cardinal sine with the removable value sinc(0) = 1."""
    if x == 0:
        return mp.mpf(1)
    return mp.sin(x) / x


def sinc_line(s):
    """The edge profile in the square-root coordinate: s |-> sinc(pi s)."""
    return sinc(mp.pi * s)


def sinc_line_deriv(s):
    """The explicit derivative formula, for s != 0."""
    return (mp.pi * s * mp.cos(mp.pi * s) - mp.sin(mp.pi * s)) / (mp.pi * s ** 2)


def edge_profile(C, lam):
    return sinc(mp.pi * mp.sqrt(lam / C))


def edge_profile_deriv(C, lam):
    """The chain rule through lambda |-> sqrt(lambda/C), for lambda > 0."""
    s = mp.sqrt(lam / C)
    return sinc_line_deriv(s) / (2 * C * s)


# --------------------------------------------------------------------------
# (1) the derivative formula in the square-root coordinate
# --------------------------------------------------------------------------
def check_sinc_line_deriv():
    pts = [mp.mpf("0.05"), mp.mpf("0.3"), mp.mpf(1), mp.mpf("1.4302966"),
           mp.mpf(2), mp.mpf("3.7"), mp.mpf(9), mp.mpf("-0.8"), mp.mpf(-4)]
    for s in pts:
        num = mp.diff(sinc_line, s)
        assert abs(num - sinc_line_deriv(s)) < mp.mpf(10) ** (-18), (s, num)
    # the formula is odd, matching evenness of sinc
    for s in pts:
        assert abs(sinc_line_deriv(-s) + sinc_line_deriv(s)) < TOL, s
    print("  (1) sincLineDeriv = d/ds sinc(pi s) on s != 0  OK")


# --------------------------------------------------------------------------
# (2) the lattice zeros are simple
# --------------------------------------------------------------------------
def check_lattice_simple():
    for j in range(1, 40):
        s = mp.mpf(j)
        assert abs(sinc_line(s)) < TOL, j
        val = sinc_line_deriv(s)
        assert abs(val - mp.cos(mp.pi * j) / j) < TOL, (j, val)
        assert abs(val - mp.mpf(-1) ** j / j) < TOL, (j, val)
        assert abs(val) >= mp.mpf(1) / j - TOL, (j, val)
        assert val != 0, j
    print("  (2) sincLineDeriv(j) = (-1)^j / j != 0: the lattice zeros are simple  OK")


# --------------------------------------------------------------------------
# (3) which delta the windows admit
# --------------------------------------------------------------------------
def critical_points(m_max):
    """The positive zeros of sincLineDeriv: s with tan(pi s) = pi s, one just
    below each m + 1/2."""
    out = []
    for m in range(1, m_max + 1):
        u = mp.findroot(lambda u: mp.sin(u) - u * mp.cos(u), mp.mpf(m) * mp.pi + 1.4)
        out.append(u / mp.pi)
    return out


def check_delta_window():
    crit = critical_points(25)
    for s in crit:
        assert abs(sinc_line_deriv(s)) < mp.mpf(10) ** (-18), s
    # the first one, and the least distance from any of them to a lattice point
    assert abs(crit[0] - mp.mpf("1.4302966531242027")) < mp.mpf(10) ** (-12), crit[0]
    delta_max = min(abs(s - round(s)) for s in crit)
    assert abs(delta_max - (crit[0] - 1)) < mp.mpf(10) ** (-15), delta_max
    assert mp.mpf("0.4302") < delta_max < mp.mpf("0.4303"), delta_max

    # a delta below that bound is derivative-free on every window
    delta = mp.mpf("0.43")
    for j in range(1, 21):
        lo, hi = mp.mpf(j) - delta, mp.mpf(j) + delta
        vals = [sinc_line_deriv(lo + (hi - lo) * mp.mpf(i) / 400) for i in range(401)]
        assert min(abs(v) for v in vals) > mp.mpf(10) ** (-4), j
        assert all(v * vals[0] > 0 for v in vals), j

    # delta = 0.44, and a fortiori the disjointness bound delta = 1/2, do not:
    # the derivative changes sign inside the j = 1 window
    for bad in [mp.mpf("0.44"), mp.mpf("0.5") - mp.mpf(10) ** (-6)]:
        lo, hi = 1 - bad, 1 + bad
        assert lo < crit[0] < hi, bad
        assert sinc_line_deriv(lo) * sinc_line_deriv(hi) < 0, bad
    print("  (3) every delta < 0.4302966 works, delta = 0.44 fails at j = 1  OK")
    print("      (so delta < 1/2 is the disjointness bound, not the derivative bound)")


# --------------------------------------------------------------------------
# (4) the derivative of the edge profile in lambda
# --------------------------------------------------------------------------
def check_edge_profile_deriv():
    for C in [mp.mpf(1), mp.mpf("0.37"), mp.mpf(5), mp.pi ** 2 / 2]:
        for lam in [mp.mpf("0.01"), mp.mpf("0.9"), mp.mpf(1), mp.mpf("4.4"), mp.mpf(30)]:
            lam = lam * C
            num = mp.diff(lambda x: edge_profile(C, x), lam)
            assert abs(num - edge_profile_deriv(C, lam)) < mp.mpf(10) ** (-15), (C, lam)
        # the change of variable: [u,v] in s is [u^2 C, v^2 C] in lambda
        for u, v in [(mp.mpf("0.6"), mp.mpf("1.4")), (mp.mpf(2), mp.mpf("2.4"))]:
            for i in range(21):
                lam = u ** 2 * C + (v ** 2 - u ** 2) * C * mp.mpf(i) / 20
                s = mp.sqrt(lam / C)
                assert u - TOL <= s <= v + TOL, (C, u, v, s)
                assert abs(edge_profile(C, lam) - sinc_line(s)) < TOL, (C, lam)
        # nonvanishing transports: a derivative-free s-window is a derivative-free
        # lambda-window
        delta = mp.mpf("0.43")
        for j in range(1, 8):
            u, v = mp.mpf(j) - delta, mp.mpf(j) + delta
            for i in range(101):
                lam = u ** 2 * C + (v ** 2 - u ** 2) * C * mp.mpf(i) / 100
                assert abs(edge_profile_deriv(C, lam)) > mp.mpf(10) ** (-8), (C, j, i)
    print("  (4) edgeProfileDeriv = d/dlambda edgeProfile, and windows transport  OK")


# --------------------------------------------------------------------------
# (5) the window arithmetic the Lean proof runs on
# --------------------------------------------------------------------------
def check_window_arithmetic():
    for C in [mp.mpf(1), mp.mpf("0.37"), mp.mpf(5)]:
        for delta in [mp.mpf("0.01"), mp.mpf("0.25"), mp.mpf("0.43"),
                      mp.mpf("0.5") - mp.mpf(10) ** (-9)]:
            for j in range(1, 15):
                # each lattice point is strictly inside its own window
                assert (mp.mpf(j) - delta) ** 2 * C < mp.mpf(j) ** 2 * C, (j, delta)
                assert mp.mpf(j) ** 2 * C < (mp.mpf(j) + delta) ** 2 * C, (j, delta)
                # consecutive windows are ordered and disjoint
                for k in range(j + 1, j + 6):
                    assert (mp.mpf(j) + delta) ** 2 * C <= (mp.mpf(k) - delta) ** 2 * C, (j, k)
            # k^2 C <= (J+delta)^2 C forces k <= J for natural k
            for J in range(0, 12):
                for k in range(1, 25):
                    if mp.mpf(k) ** 2 * C <= (mp.mpf(J) + delta) ** 2 * C:
                        assert k <= J, (J, k, delta)
    # the epsilon calibration of the indexed form: delta <= eps/(C(2J+2)) puts the
    # j-th zero within eps of j^2 C for every j <= J at once
    for C in [mp.mpf("0.37"), mp.mpf(3)]:
        for J in [1, 5, 20]:
            for eps in [mp.mpf(1), mp.mpf("0.01"), mp.mpf("1e-5")]:
                delta = min(eps / (C * (2 * J + 2)), mp.mpf("0.4"))
                for j in range(1, J + 1):
                    lo = (mp.mpf(j) - delta) ** 2 * C
                    hi = (mp.mpf(j) + delta) ** 2 * C
                    mid = mp.mpf(j) ** 2 * C
                    assert max(hi - mid, mid - lo) < eps, (C, J, eps, j)
    print("  (5) windows disjoint and ordered; k^2 <= (J+delta)^2 forces k <= J;")
    print("      delta <= eps/(C(2J+2)) puts every window inside eps of its lattice point  OK")


# --------------------------------------------------------------------------
# (6) uniform convergence alone does not control the zero count
# --------------------------------------------------------------------------
def count_sign_changes(f, a, b, n):
    prev = f(a)
    count = 0
    for i in range(1, n + 1):
        cur = f(a + (b - a) * mp.mpf(i) / n)
        if prev * cur < 0:
            count += 1
        if cur != 0:
            prev = cur
    return count


def check_uniform_not_enough():
    counts = []
    for i in [10, 20, 40]:
        def F(x, i=i):
            return x + mp.sin(i ** 2 * x) / i

        # uniform distance to the limit x |-> x is exactly 1/i
        grid = [mp.mpf(-1) + mp.mpf(2) * mp.mpf(t) / 4000 for t in range(4001)]
        sup = max(abs(F(x) - x) for x in grid)
        assert sup <= mp.mpf(1) / i + TOL, (i, sup)
        assert sup > mp.mpf("0.99") / i, (i, sup)
        # but the number of zeros grows
        counts.append(count_sign_changes(F, mp.mpf(-1), mp.mpf(1), 400000))
        # and the derivatives do not converge: sup |F' - 1| = i
        dsup = max(abs(i * mp.cos(i ** 2 * x)) for x in grid)
        assert dsup > mp.mpf("0.99") * i, (i, dsup)
    assert counts[0] >= 3, counts
    assert counts[0] < counts[1] < counts[2], counts
    print("  (6) x + sin(i^2 x)/i -> x uniformly with %s zeros: derivative"
          " convergence is load-bearing  OK" % ", ".join(str(c) for c in counts))


# --------------------------------------------------------------------------
# (7) the conclusion of eventually_root_enumeration on a concrete family
# --------------------------------------------------------------------------
def check_enumeration():
    C = mp.mpf("0.37")
    J = 5
    delta = mp.mpf("0.4")

    def g(lam):
        return mp.cos(3 * lam) + mp.mpf("0.5")

    for i in [50, 200, 1000]:
        def F(lam, i=i):
            return edge_profile(C, lam) + g(lam) / i

        roots = []
        for j in range(1, J + 1):
            lo = (mp.mpf(j) - delta) ** 2 * C
            hi = (mp.mpf(j) + delta) ** 2 * C
            assert count_sign_changes(F, lo, hi, 20000) == 1, (i, j)
            r = mp.findroot(F, mp.mpf(j) ** 2 * C)
            assert lo < r < hi, (i, j, r)
            assert abs(F(r)) < mp.mpf(10) ** (-18), (i, j)
            roots.append(r)
        # strictly increasing, one per window
        for a, b in zip(roots, roots[1:]):
            assert a < b, (i, a, b)
        # and no zero between the windows: F is bounded away from 0 there
        for j in range(1, J):
            lo = (mp.mpf(j) + delta) ** 2 * C
            hi = (mp.mpf(j + 1) - delta) ** 2 * C
            vals = [F(lo + (hi - lo) * mp.mpf(t) / 2000) for t in range(2001)]
            assert min(abs(v) for v in vals) > mp.mpf(10) ** (-3), (i, j)
            assert all(v * vals[0] > 0 for v in vals), (i, j)
        # the zeros converge to the lattice as i grows
        if i == 1000:
            for j in range(1, J + 1):
                assert abs(roots[j - 1] - mp.mpf(j) ** 2 * C) < mp.mpf("0.02"), (j, roots)
    print("  (7) exactly one zero per window, none between, increasing in j  OK")


# --------------------------------------------------------------------------
# (8) the profile's derivative at the left endpoint lambda = 0
# --------------------------------------------------------------------------
def check_zero_endpoint():
    for C in [mp.mpf(1), mp.mpf("0.37"), mp.mpf(5)]:
        limit = -mp.pi ** 2 / (6 * C)
        # the one-sided limit of the formula as lambda -> 0+
        for e in [8, 10, 12]:
            lam = mp.mpf(10) ** (-e)
            assert abs(edge_profile_deriv(C, lam) - limit) < mp.mpf(10) ** (-6), (C, e)
        # and it agrees with the one-sided difference quotient of the profile
        lam = mp.mpf(10) ** (-10)
        quot = (edge_profile(C, lam) - edge_profile(C, 0)) / lam
        assert abs(quot - limit) < mp.mpf(10) ** (-6), (C, quot)
        # the value the Lean formula takes at lambda = 0 is the junk value 0:
        # sincLineDeriv(0) = 0/0 = 0 and then 0/(2C*0) = 0
        assert limit != 0, C
    print("  (8) edgeProfileDeriv jumps at lambda = 0 (junk 0 vs -pi^2/(6C)):"
          " the a > 0 guard  OK")


if __name__ == "__main__":
    check_sinc_line_deriv()
    check_lattice_simple()
    check_delta_window()
    check_edge_profile_deriv()
    check_window_arithmetic()
    check_uniform_not_enough()
    check_enumeration()
    check_zero_endpoint()
    print("ALL PASS")
