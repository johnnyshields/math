"""Paper section 9 (Boundary phase and the bulk clock).  The endpoint Laplace step
behind eq:staircase-moment-asymptotic.

The paper displays the substitution p = p_r(1 - s/ell) and the constant it
produces.  What that step actually asserts is

    int_0^{p_r} p^ell (2 sqrt C)^{-1} (p_r-p)^{-1/2} dp
        = p_r^{ell+1/2} B(ell+1, 1/2) / (2 sqrt C)                        (exact)
        ~ (1/2) sqrt(pi p_r / C) p_r^ell ell^{-1/2} (1 + O(1/ell)),

i.e. an exact Beta evaluation followed by B(ell+1,1/2) ~ Gamma(1/2) ell^{-1/2}.
Both are checked here in closed form to 40 digits, deliberately not through mp.quad:
the integrand carries an integrable (p_r-p)^{-1/2} endpoint singularity and then a
peak of width ell^{-1/2}, so quadrature would test the quadrature rather than the
claim.  The Gamma value entering the paper is checked on its own by two routes.
"""

import mpmath as mp

mp.mp.dps = 40


def exact(p_r, C, ell):
    """The endpoint integral, in closed form (Euler's Beta integral)."""
    return (p_r ** (ell + mp.mpf("0.5")) * mp.beta(ell + 1, mp.mpf("0.5"))
            / (2 * mp.sqrt(C)))


def predicted(p_r, C, ell):
    return mp.mpf("0.5") * mp.sqrt(mp.pi * p_r / C) * p_r**ell / mp.sqrt(ell)


if __name__ == "__main__":
    # The Gamma value the displayed substitution uses, two ways.
    g = mp.gamma(mp.mpf("0.5"))
    q = mp.quad(lambda x: 2 * mp.e ** (-(x**2)), [0, mp.inf])  # s = x^2
    assert abs(g - mp.sqrt(mp.pi)) < mp.mpf("1e-35"), g
    assert abs(q - mp.sqrt(mp.pi)) < mp.mpf("1e-30"), q
    print("int_0^inf e^-s s^-1/2 ds = sqrt(pi):  Gamma route %s, quad route %s"
          % (mp.nstr(g, 20), mp.nstr(q, 20)))

    cases = [(mp.mpf("0.5"), mp.pi**4 / 32),
             (mp.mpf("0.7128"), mp.mpf("1.3")),
             (mp.mpf("0.25"), mp.mpf("0.05"))]
    for p_r, C in cases:
        print("\np_r=%s  C=%s" % (mp.nstr(p_r, 6), mp.nstr(C, 6)))
        prev = None
        for ell in (50, 200, 800, 3200, 12800):
            dev = abs(exact(p_r, C, ell) / predicted(p_r, C, ell) - 1)
            print("   ell=%-6d |ratio-1|=%s" % (ell, mp.nstr(dev, 6)))
            assert dev < mp.mpf("0.02"), (ell, dev)
            if prev is not None:
                # O(1/ell): quadrupling ell cuts the deviation by about 4
                r = prev / dev
                assert mp.mpf("3.5") < r < mp.mpf("4.5"), (ell, r)
            prev = dev
    print("\nALL PASS: endpoint Laplace constant, exact Beta route, 1/ell rate")
