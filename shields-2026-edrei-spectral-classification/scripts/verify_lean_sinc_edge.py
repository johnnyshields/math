r"""Paper section 9 -- sec:bands: the identities the Lean module EdreiClass.SincEdge states.

Each block below is one Lean declaration, checked here first so that no statement
is formalized before it is known to be true.  Everything is an exact identity or
a sign statement; nothing needs an asymptotic regime, which is why these are the
parts of thm:two-sinc, cor:clock and cor:fugacity-transport that come out
unconditionally.

CHECKED HERE, each as a failing assertion.

  (1) eq:sinc-upper / eq:root-upper, zero lattice.  The limiting edge profile
      lam |-> sinc(pi sqrt(lam/C)) vanishes on positive lam exactly at
      lam = j^2 C, j >= 1.  Checked by evaluating at the lattice and by scanning
      a fine grid for spurious zeros.

  (2) Branch independence.  sinc is even, so sinc(pi s) depends on lam only
      through s^2 = lam/C; both square roots give the same value.  Checked for
      real and complex s.

  (3) Sign change across each lattice point.  For j >= 1 and 0 < delta < 1,
      sinc(pi(j-delta)) and sinc(pi(j+delta)) have opposite signs.  This is what
      replaces Hurwitz's theorem for a real-rooted family: a sign change plus the
      intermediate value theorem localizes a zero, with no zero-counting.

  (4) eq:fugacity-coordinate.  xi(p) = -(1-p)/p and p(xi) = 1/(1-xi) are mutually
      inverse, xi is strictly increasing from (0,1) onto (-infinity,0),
      xi'(p) = p^{-2} and p'(xi) = p(xi)^2 -- the Jacobian exponent 2 of
      eq:fugacity-density, and no other exponent.

  (5) Self-duality.  xi(1-p) = 1/xi(p): the map carries Edrei duality p -> 1-p to
      the inversion xi -> 1/xi.

  (6) eq:fugacity-edges, exact form.  xi(q) - xi(rho) = (q-rho)/(rho q) exactly,
      so the local rescaling ratio is 1/(rho q) -> q^{-2}; and eq:Cpm divided by
      p_{k,+-}^2 leaves +-(pi^2/2) f''(tau) tau^2, which is
      eq:fugacity-edge-constants.

  (7) cor:clock, the inversion step.  With F(p) = mu([p,d]) continuous and
      strictly decreasing from 1 to 0, the decreasing quantile q = F^{-1} is a
      strictly decreasing continuous bijection (0,1) -> (c,d), and the counting
      estimate eq:clock-counting rewrites as rho_{n,j} = q((j+eta)/(n-k)) with
      eta bounded by the same constant.

  (8) The spacing algebra.  pi/(n|Theta'|) = 1/(n mu') when Theta' = -pi mu', and
      replacing n by n-k moves it by O(n^{-2}).
"""

import mpmath as mp

mp.mp.dps = 40

TOL = mp.mpf(10) ** (-30)


def sinc(x):
    """Real or complex cardinal sine with the removable value sinc(0) = 1."""
    if x == 0:
        return mp.mpf(1)
    return mp.sin(x) / x


def edge_arg(C, lam):
    """The argument pi sqrt(lam/C) of the limiting edge profile."""
    return mp.pi * mp.sqrt(lam / C)


def edge_profile(C, lam):
    return sinc(edge_arg(C, lam))


# --------------------------------------------------------------------------
# (1) the zero lattice of the edge profile
# --------------------------------------------------------------------------
def check_zero_lattice():
    for C in [mp.mpf(1), mp.mpf("0.37"), mp.mpf(5), mp.pi ** 2 / 2]:
        for j in range(1, 12):
            lam = mp.mpf(j) ** 2 * C
            assert abs(edge_profile(C, lam)) < TOL, (C, j, edge_profile(C, lam))
        # no other positive zero: scan between consecutive lattice points
        for j in range(1, 8):
            lo = mp.mpf(j) ** 2 * C
            hi = mp.mpf(j + 1) ** 2 * C
            m = 60
            for i in range(1, m):
                lam = lo + (hi - lo) * mp.mpf(i) / m
                assert abs(edge_profile(C, lam)) > mp.mpf(10) ** (-3), (C, j, i)
    print("  (1) zero lattice lam = j^2 C, j >= 1, and no others  OK")


# --------------------------------------------------------------------------
# (2) branch independence: sinc is even
# --------------------------------------------------------------------------
def check_branch_independence():
    for s in [mp.mpf("0.4"), mp.mpf(3), mp.mpf("7.25"), mp.mpf(0)]:
        assert abs(sinc(mp.pi * s) - sinc(mp.pi * (-s))) < TOL, s
    for s in [mp.mpc(1, 2), mp.mpc("0.3", "-1.7"), mp.mpc(0, 5)]:
        assert abs(sinc(mp.pi * s) - sinc(mp.pi * (-s))) < TOL, s
    # and the composite is single-valued in lam: both roots of s^2 = lam/C agree
    C = mp.mpf("0.37")
    for lam in [mp.mpc(2, 3), mp.mpc(-1, "0.5"), mp.mpf(4)]:
        s = mp.sqrt(lam / C)
        assert abs(sinc(mp.pi * s) - sinc(mp.pi * (-s))) < TOL, lam
    print("  (2) sinc even, so sinc(pi sqrt(lam/C)) is branch independent  OK")


# --------------------------------------------------------------------------
# (3) sign change across each lattice point
# --------------------------------------------------------------------------
def check_sign_change():
    for delta in [mp.mpf("0.5"), mp.mpf("0.1"), mp.mpf("0.97"), mp.mpf("0.003")]:
        for j in range(1, 10):
            lo = sinc(mp.pi * (mp.mpf(j) - delta))
            hi = sinc(mp.pi * (mp.mpf(j) + delta))
            assert lo * hi < 0, (j, delta, lo, hi)
            # the sign at j + delta is (-1)^j, at j - delta it is -(-1)^j
            assert mp.sign(hi) == (-1) ** j, (j, delta)
    print("  (3) sign change of sinc(pi x) across every x = j, j >= 1  OK")


# --------------------------------------------------------------------------
# (4) the fugacity coordinate and its Jacobian
# --------------------------------------------------------------------------
def xi(p):
    return -(1 - p) / p


def p_of(x):
    return 1 / (1 - x)


def check_coordinate():
    ps = [mp.mpf("0.01"), mp.mpf("0.25"), mp.mpf("0.5"), mp.mpf("0.8"), mp.mpf("0.999")]
    for p in ps:
        x = xi(p)
        assert x < 0, (p, x)
        assert abs(p_of(x) - p) < TOL, (p, x)
        # derivative xi'(p) = p^{-2}
        d = mp.diff(xi, p)
        assert abs(d - p ** (-2)) < mp.mpf(10) ** (-20), (p, d)
    for x in [mp.mpf(-1), mp.mpf("-0.01"), mp.mpf(-40)]:
        p = p_of(x)
        assert 0 < p < 1, (x, p)
        assert abs(xi(p) - x) < TOL, (x, p)
        # derivative p'(xi) = p(xi)^2, exponent 2 and no other
        d = mp.diff(p_of, x)
        assert abs(d - p ** 2) < mp.mpf(10) ** (-20), (x, d)
        assert abs(d - p ** 1) > mp.mpf(10) ** (-6), (x, d)
        assert abs(d - p ** 3) > mp.mpf(10) ** (-6), (x, d)
    # strict monotonicity
    for a, b in zip(ps, ps[1:]):
        assert xi(a) < xi(b), (a, b)
    print("  (4) xi and p mutually inverse, increasing, Jacobian p(xi)^2  OK")


# --------------------------------------------------------------------------
# (5) self-duality: xi(1-p) = 1/xi(p)
# --------------------------------------------------------------------------
def check_self_dual():
    for p in [mp.mpf("0.1"), mp.mpf("0.25"), mp.mpf("0.5"), mp.mpf("0.9")]:
        assert abs(xi(1 - p) - 1 / xi(p)) < TOL, p
    print("  (5) xi(1-p) = 1/xi(p): Edrei duality becomes inversion  OK")


# --------------------------------------------------------------------------
# (6) exact edge rescaling, and eq:fugacity-edge-constants
# --------------------------------------------------------------------------
def check_edge_rescaling():
    q = mp.mpf("0.73")
    for rho in [mp.mpf("0.72"), mp.mpf("0.729"), mp.mpf("0.7299999")]:
        exact = (q - rho) / (rho * q)
        assert abs((xi(q) - xi(rho)) - exact) < TOL, rho
        ratio = (xi(q) - xi(rho)) / (q - rho)
        assert abs(ratio - 1 / (rho * q)) < TOL, rho
    # ratio -> q^{-2}
    rho = q - mp.mpf(10) ** (-20)
    assert abs((xi(q) - xi(rho)) / (q - rho) - q ** (-2)) < mp.mpf(10) ** (-18)
    # the remainder against the linearization q^{-2}(q-rho) is EXACTLY (q-rho)^2/(rho q^2),
    # so with q - rho = O(n^{-2}) from eq:root-upper it is O(n^{-4})
    for rho in [mp.mpf("0.72"), mp.mpf("0.7299"), mp.mpf("0.1"), mp.mpf("0.9")]:
        rem = xi(q) - xi(rho) - (q - rho) / q ** 2
        assert abs(rem - (q - rho) ** 2 / (rho * q ** 2)) < TOL, rho
        # the exponent 2 in the remainder is not 1 or 3
        if abs(q - rho) > mp.mpf("1e-3"):
            assert abs(rem - (q - rho) ** 1 / (rho * q ** 2)) > mp.mpf(10) ** (-6), rho
            assert abs(rem - (q - rho) ** 3 / (rho * q ** 2)) > mp.mpf(10) ** (-6), rho
    # eq:Cpm divided by p^2 is eq:fugacity-edge-constants
    for pc, tau, f2 in [
        (mp.mpf("0.73"), mp.mpf("1.4"), mp.mpf("2.1")),
        (mp.mpf("0.2"), mp.mpf("0.6"), mp.mpf("5.5")),
    ]:
        C = mp.pi ** 2 / 2 * pc ** 2 * f2 * tau ** 2
        assert abs(C / pc ** 2 - mp.pi ** 2 / 2 * f2 * tau ** 2) < TOL, (pc, tau, f2)
    print("  (6) exact xi(q)-xi(rho) = (q-rho)/(rho q); C/p^2 loses p  OK")


# --------------------------------------------------------------------------
# (7) the quantile and the counting inversion
# --------------------------------------------------------------------------
def check_quantile():
    # a concrete band [c,d] and an inverse-square-root edge density, normalized;
    # F(p) = mu([p,d]) is continuous, strictly decreasing, F(c)=1, F(d)=0.
    c, d = mp.mpf("0.2"), mp.mpf("0.8")

    def F(p):
        # mu([p,d]) for the arcsine law on [c,d]: 1 - (2/pi) arcsin sqrt((p-c)/(d-c))
        return 1 - 2 / mp.pi * mp.asin(mp.sqrt((p - c) / (d - c)))

    assert abs(F(c) - 1) < TOL
    assert abs(F(d)) < TOL
    grid = [c + (d - c) * mp.mpf(i) / 200 for i in range(201)]
    for a, b in zip(grid, grid[1:]):
        assert F(a) > F(b), (a, b)

    def quantile(u):
        # closed-form inverse of F, checked against F below rather than assumed
        return c + (d - c) * mp.sin(mp.pi / 2 * (1 - u)) ** 2

    for u in [mp.mpf("0.05"), mp.mpf("0.3"), mp.mpf("0.5"), mp.mpf("0.95")]:
        p = quantile(u)
        assert c < p < d, (u, p)
        assert abs(F(p) - u) < mp.mpf(10) ** (-25), (u, p)
    # decreasing quantile
    us = [mp.mpf("0.1"), mp.mpf("0.4"), mp.mpf("0.7")]
    for a, b in zip(us, us[1:]):
        assert quantile(a) > quantile(b), (a, b)

    # the inversion of eq:clock-counting: given |(n-k) F(rho_{n,j}) - j| <= Cst,
    # setting eta := (n-k) F(rho) - j gives rho = q((j+eta)/(n-k)) with |eta| <= Cst
    k, Cst = 3, mp.mpf(2)
    for n in [40, 120]:
        m = n - k
        for j in range(1, 8):
            rho = quantile(mp.mpf(j) / m)  # a zero placed by the clock law
            eta = m * F(rho) - j
            assert abs(eta) <= Cst, (n, j, eta)
            assert abs(quantile((j + eta) / m) - rho) < mp.mpf(10) ** (-25), (n, j)

    # the index range 1 <= j <= n-k is load-bearing, not decoration: F maps (c,d)
    # into (0,1), so (n-k) F(rho) < n-k for every admissible rho, and at fixed n
    # the discrepancy |(n-k) F(rho) - j| is at least j - (n-k).  A counting
    # hypothesis quantified over all j at fixed n is therefore unsatisfiable.
    n, k = 40, 3
    m = n - k
    for j in [m + 10, m + 100, m + 10 ** 4]:
        best = min(abs(m * F(quantile(u)) - j)
                   for u in [mp.mpf(i) / 50 for i in range(1, 50)])
        assert best >= j - m, (n, j, best)
    assert min(abs(m * F(quantile(u)) - (m + 10 ** 4))
               for u in [mp.mpf(i) / 50 for i in range(1, 50)]) > mp.mpf(9000)
    print("  (7) quantile is a decreasing continuous bijection; inversion OK")
    print("      (the counting bound needs its 1 <= j <= n-k guard to be satisfiable)")


# --------------------------------------------------------------------------
# (8) the spacing algebra
# --------------------------------------------------------------------------
def check_spacing():
    for n in [10, 100, 1000]:
        for mu1 in [mp.mpf("0.4"), mp.mpf(3)]:
            theta1 = -mp.pi * mu1
            assert abs(mp.pi / (n * abs(theta1)) - 1 / (n * mu1)) < TOL, (n, mu1)
    # |1/(n-k) - 1/n| <= 2k/n^2 whenever 2k <= n, the boundary 2k = n included;
    # the bound is exactly attained there, so the constant 2 cannot be lowered
    for k in range(1, 9):
        for n in range(2 * k, 2 * k + 400, 7):
            gap = abs(mp.mpf(1) / (n - k) - mp.mpf(1) / n)
            assert gap <= 2 * k / mp.mpf(n) ** 2, (n, k, gap)
        n = 2 * k
        gap = abs(mp.mpf(1) / (n - k) - mp.mpf(1) / n)
        assert abs(gap - 2 * k / mp.mpf(n) ** 2) < TOL, (n, k, gap)
    # below the threshold 2k <= n the constant 2 is not enough
    k, n = 5, 6
    assert abs(mp.mpf(1) / (n - k) - mp.mpf(1) / n) > 2 * k / mp.mpf(n) ** 2
    print("  (8) pi/(n|Theta'|) = 1/(n mu'), and n -> n-k costs O(n^{-2})  OK")


if __name__ == "__main__":
    check_zero_lattice()
    check_branch_independence()
    check_sign_change()
    check_coordinate()
    check_self_dual()
    check_edge_rescaling()
    check_quantile()
    check_spacing()
    print("ALL PASS")
