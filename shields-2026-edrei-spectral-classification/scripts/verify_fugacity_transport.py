r"""Paper sections 9 and 10 -- subsec:bands-fugacity (sec:bands) and subsec:rational-atoms (sec:rational).

The coordinate eq:fugacity-coordinate, read as the map xi(p) = -(1-p)/p with
inverse p(xi) = 1/(1-xi), transports the limiting objects of the odd-rank pencil
and not only the finite ones.  The transported statements split by stratum, and
this script checks both halves:

  cor:fugacity-transport, on the generic bi-infinite stratum -- checks (1)-(3);
  rem:rational-fugacity-atoms, on the rational strata      -- check (4).

CHECKED HERE, each as a failing assertion.

  (1) The zeros push forward exactly.  eq:fugacity-zeros says the fugacity zeros
      are the images of the parameter zeros; the consequence used in the proof is
      that the two empirical distribution functions agree at every degree,
          #{ j : xi(rho_j) <= x }  =  #{ j : rho_j <= p(x) },
      which is what makes the limit of the second the pushforward of the first.

  (2) eq:fugacity-density.  The Jacobian is p(xi)^2 and no other power: the
      derivative dp/dxi is p(xi)^2 to working precision, and the two routes
          int g(xi(p)) w(p) dp     and     int g(x) w(p(x)) p(x)^2 dx
      agree for a test pair (g, w).  Replacing the exponent 2 by 1 or 3 breaks
      the second check, so the exponent is what is being tested.

  (3) eq:fugacity-edges and eq:fugacity-edge-constants.  The edge constants
      rescale by p_{k,+-}^{-2}: the local linearization ratio
          ( xi(p_{k,+}) - xi(rho) ) / ( p_{k,+} - rho )
      tends to p_{k,+}^{-2} as rho climbs to the endpoint along the finite
      arrays, and the rescaling cancels the explicit p_{k,+-}^2 of eq:Cpm,
      leaving +-(pi^2/2) f''(tau_{k,+-}) tau_{k,+-}^2.

  (4) rem:rational-fugacity-atoms.  xi(0+) = -infinity and xi(1) = 0, so on a
      rational stratum with a > b and k > b the endpoint mass theta_0 of
      eq:atomic-measure is the only mass leaving every compact set: the endpoint
      multiplicity eq:delta0 has density theta_0, and 1 - theta_0 stays on the
      finite axis.  This is why the corollary above is stated for a support
      compactly contained in (0,1) and the atom statement is made separately.

  (5) The same edge identity on the stratum the corollary is stated on.  Checks
      (1)-(3) run on rational symbols, where the endpoint data p_{k,+-} and
      C_{k,+-} are computable in closed form; the corollary's items (2) and (3)
      are stated on the generic bi-infinite stratum, so the geometric q-Edrei
      symbol of thm:q-rank-order is carried through the same identities at
      q = 1/2, k = 3, where a = b = infinity.  Two things are added there that
      the rational cases cannot supply: the transported band of item (2) is
      exhibited as a compact subinterval of (-infinity, 0), and self-duality
      gives an independent reading of the map -- D_q^vee = D_q forces
      p_{k,-} = 1 - p_{k,+}, so xi carries Edrei duality p -> 1-p to the
      inversion xi -> 1/xi, and the fugacity band is inversion-symmetric.

Symbols used: two two-sided rational ones with gamma = 0, simple factors and
a = b, so the limiting measure carries no endpoint atom and the band of
thm:compact-band exists at every odd k < R; one rational with a > b for item
(4); and the bi-infinite D_q for item (5).
"""
import mpmath as mp

mp.mp.dps = 40

TOL = mp.mpf(10) ** (-25)


# --------------------------------------------------------------------------
# the symbol
# --------------------------------------------------------------------------
def poly_from_roots(rs, sign):
    """Coefficients of prod_i (1 + sign*r_i t), ascending."""
    c = [mp.mpf(1)]
    for r in rs:
        nc = [mp.mpf(0)] * (len(c) + 1)
        for i, ci in enumerate(c):
            nc[i] += ci
            nc[i + 1] += sign * r * ci
        c = nc
    return c


def polyval(c, t):
    s = mp.mpf(0)
    for ci in reversed(c):
        s = s * t + ci
    return s


class Symbol:
    """f = A/C with A = prod(1 - alpha_i t), C = prod(1 + beta_j t), gamma = 0."""

    def __init__(self, alphas, betas):
        self.alphas = [mp.mpf(a) for a in alphas]
        self.betas = [mp.mpf(b) for b in betas]
        self.A = poly_from_roots(self.alphas, -1)
        self.C = poly_from_roots(self.betas, +1)
        self.a, self.b = len(self.alphas), len(self.betas)
        self.R = max(self.a, self.b)
        self.x = sorted(1 / a for a in self.alphas)   # positive zeros of A
        self.y = sorted(1 / b for b in self.betas)    # y_j, poles at -y_j

    def f(self, t):
        return polyval(self.A, t) / polyval(self.C, t)

    def logderiv(self, t):
        """f'/f, whose zeros in a gap are the critical points of f."""
        s = mp.mpf(0)
        for a in self.alphas:
            s -= a / (1 - a * t)
        for b in self.betas:
            s -= b / (1 + b * t)
        return s

    def B(self, p, mmax):
        """B_0..B_mmax of eq:intro-pencil at the numeric parameter p."""
        h = [(1 - p) * self.C[i] + p * (self.A[i] if i < len(self.A) else 0)
             for i in range(max(len(self.A), len(self.C)))]
        h += [mp.mpf(0)] * (mmax + 1)
        c = list(self.C) + [mp.mpf(0)] * (mmax + 1)
        Bs = [mp.mpf(0)] * (mmax + 1)
        Bs[0] = c[0] / h[0]
        for m in range(1, mmax + 1):
            acc = c[m]
            for i in range(1, m + 1):
                acc -= h[i] * Bs[m - i]
            Bs[m] = acc / h[0]
        return Bs

    def P(self, n, k, p):
        """P_{n,k}(p) via the dual Jacobi-Trudi form eq:dualJT-main."""
        Bs = self.B(p, n + k)
        M = mp.matrix(k, k)
        for i in range(1, k + 1):
            for j in range(1, k + 1):
                M[i - 1, j - 1] = Bs[n - i + j]
        return mp.det(M) / p ** k

    # ---- band endpoints, eq:pkpm and eq:Cpm ------------------------------
    def tau(self, k, upper):
        if upper:
            lo, hi = self.x[k - 1], self.x[k]
        else:
            lo, hi = -self.y[k], -self.y[k - 1]
        eps = (hi - lo) / mp.mpf(10) ** 12
        return mp.findroot(self.logderiv, (lo + eps, hi - eps), solver="bisect",
                           tol=TOL)

    def endpoint(self, k, upper):
        tau = self.tau(k, upper)
        p = 1 / (1 - self.f(tau))
        f2 = mp.diff(self.f, tau, 2)
        sgn = mp.mpf(1) if upper else mp.mpf(-1)
        C = sgn * mp.pi ** 2 / 2 * p ** 2 * f2 * tau ** 2
        return tau, p, C, f2


# --------------------------------------------------------------------------
# the fugacity map, eq:fugacity-coordinate
# --------------------------------------------------------------------------
def xi_of(p):
    return -(1 - p) / p


def p_of(x):
    return 1 / (1 - x)


def zeros_of_P(sym, n, k, ngrid=6000, span=60):
    """All zeros of P_{n,k} in (0,1), ascending.

    The grid is uniform in the logistic variable u, p = 1/(1+e^{-u}), which
    resolves both ends: zeros of the reduced arrays crowd toward 0 and 1 and a
    grid uniform in p misses them.
    """
    g = [1 / (1 + mp.exp(-mp.mpf(2 * span) * i / ngrid + span))
         for i in range(ngrid + 1)]
    vals = [sym.P(n, k, p) for p in g]
    out = []
    for i in range(ngrid):
        if vals[i] == 0:
            out.append(g[i])
        elif mp.sign(vals[i]) != mp.sign(vals[i + 1]):
            out.append(mp.findroot(lambda p: sym.P(n, k, p),
                                   (g[i], g[i + 1]), solver="bisect", tol=TOL))
    return sorted(out)


# ==========================================================================
S1 = Symbol([1, mp.mpf(1) / 2, mp.mpf(1) / 3, mp.mpf(1) / 4, mp.mpf(1) / 5],
            [mp.mpf(1) / 2, mp.mpf(1) / 3, mp.mpf(1) / 4, mp.mpf(1) / 5,
             mp.mpf(1) / 6])
S2 = Symbol([1, mp.mpf(2) / 5, mp.mpf(1) / 4, mp.mpf(1) / 7],
            [mp.mpf(2) / 3, mp.mpf(1) / 3, mp.mpf(1) / 5, mp.mpf(1) / 9])

CASES = [("S1", S1, 1), ("S1", S1, 3), ("S2", S2, 1), ("S2", S2, 3)]

print("=" * 74)
print("(1) exact pushforward of the finite zero arrays")
print("=" * 74)
for name, sym, k in CASES:
    n = 24
    rho = zeros_of_P(sym, n, k)
    assert len(rho) == n - k, (name, k, len(rho), n - k)
    xz = [xi_of(r) for r in rho]
    # monotone, so the images are ordered the same way and the two counting
    # functions agree at every test point
    assert all(xz[i] < xz[i + 1] for i in range(len(xz) - 1)), (name, k)
    for i in range(1, 60):
        x = -mp.mpf(60) / i
        left = sum(1 for v in xz if v <= x)
        right = sum(1 for r in rho if r <= p_of(x))
        assert left == right, (name, k, i, left, right)
    # the map really is the inverse pair of eq:fugacity-coordinate
    for r in rho:
        assert abs(p_of(xi_of(r)) - r) < TOL, (name, k, r)
    print(f"  {name} k={k}: {len(rho)} zeros, CDFs agree at 59 test points, "
          f"xi in [{mp.nstr(xz[0], 8)}, {mp.nstr(xz[-1], 8)}]")

print()
print("=" * 74)
print("(2) eq:fugacity-density -- the Jacobian exponent is 2")
print("=" * 74)
for i in range(1, 12):
    x = -mp.mpf(i) / 3
    assert abs(mp.diff(p_of, x) - p_of(x) ** 2) < TOL, x
print("  dp/dxi = p(xi)^2 to 1e-25 at 11 points of the negative axis")


def g(x):
    return mp.exp(x) / (1 + x ** 2)


def w(p):
    return 6 * p * (1 - p)          # a probability density on (0,1)


route_p = mp.quad(lambda p: g(xi_of(p)) * w(p), [mp.mpf(1) / 10 ** 4, 1])
route_x = mp.quad(lambda x: g(x) * w(p_of(x)) * p_of(x) ** 2,
                  [-mp.mpf(10) ** 4, xi_of(1 - mp.mpf(1) / 10 ** 12)])
assert abs(route_p - route_x) < mp.mpf(10) ** (-12), (route_p, route_x)
print(f"  int g(xi(p)) w(p) dp   = {mp.nstr(route_p, 16)}")
print(f"  int g w(p) p(xi)^2 dxi = {mp.nstr(route_x, 16)}")
for bad in (1, 3):
    r = mp.quad(lambda x: g(x) * w(p_of(x)) * p_of(x) ** bad,
                [-mp.mpf(10) ** 4, xi_of(1 - mp.mpf(1) / 10 ** 12)])
    assert abs(route_p - r) > mp.mpf(10) ** (-3), (bad, r)
    print(f"  exponent {bad} instead of 2 disagrees by "
          f"{mp.nstr(abs(route_p - r), 6)}  (so the exponent is tested)")

print()
print("=" * 74)
print("(3) eq:fugacity-edges / eq:fugacity-edge-constants")
print("=" * 74)
for name, sym, k in CASES:
    for upper in (True, False):
        tau, pk, Ck, f2 = sym.endpoint(k, upper)
        sgn = mp.mpf(1) if upper else mp.mpf(-1)
        # the rescaling cancels the explicit factor of eq:Cpm
        closed = sgn * mp.pi ** 2 / 2 * f2 * tau ** 2
        assert abs(pk ** (-2) * Ck - closed) < TOL, (name, k, upper)
        assert Ck > 0 and 0 < pk < 1, (name, k, upper, Ck, pk)
        print(f"  {name} k={k} {'upper' if upper else 'lower'}: "
              f"p={mp.nstr(pk, 10)}  C={mp.nstr(Ck, 10)}  "
              f"p^-2 C = {mp.nstr(pk ** -2 * Ck, 12)} = "
              f"{'+' if upper else '-'}(pi^2/2) f''(tau) tau^2")

print()
for name, sym, k in CASES:
    _, pk, _, _ = sym.endpoint(k, True)
    target = pk ** (-2)
    prev = None
    for n in (14, 20, 28, 38):
        rho = zeros_of_P(sym, n, k)
        top = rho[-1]
        assert top < pk, (name, k, n, top, pk)
        ratio = (xi_of(pk) - xi_of(top)) / (pk - top)
        err = abs(ratio - target)
        if prev is not None:
            assert err < prev, (name, k, n, err, prev)
        prev = err
    assert err < mp.mpf(1) / 100 * target, (name, k, err, target)
    print(f"  {name} k={k}: linearization ratio -> p_(k,+)^-2 = "
          f"{mp.nstr(target, 10)}, residual {mp.nstr(err, 4)} at n=38, "
          f"monotonically decreasing")

print()
print("=" * 74)
print("(4) rem:rational-fugacity-atoms -- theta_0 leaves every compact set")
print("=" * 74)
for p in (mp.mpf(1) / 10 ** 3, mp.mpf(1) / 10 ** 6, mp.mpf(1) / 10 ** 9):
    assert xi_of(p) < -1 / (2 * p), p
assert xi_of(mp.mpf(1)) == 0
print("  xi(p) -> -infinity as p -> 0+, and xi(1) = 0 exactly")

S3 = Symbol([1, mp.mpf(1) / 2, mp.mpf(1) / 3, mp.mpf(1) / 4, mp.mpf(1) / 5],
            [mp.mpf(1) / 2, mp.mpf(1) / 3])
k = 3
assert S3.a > S3.b and k > S3.b and k < S3.R
theta0 = mp.mpf(k - S3.b) / (S3.a - S3.b)


def delta0(n, k, a, b):
    """eq:delta0."""
    return sum(int(mp.ceil(mp.mpf(n - a - j + 1) / (a - b)))
               for j in range(1, k - b + 1))


prev = None
for n in (200, 2000, 20000, 200000):
    d = delta0(n, k, S3.a, S3.b)
    err = abs(mp.mpf(d) / (n - k) - theta0)
    if prev is not None:
        assert err < prev, (n, err, prev)
    prev = err
assert err < mp.mpf(1) / 10 ** 4
print(f"  a={S3.a} b={S3.b} k={k}: theta_0 = {mp.nstr(theta0, 8)}, "
      f"delta_0(n,k)/(n-k) -> theta_0, residual {mp.nstr(err, 4)} at n=200000")
print(f"  so mass 1 - theta_0 = {mp.nstr(1 - theta0, 8)} stays on the finite "
      f"fugacity axis")

print()
print("=" * 74)
print("(5) the same edge identity on the generic bi-infinite stratum, D_q")
print("=" * 74)

QQ = mp.mpf(1) / 2
MTRUNC = 200            # q^200 < 1e-60 at q = 1/2, far below mp.mp.dps


def fq(t):
    """f = D_q(-t) = prod_{m>=0} (1 - q^m t)/(1 + q^m t); a = b = infinity."""
    r = mp.mpf(1)
    for m in range(MTRUNC):
        qm = QQ ** m
        r *= (1 - qm * t) / (1 + qm * t)
    return r


def fq_dlog(t):
    """(log f)'(t), summed in the form -2 sum q^m/(1 - q^{2m} t^2)."""
    return -2 * mp.fsum(QQ ** m / (1 - QQ ** (2 * m) * t ** 2)
                        for m in range(MTRUNC))


def fq_ddlog(t):
    """(log f)''(t)."""
    return mp.fsum(QQ ** (2 * m) * (1 / (1 + QQ ** m * t) ** 2
                                    - 1 / (1 - QQ ** m * t) ** 2)
                   for m in range(MTRUNC))


kq = 3
lo, hi = QQ ** -(kq - 1), QQ ** -kq          # (x_k, x_{k+1}) = (4, 8) at q=1/2
tauq = {}
tauq[True] = mp.findroot(fq_dlog, (lo * mp.mpf("1.02"), hi * mp.mpf("0.98")),
                         solver="bisect", tol=TOL)
tauq[False] = mp.findroot(fq_dlog, (-hi * mp.mpf("0.98"), -lo * mp.mpf("1.02")),
                          solver="bisect", tol=TOL)
assert lo < tauq[True] < hi, tauq[True]
assert -hi < tauq[False] < -lo, tauq[False]

pq, Cq = {}, {}
for upper in (True, False):
    tau = tauq[upper]
    # at a critical point (log f)' = 0, so f'' = f * (log f)''; the numerical
    # derivative is computed as well, the two routes being independent
    f2_closed = fq(tau) * fq_ddlog(tau)
    f2_diff = mp.diff(fq, tau, 2)
    assert abs(f2_closed - f2_diff) < mp.mpf(10) ** (-20), (upper, f2_closed,
                                                           f2_diff)
    sgn = mp.mpf(1) if upper else mp.mpf(-1)
    pq[upper] = 1 / (1 - fq(tau))
    Cq[upper] = sgn * mp.pi ** 2 / 2 * pq[upper] ** 2 * f2_closed * tau ** 2
    # eq:fugacity-edge-constants, now on the stratum the corollary is stated on
    closed = sgn * mp.pi ** 2 / 2 * f2_closed * tau ** 2
    assert abs(pq[upper] ** (-2) * Cq[upper] - closed) < TOL, upper
    assert Cq[upper] > 0 and 0 < pq[upper] < 1, (upper, Cq[upper], pq[upper])
    print(f"  D_q k=3 {'upper' if upper else 'lower'}: "
          f"tau={mp.nstr(tauq[upper], 12)}  p={mp.nstr(pq[upper], 12)}  "
          f"p^-2 C = {mp.nstr(pq[upper] ** -2 * Cq[upper], 12)}")

# item (2): the transported support is a compact subinterval of (-infinity, 0)
xm, xp = xi_of(pq[False]), xi_of(pq[True])
assert xm < xp < 0 and mp.isfinite(xm), (xm, xp)
print(f"  transported band [xi(p_-), xi(p_+)] = [{mp.nstr(xm, 12)}, "
      f"{mp.nstr(xp, 12)}], compactly inside (-infinity, 0)")

# self-duality: D_q^vee = D_q, so p_- = 1 - p_+ and xi(p_-) = 1/xi(p_+)
assert abs(pq[False] - (1 - pq[True])) < mp.mpf(10) ** (-30), (pq[False],
                                                              pq[True])
assert abs(xm - 1 / xp) < mp.mpf(10) ** (-25), (xm, 1 / xp)
print(f"  self-dual: p_- = 1 - p_+ and xi(p_-) = 1/xi(p_+) = "
      f"{mp.nstr(1 / xp, 12)}, so p -> 1-p becomes xi -> 1/xi")

print()
print("PASS  verify_fugacity_transport.py")
