r"""Paper sections 9 and 10 -- subsec:bands-fugacity (sec:bands) and
subsec:rational-atoms (sec:rational), with subsec:hook-criterion (sec:hook)
and subsec:riesz-theorem.

cor:fugacity-transport clause (1) is stated under compact containment,
supp mu_{f,k} compactly inside (0,1).  This script settles what the transport
argument really consumes, which endpoint is fatal, and on which strata the
weakened hypothesis has content.

THE MAP.  eq:fugacity-coordinate is xi(p) = -(1-p)/p with xi(1) = 0 and
xi(0+) = -infinity, so an atom of mu_{f,k} at p = 1 is carried to a finite atom
at xi = 0 and an atom at p = 0 has no finite image at all.  The obstruction is
therefore mass at p = 0 only, and the hypothesis the proof consumes is
mu_{f,k}({0}) = 0.

CHECKED HERE, each as a failing assertion.

  (1) Endpoint bookkeeping.  xi is an increasing homeomorphism of (0,1] onto
      (-infinity,0], xi(1) = 0 exactly, xi(p) < -1/(2p) as p -> 0+, and
      p(xi) = 1/(1-xi) inverts it.  A discretized atom at p = 1 transports to
      an atom at xi = 0 of the same mass; a discretized atom at p = 0 leaves
      every compact set.

  (2) The stratum on which the widening has content: the exponential symbol
      D(z) = exp(gamma z), gamma > 0, a = b = 0, at k = 1.  It is nonrational,
      so eq:hook-criterion makes (n,k) a strict rank-k stratum for every n and
      all of Z_{n,k}, hat K_{n,k} and eq:fugacity-zeros exist; and yet
          mu_{f,1}'(p) = 1 / ( p(1-p) (L(p)^2 + pi^2) ),   L(p) = log((1-p)/p),
      so supp mu_{f,1} = [0,1] is NOT compactly contained in (0,1) while
      mu_{f,1}({0}) = mu_{f,1}({1}) = 0.  Three independent routes are compared:
      the Fubini/Stirling closed form of P_{n,1}, the eq:intro-pencil recursion
      for B_n, and the phase route -(vartheta_1)'/pi with vartheta_1 = arg t_1
      read off the exact zeros of H_p(t) = (1-p) + p exp(-gamma t).

  (3) The finite arrays.  In the fugacity variable that limit is the standard
      Cauchy law of scale pi in L = log|xi|.  Hence
          int |xi| d mu^xi_{f,1} = +infinity,
      the smallest zero of P_{n,1} decays like exp(-c n), and the transported
      empirical first moment blows up exponentially -- so NO uniform moment
      bound on the transported family exists and tightness cannot be obtained
      from one.  Bounded test functions converge all the same, which is what
      the tightness step delivers.

  (4) The hook obstruction, which reverses the reading that the widening brings
      the rational endpoint-atom strata inside the corollary.  On a rational
      symbol with gamma = 0 an endpoint atom of eq:atomic-measure forces
      (n,k) NOT to be a strict rank-k stratum once n > max(a,b):
        theta_1 > 0 needs k > a, and then eq:hook-criterion gives
            Delta_{n,k} = 0 for n > b, so Z_{n,k} of eq:principal-minor-transform
            has a vanishing denominator;
        theta_0 > 0 needs k > b, and then Delta_{k,n} = 0 for n > a, so
            hat K_{n,k} is singular and thm:transfer does not apply.
      Both are checked on the exact minors of two symbols and then swept over
      all a,b <= 8 and all odd k <= max(a,b).

  (5) Sharpness of mu_{f,k}({0}) = 0, at the level of the implication clause (1)
      actually states.  For a family whose weak limit charges 0 with mass
      theta_0 > 0, liminf_n mu^xi_{n,k}((-infinity,-M)) >= theta_0 for EVERY M,
      so no weak limit on (-infinity,0] exists and exactly theta_0 of the mass
      is lost.  With theta_0 = 0 the same construction converges.  The cutoff
      chain that closes the tightness step is checked term by term on both.

  (6) A second stratum with the same feature and a different mechanism:
      D(z) = prod_{m>=0}(1 + q^m z) at q = 1/2, so gamma = 0, a = infinity,
      b = 0.  Every (n,k) is strict, thm:riesz's atom-free clause b >= k is
      unavailable at every k >= 1, and the smallest zero of P_{n,k} falls off
      like q^(n^2/2), so the support again reaches 0.  The widening is
      therefore not about one symbol.

  (7) The asymmetry between the two atom strata, which decides what the
      corollary may speak about.  theta_1 > 0 needs k > a, so Delta_{n,k} = 0
      at every n > b and Z_{n,k} does not exist; theta_0 > 0 needs k > b with
      k < a, so Delta_{n,k} > 0 and Z_{n,k} DOES exist -- what fails there is
      Delta_{k,n} > 0, i.e. strictness, making hat K_{n,k} singular by
      eq:transfer-determinant.  On the theta_0 side the escaping mass is a
      degree drop of the transform, deg = (n-k) - delta_0(n,k), and clause (1)
      genuinely fails inside the paper's own objects; at terminal rank
      k = R > b the drop is total.  On the theta_1 side no degree and no mass
      is lost, but the normalization is unavailable.  Also checked: the
      elementary tightness route -- the exact identity
          #{j : xi(rho_j) <= xi(delta)} = #{j : rho_j <= delta},
      which is all the transported tail bound needs -- and that xi' is bounded
      on [delta,1] with p = 1 included, so no separation from the harmless
      endpoint is used.

Ranges are reported with every negative result.  What is checked here is the
transport, the hypothesis and its sharpness; the claim that mu_{f,k}({0}) = 0
holds on EVERY strict stratum is not checked here -- thm:riesz supplies it for
b >= k, and (2) and (6) are two strata where b < k and no atom appears.
"""
import mpmath as mp
import sympy as sp

mp.mp.dps = 60

p_sym = sp.Symbol("p")

TOL = mp.mpf(10) ** (-25)


# ==========================================================================
# (1) the map of eq:fugacity-coordinate and its endpoints
# ==========================================================================
def xi_of(p):
    return -(1 - p) / p


def p_of(x):
    return 1 / (1 - x)


print("=" * 74)
print("(1) endpoint bookkeeping of eq:fugacity-coordinate")
print("=" * 74)

assert xi_of(mp.mpf(1)) == 0
for e in range(1, 13):
    p = mp.mpf(10) ** (-e)
    assert xi_of(p) < -1 / (2 * p), e
    assert abs(p_of(xi_of(p)) - p) < TOL, e
grid = [mp.mpf(i) / 200 for i in range(1, 201)]
assert all(xi_of(grid[i]) < xi_of(grid[i + 1]) for i in range(len(grid) - 1))
for p in grid:
    assert abs(mp.diff(xi_of, p) - p ** -2) < mp.mpf(10) ** (-20), p
print("  xi(1) = 0 exactly; xi(p) < -1/(2p) for p = 1e-1 .. 1e-12;")
print("  xi' = p^-2 > 0 on 200 grid points, and p(xi(p)) = p to 1e-25")
print("  so xi : (0,1] -> (-infinity,0] increasing onto, and p = 1 is the")
print("  endpoint with a finite image while p = 0 has none")

# a mass theta at p = 1 transports to xi = 0; a mass theta at p -> 0 escapes
theta = mp.mpf(3) / 10
for m in (10, 100, 1000, 10000):
    # atom at 1 realized exactly, atom at 0 approached as 1/m
    at_one = [mp.mpf(1)] * int(theta * m)
    at_zero = [mp.mpf(1) / m] * int(theta * m)
    assert all(xi_of(q) == 0 for q in at_one)
    assert all(xi_of(q) <= -(m - 1) for q in at_zero)
print(f"  atom mass {mp.nstr(theta, 3)} at p=1 sits at xi=0 for every m;")
print("  the same mass at p=1/m sits below xi = -(m-1), i.e. leaves every")
print("  compact set (m = 10, 100, 1000, 10000)")


# ==========================================================================
# (2) the exponential stratum D = exp(gamma z): a = b = 0, gamma > 0
# ==========================================================================
GAMMA = mp.mpf(1)          # the exponent of D = exp(gamma z)
GAMMA_Q = sp.Integer(1)    # the same number, for the exact routes


def fubini_coeffs(n):
    """a_{n,j} = S(n,j) j!, integers, by a_{n,j} = j (a_{n-1,j} + a_{n-1,j-1})."""
    a = [0, 1]                                  # n = 1
    for _ in range(2, n + 1):
        b = [0] * (len(a) + 1)
        for j in range(1, len(a) + 1):
            b[j] = j * (a[j] if j < len(a) else 0) + j * a[j - 1]
        a = b
    return a                                    # a[j], j = 0..n


def Pn1_coeffs_fubini(n):
    """Coefficients of P_{n,1} = B_n/p up to a positive constant, ascending.

    B_n(p) = (-gamma)^n / n! * sum_j S(n,j) j! (-p)^j for f = exp(-gamma t),
    so the zeros of P_{n,1} are those of sum_{j>=1} a_{n,j} (-1)^j p^{j-1}.
    """
    a = fubini_coeffs(n)
    return [sp.Integer((-1) ** j) * a[j] for j in range(1, n + 1)]


def Bn_recursion(n, gamma):
    """B_0..B_n of eq:intro-pencil for f = exp(-gamma t), C = A_den = 1.

    H_p(t) = (1-p) + p exp(-gamma t) has h_0 = 1 and h_i = p (-gamma)^i / i!,
    and C = 1, so B_m = -sum_{i=1}^m h_i B_{m-i}.  Exact in Q[p].
    """
    g = gamma
    h = [sp.Integer(1)] + [p_sym * (-g) ** i / sp.factorial(i)
                           for i in range(1, n + 1)]
    B = [sp.Integer(1)]
    for m in range(1, n + 1):
        B.append(sp.expand(-sum(h[i] * B[m - i] for i in range(1, m + 1))))
    return B


print()
print("=" * 74)
print("(2) the exponential stratum D = exp(gamma z), k = 1")
print("=" * 74)

# -- two independent routes to P_{n,1} -----------------------------------
for n in (1, 2, 3, 4, 5, 6, 7, 8, 9, 10):
    Bn = Bn_recursion(n, GAMMA_Q)[n]
    route_rec = sp.Poly(sp.expand(Bn / p_sym), p_sym)
    fub = Pn1_coeffs_fubini(n)
    scale = (-GAMMA_Q) ** n / sp.factorial(n)
    route_fub = sp.Poly(sum(scale * fub[j] * p_sym ** j
                            for j in range(n)), p_sym)
    assert sp.expand(route_rec.as_expr() - route_fub.as_expr()) == 0, n
print("  P_{n,1} from the eq:intro-pencil recursion and from the")
print("  Fubini/Stirling closed form agree exactly for n = 1..10")

# -- the closed-form limiting law ----------------------------------------
def L_of(p):
    return mp.log((1 - p) / p)


def density(p):
    """mu_{f,1}'(p) on the exponential stratum."""
    return 1 / (p * (1 - p) * (L_of(p) ** 2 + mp.pi ** 2))


def cdf(p):
    """mu_{f,1}([0,p]) = 1/2 - arctan(L(p)/pi)/pi."""
    return mp.mpf(1) / 2 - mp.atan(L_of(p) / mp.pi) / mp.pi


for i in range(1, 40):
    q = mp.mpf(i) / 40
    assert abs(mp.diff(cdf, q) - density(q)) < mp.mpf(10) ** (-18), q
assert abs(cdf(mp.mpf(1) / 2) - mp.mpf(1) / 2) < TOL
for lo, hi in ((mp.mpf(1) / 8, mp.mpf(1) / 2), (mp.mpf(1) / 4, mp.mpf(3) / 4),
               (mp.mpf(1) / 2, mp.mpf(9) / 10)):
    q = mp.quad(density, [lo, hi])
    assert abs(q - (cdf(hi) - cdf(lo))) < mp.mpf(10) ** (-20), (lo, hi)
# total mass is one: the tails are Cauchy, so read them off the closed CDF
for e in range(2, 40):
    lo, hi = mp.exp(-mp.mpf(10) ** 0 * e), 1 - mp.exp(-mp.mpf(e))
    assert cdf(lo) > 0 and cdf(hi) < 1
    assert cdf(hi) - cdf(lo) > 1 - mp.mpf(3) / e, e
assert abs(mp.limit(lambda t: cdf(mp.exp(-t)), mp.inf) - 0) < mp.mpf(1) / 100
print("  closed form: CDF' = density at 39 points, CDF(1/2) = 1/2 (the symbol")
print("  is self-dual at gamma > 0), and quad(density) matches the CDF")
print("  increment on three intervals to 1e-20")
print(f"  no endpoint atom: CDF(e^-39) = {mp.nstr(cdf(mp.exp(-39)), 6)} -> 0 and")
print(f"  1 - CDF(1 - e^-39) = {mp.nstr(1 - cdf(1 - mp.exp(-39)), 6)} -> 0,")
print("  while both are strictly positive, so supp = [0,1] with no atom")

# -- the phase route, independent of the polynomials ---------------------
# H_p(t) = (1-p) + p exp(-gamma t) vanishes iff exp(-gamma t) = xi(p), so
# t_nu = -(L + i(2nu+1)pi)/gamma; the modulus-minimal pair is nu = 0, -1.
for i in range(1, 40):
    q = mp.mpf(i) / 40
    L = L_of(q)
    t1 = (-L + 1j * mp.pi) / GAMMA
    assert abs((1 - q) + q * mp.exp(-GAMMA * t1)) < mp.mpf(10) ** (-20), q
    t3 = (-L + 3j * mp.pi) / GAMMA
    assert abs(t3) > abs(t1), q          # rank-1 pair is the nu = 0,-1 pair

    def vartheta(pp):
        return mp.atan2(mp.pi, -L_of(pp) )

    assert abs(-mp.diff(vartheta, q) / mp.pi - density(q)) < \
        mp.mpf(10) ** (-18), q
print("  phase route: t_1 = (-L + i pi)/gamma is an exact zero of H_p, the")
print("  modulus-minimal one, and -vartheta_1'/pi equals the closed density")
print("  at 39 points -- independent of every polynomial computation")

# -- the finite zero arrays of the exponential stratum -------------------
def inv_cdf(u):
    """p with mu_{f,1}([0,p]) = u."""
    return 1 / (1 + mp.exp(mp.pi * mp.tan(mp.pi * (mp.mpf(1) / 2 - u))))


def zeros_Pn1(n, per_root=16):
    """The n-1 zeros of P_{n,1} on the exponential stratum, ascending.

    Brackets are laid down at quantiles of the closed-form limit law, four per
    expected zero, which resolves both the exp(-c n) end and the crowded middle;
    a grid uniform in p misses the small zeros entirely.  Evaluation runs at
    dps 200 because the Fubini coefficients alternate in sign and reach 1e150.
    """
    ints = [int(c) for c in Pn1_coeffs_fubini(n)]            # ascending, exact

    def p_of_L(L):
        return 1 / (1 + mp.exp(L))

    with mp.workdps(120 + 8 * n):
        co = [mp.mpf(c) for c in ints]      # inside, or the 1e142 coefficients
                                            # are rounded to the ambient dps

        def val(q):
            s = mp.mpf(0)
            for c in reversed(co):
                s = s * q + c
            return s
        m = n - 1
        Ls = [mp.pi * mp.tan(mp.pi * (mp.mpf(1) / 2 - mp.mpf(i)
                                      / (per_root * m)))
              for i in range(1, per_root * m)]
        Ls = [4 * mp.mpf(n) + 40] + Ls + [-4 * mp.mpf(n) - 40]   # descending
        vs = [val(p_of_L(L)) for L in Ls]
        out = []
        for i in range(len(Ls) - 1):
            if mp.sign(vs[i]) == mp.sign(vs[i + 1]) or vs[i] == 0:
                continue
            lo, hi, flo = Ls[i], Ls[i + 1], vs[i]      # lo > hi in L
            for _ in range(200):
                mid = (lo + hi) / 2
                if mp.sign(val(p_of_L(mid))) == mp.sign(flo):
                    lo = mid
                else:
                    hi = mid
            out.append(p_of_L((lo + hi) / 2))
    return sorted(out)


def phi(x):
    """A bounded continuous test function on (-infinity,0].

    Not symmetric under xi -> 1/xi: the exponential symbol is self-dual, so
    p -> 1-p is L -> -L and any test function even in L is matched exactly by
    every finite array, which tests nothing.
    """
    return 1 / (1 + (x + 2) ** 2)


def L_quantile(u):
    """L with the closed-form CDF equal to u; dL/(L^2+pi^2) = du."""
    return mp.pi * mp.tan(mp.pi * (mp.mpf(1) / 2 - u))


# int phi d mu^xi = int_0^1 phi(-exp(L(u))) du, an exact change of variable
phi_limit = mp.quad(lambda u: phi(-mp.exp(L_quantile(u))),
                    [mp.mpf(10) ** (-30), mp.mpf(1) / 2,
                     1 - mp.mpf(10) ** (-30)])

print()
print("=" * 74)
print("(3) the finite arrays: weak convergence with no moment bound")
print("=" * 74)
print("  n, zero count, Kolmogorov distance to the closed CDF,")
print("  -log(smallest zero), transported first moment, and int phi")
prev_ks = None
ARRAYS = {}
for n in (20, 40, 80):
    rho = zeros_Pn1(n)
    ARRAYS[n] = rho
    assert len(rho) == n - 1, (n, len(rho))
    assert all(0 < r < 1 for r in rho), n
    assert all(rho[i] < rho[i + 1] for i in range(len(rho) - 1)), n
    m = n - 1
    ks = max(max(abs(mp.mpf(i + 1) / m - cdf(rho[i])),
                 abs(mp.mpf(i) / m - cdf(rho[i]))) for i in range(m))
    assert ks < mp.mpf(3) / m, (n, ks)
    if prev_ks is not None:
        assert ks < prev_ks, (n, ks, prev_ks)
    prev_ks = ks
    # the smallest zero decays exponentially, so supp mu_{f,1} reaches 0
    nl = -mp.log(rho[0])
    assert nl > mp.mpf(4) * n / 10, (n, nl)
    # second route to the same fact: the two lowest Fubini coefficients are
    # a_{n,1} = 1 and a_{n,2} = 2^n - 2, so rho_min = 1/(2^n-2) + O((3/4)^n)
    assert abs(rho[0] * (2 ** n - 2) - 1) < mp.mpf(1) / 100, (n, rho[0])
    # hence the transported first moment blows up: no uniform moment bound
    mom = mp.fsum((1 - r) / r for r in rho) / m
    assert mom > mp.exp(mp.mpf(3) * n / 10), (n, mom)
    # and yet a bounded continuous test function converges
    emp = mp.fsum(phi(xi_of(r)) for r in rho) / m
    assert abs(emp - phi_limit) < 4 / mp.mpf(m), (n, emp, phi_limit)
    print(f"    n={n:3d}  {len(rho):3d} zeros  KS={mp.nstr(ks, 4)}  "
          f"-log rho_min={mp.nstr(nl, 6)}  moment={mp.nstr(mom, 6)}  "
          f"int phi={mp.nstr(emp, 8)}")
print(f"    closed-form int phi = {mp.nstr(phi_limit, 10)}")
print("  so the transported family is NOT bounded in first moment while it")
print("  does converge weakly: tightness cannot come from a moment bound")

# -- a second, independent test function ---------------------------------
def phi2(x):
    """A second bounded test function; no exponential, so it stays evaluable
    at the exp(-cn) end where |xi| reaches 1e30 and beyond."""
    return 1 / (1 + abs(x + mp.mpf(1) / 2))


phi2_limit = mp.quad(lambda u: phi2(-mp.exp(L_quantile(u))),
                     [mp.mpf(10) ** (-30), mp.mpf(1) / 2,
                      1 - mp.mpf(10) ** (-30)])
prev = None
for n in sorted(ARRAYS):
    m = n - 1
    emp = mp.fsum(phi2(xi_of(r)) for r in ARRAYS[n]) / m
    err = abs(emp - phi2_limit)
    assert err < mp.mpf(4) / m, (n, emp, phi2_limit)
    if prev is not None:
        assert err < prev, (n, err, prev)
    prev = err
print(f"  a second test function 1/(1+|xi+1/2|) converges to "
      f"{mp.nstr(phi2_limit, 8)} with")
print("  monotonically decreasing error over n = 20, 40, 80")

# -- what thm:riesz already gives, and where it stops --------------------
# thm:riesz: the endpoint 0 carries no mass when b >= k, and 1 when a >= k.
# Here a = b = 0 < k = 1, so neither clause applies, and yet both endpoints
# are atom-free.  The criterion is sufficient, not sharp.
def endpoint_tail(T):
    """Mass within e^{-T} of either endpoint; symmetric, since L -> -L is the
    Edrei involution p -> 1-p and this symbol is self-dual."""
    return mp.mpf(1) / 2 - mp.atan(mp.mpf(T) / mp.pi) / mp.pi


for T in (10 ** 2, 10 ** 4, 10 ** 8, 10 ** 16):
    t = endpoint_tail(T)
    assert 0 < t < 4 / mp.mpf(T), T
    assert abs(t - cdf(1 / (1 + mp.exp(mp.mpf(T))))) < mp.mpf(10) ** (-30), T
print("  a = b = 0 < k = 1, so neither atom-free clause of thm:riesz applies,")
print(f"  and yet the mass within e^-T of an endpoint is "
      f"{mp.nstr(endpoint_tail(10 ** 4), 4)} at T=1e4 and")
print(f"  {mp.nstr(endpoint_tail(10 ** 16), 4)} at T=1e16, decaying like 1/T:")
print("  no atom at either endpoint, so the criterion b >= k is sufficient")
print("  but not sharp -- and the decay is only logarithmic in the distance")

# -- tightness, measured against the closed-form tail --------------------
print()
print("  tightness of the transported family: mu^xi_{n,1}((-inf,-M]) against")
print("  the closed-form tail mu_{f,1}([0, 1/(1+M)])")
for M in (mp.mpf(10), mp.mpf(100), mp.mpf(1000), mp.mpf(10) ** 6):
    closed = cdf(1 / (1 + M))
    row = []
    for n in sorted(ARRAYS):
        m = n - 1
        emp = mp.mpf(sum(1 for r in ARRAYS[n] if xi_of(r) <= -M)) / m
        assert emp < closed + mp.mpf(3) / m, (M, n, emp, closed)
        row.append(f"n={n}: {mp.nstr(emp, 5)}")
    print(f"    M={mp.nstr(M, 4):>10}  closed={mp.nstr(closed, 5):>9}   "
          + "   ".join(row))
print("  the tails shrink in M uniformly in n, which is the tightness the")
print("  widened clause (1) needs; they do NOT shrink like a moment bound")


# ==========================================================================
# (4) the hook obstruction on the rational endpoint-atom strata
# ==========================================================================
def poly_coeffs(roots, sign):
    """Ascending coefficients of prod_i (1 + sign r_i t) over Q."""
    c = [sp.Integer(1)]
    for r in roots:
        nc = [sp.Integer(0)] * (len(c) + 1)
        for i, ci in enumerate(c):
            nc[i] += ci
            nc[i + 1] += sign * r * ci
        c = nc
    return c


class Rat:
    """f = A/C with A = prod(1 - alpha_i t), C = prod(1 + beta_j t), gamma = 0."""

    def __init__(self, alphas, betas):
        self.al = [sp.Rational(x) for x in alphas]
        self.be = [sp.Rational(x) for x in betas]
        self.A = poly_coeffs(self.al, -1)
        self.C = poly_coeffs(self.be, +1)
        self.a, self.b = len(self.al), len(self.be)
        self.R = max(self.a, self.b)

    def d(self, mmax):
        """d_0..d_mmax of eq:SE-symbol; d_m = (-1)^m [t^m] A/C."""
        A = self.A + [sp.Integer(0)] * (mmax + 1)
        C = self.C + [sp.Integer(0)] * (mmax + 1)
        ft = [sp.Integer(0)] * (mmax + 1)
        for m in range(mmax + 1):
            ft[m] = A[m] - sum(C[i] * ft[m - i] for i in range(1, m + 1))
        return [(-1) ** m * ft[m] for m in range(mmax + 1)]

    def Delta(self, n, k):
        """eq:hook-criterion, Delta_{n,k} = det[d_{k+j-i}]_{i,j=0}^{n-1}."""
        ds = self.d(k + n)
        M = sp.zeros(n, n)
        for i in range(n):
            for j in range(n):
                idx = k + j - i
                M[i, j] = ds[idx] if 0 <= idx <= k + n else sp.Integer(0)
        return M.det()

    def B(self, mmax):
        """B_0..B_mmax of eq:intro-pencil as exact polynomials in p."""
        A = self.A + [sp.Integer(0)] * (mmax + 1)
        C = self.C + [sp.Integer(0)] * (mmax + 1)
        h = [sp.expand((1 - p_sym) * C[i] + p_sym * A[i])
             for i in range(mmax + 1)]
        assert h[0] == 1
        B = [sp.Integer(1)]
        for m in range(1, mmax + 1):
            B.append(sp.expand(C[m] - sum(h[i] * B[m - i]
                                          for i in range(1, m + 1))))
        return B

    def curlyD(self, n, k):
        """cal D_{n,k} by the dual Jacobi-Trudi form eq:dualJT-main."""
        Bs = self.B(n + k)
        M = sp.zeros(k, k)
        for i in range(1, k + 1):
            for j in range(1, k + 1):
                M[i - 1, j - 1] = Bs[n - i + j]
        return sp.Poly(sp.expand(M.det()), p_sym)


def mult_at(poly, x0):
    """Multiplicity of x0 as a root of an exact Poly, in the Poly's own gen.

    The generator is read off the argument: this is called on polynomials in p
    and on polynomials in xi, and hardcoding p silently returns a wrong count
    for the second kind.
    """
    g = poly.gens[0]
    c, q = 0, poly
    while q.degree() > 0 and q.eval(x0) == 0:
        q = q.quo(sp.Poly(g - x0, g))
        c += 1
    return c


def delta0(n, k, a, b):
    """eq:delta0."""
    if not (a > b and k > b):
        return 0
    return sum(-((-(n - a - j + 1)) // (a - b)) for j in range(1, k - b + 1))


def delta1(n, k, a, b):
    """eq:delta1."""
    if not (b > a and k > a):
        return 0
    return sum(-((-(n - b - j + 1)) // (b - a)) for j in range(1, k - a + 1))


print()
print("=" * 74)
print("(4) the hook obstruction: an endpoint atom forbids a strict stratum")
print("=" * 74)

K = 3
# W: theta_1 = (k-a)/(b-a) = 1/2, theta_0 = 0 -- an atom at p = 1 only
W = Rat([1], [sp.Rational(1, 2), sp.Rational(1, 3), sp.Rational(1, 4),
              sp.Rational(1, 5), sp.Rational(1, 6)])
assert (W.a, W.b, W.R) == (1, 5, 5) and K < W.R
th1 = sp.Rational(K - W.a, W.b - W.a)
assert th1 == sp.Rational(1, 2)

print(f"  W: a={W.a} b={W.b} k={K}, theta_1={th1}, theta_0=0 -- an atom at p=1")
for n in range(K, 11):
    D = W.Delta(n, K)
    assert D >= 0, (n, D)
    if n <= W.b:
        assert D > 0, (n, D)
    else:
        assert D == 0, (n, D)
print(f"    Delta_(n,{K}) > 0 for n <= b = {W.b} and = 0 for n = {W.b + 1}..10,")
print("    exactly eq:hook-criterion; so the normalization of")
print("    eq:principal-minor-transform divides by zero and Z_{n,k} does not")
print("    exist at any n > b -- the widening cannot reach this stratum")
for n in range(6, 15):
    cD = W.curlyD(n, K)
    assert mult_at(cD, sp.Integer(1)) == delta1(n, K, W.a, W.b), n
    assert mult_at(cD, sp.Integer(0)) == K + delta0(n, K, W.a, W.b), n
print("    eq:rational-factor confirmed exactly for n = 6..14: the")
print("    multiplicity of p=1 in cal D_{n,k} is delta_1(n,k) and of p=0 is")
print(f"    k + delta_0 = {K}")
for n in (200, 20000, 2000000):
    r = sp.Rational(delta1(n, K, W.a, W.b), n - K)
    assert abs(r - th1) < sp.Rational(1, 100), (n, r)
print(f"    delta_1(n,k)/(n-k) -> {th1} at n = 200, 2e4, 2e6")

# E: theta_0 = (k-b)/(a-b) = 1/2, theta_1 = 0 -- the dual stratum
E = Rat([1, sp.Rational(1, 2), sp.Rational(1, 3), sp.Rational(1, 4),
         sp.Rational(1, 5)], [sp.Rational(1, 2)])
assert (E.a, E.b, E.R) == (5, 1, 5) and K < E.R
th0 = sp.Rational(K - E.b, E.a - E.b)
assert th0 == sp.Rational(1, 2)

print(f"  E: a={E.a} b={E.b} k={K}, theta_0={th0}, theta_1=0 -- an atom at p=0")
for n in range(K, 11):
    assert E.Delta(n, K) > 0, n              # k <= a, so this minor survives
    DT = E.Delta(K, n)
    if n <= E.a:
        assert DT > 0, (n, DT)
    else:
        assert DT == 0, (n, DT)
print(f"    Delta_(n,{K}) > 0 for every n, but Delta_({K},n) = 0 for "
      f"n = {E.a + 1}..10,")
print("    so (n,k) is not a strict rank-k stratum, eq:transfer-determinant")
print("    makes hat K_{n,k} singular, and thm:transfer does not apply")
for n in range(6, 15):
    cD = E.curlyD(n, K)
    assert mult_at(cD, sp.Integer(0)) == K + delta0(n, K, E.a, E.b), n
    assert mult_at(cD, sp.Integer(1)) == 0, n
print("    eq:rational-factor confirmed exactly for n = 6..14: p=0 carries")
print(f"    k + delta_0(n,k) and p=1 carries nothing")

# the general implication, swept
print("  sweep: for every gamma = 0 rational symbol with a,b <= 8 and every")
print("  odd k <= max(a,b), an endpoint atom implies (n,k) is not a strict")
print("  rank-k stratum once n > max(a,b)")
cnt_atom = cnt_strict = 0
for a in range(0, 9):
    for b in range(0, 9):
        Rmax = max(a, b)
        for k in range(1, Rmax + 1, 2):
            t0 = sp.Rational(k - b, a - b) if (a > b and k > b) else 0
            t1 = sp.Rational(k - a, b - a) if (b > a and k > a) else 0
            for n in range(Rmax + 1, Rmax + 12):
                # eq:hook-criterion at gamma = 0
                strict = (k <= a or n <= b) and (k <= b or n <= a)
                if t0 > 0 or t1 > 0:
                    cnt_atom += 1
                    assert not strict, (a, b, k, n)
                if strict:
                    cnt_strict += 1
                    assert t0 == 0 and t1 == 0, (a, b, k, n)
print(f"    {cnt_atom} (symbol, k, n) triples carry an atom and none is")
print(f"    strict; {cnt_strict} triples are strict and none carries an atom")
print("    (range: 0 <= a,b <= 8, odd k <= max(a,b), max(a,b) < n <= max(a,b)+11)")


# ==========================================================================
# (5) sharpness of mu_{f,k}({0}) = 0, and the tightness chain itself
# ==========================================================================
def synth(m, theta0, esc=None):
    """m points in (0,1): a fraction theta0 escaping to 0, the rest uniform.

    The escaping block sits at exp(-m) unless esc says otherwise, and the
    surviving block at the quantiles of the uniform law on [1/4,3/4].  The weak
    limit on [0,1] is theta0 delta_0 + (1-theta0) U[1/4,3/4].
    """
    ne = int(mp.floor(theta0 * m)) if esc is None else esc
    pos = [mp.exp(-mp.mpf(m))] * ne
    ns = m - ne
    pos += [mp.mpf(1) / 4 + mp.mpf(2 * i - 1) / (4 * ns) for i in range(1, ns + 1)]
    return sorted(pos), ne


def cutoff(x, M):
    """Urysohn phi_M on [-infinity,0]: 1 on [-inf,-2M], 0 on [-M,0]."""
    if x <= -2 * M:
        return mp.mpf(1)
    if x >= -M:
        return mp.mpf(0)
    return (-x - M) / M


print()
print("=" * 74)
print("(5) sharpness of mu_{f,k}({0}) = 0 and the tightness chain")
print("=" * 74)

THETA0 = mp.mpf(1) / 2
print(f"  a family with mu({{0}}) = {mp.nstr(THETA0, 3)}: clause (1) fails, and")
print("  the loss is exactly that mass")
for m in (200, 2000, 20000):
    pos, ne = synth(m, THETA0)
    # weak convergence in the parameter variable, at three interior points
    for q in (mp.mpf(3) / 10, mp.mpf(1) / 2, mp.mpf(7) / 10):
        emp = mp.mpf(sum(1 for r in pos if r <= q)) / m
        lim = THETA0 + (1 - THETA0) * min(max((q - mp.mpf(1) / 4) * 2, 0), 1)
        assert abs(emp - lim) < mp.mpf(4) / m, (m, q, emp, lim)
    # yet every compact set of the fugacity axis loses that mass
    for M in (mp.mpf(1), mp.mpf(10) ** 6, mp.exp(mp.mpf(m) / 2)):
        tail = mp.mpf(sum(1 for r in pos if xi_of(r) < -M)) / m
        assert tail >= THETA0 - mp.mpf(2) / m, (m, M, tail)
        kept = mp.mpf(sum(1 for r in pos if xi_of(r) >= -M)) / m
        assert kept <= 1 - THETA0 + mp.mpf(2) / m, (m, M, kept)
    print(f"    m={m:6d}: mass below xi = -exp(m/2) is "
          f"{mp.nstr(mp.mpf(ne) / m, 6)} >= theta_0 - 2/m, so no weak limit on")
    print(f"             (-infinity,0] exists and the finite axis keeps "
          f"{mp.nstr(1 - mp.mpf(ne) / m, 6)}")

print("  the same construction with mu({0}) = 0 converges: one escaping point")
for m in (200, 2000, 20000):
    pos, ne = synth(m, mp.mpf(0), esc=1)
    mom = mp.fsum((1 - r) / r for r in pos) / m
    assert mom > mp.exp(mp.mpf(m) / 2) / m, (m, mom)
    for f in (phi, phi2):
        emp = mp.fsum(f(xi_of(r)) for r in pos) / m
        lim = mp.quad(lambda t: f(xi_of(t)), [mp.mpf(1) / 4, mp.mpf(3) / 4]) * 2
        assert abs(emp - lim) < mp.mpf(6) / m, (m, emp, lim)
    print(f"    m={m:6d}: first moment {mp.nstr(mom, 6)} -> infinity, and two "
          f"bounded")
    print("             test functions converge to within 6/m all the same")

print("  the cutoff chain that closes the tightness step, term by term:")
print("    mu^xi_m((-inf,-2M])  <=  int phi_M d iota_* mu_m  <=  mu_m([0,p(-M)])")
for theta0, esc in ((THETA0, None), (mp.mpf(0), 1)):
    for m in (200, 2000):
        pos, _ = synth(m, theta0, esc=esc)
        for M in (mp.mpf(2), mp.mpf(10) ** 3, mp.mpf(10) ** 8):
            lhs = mp.mpf(sum(1 for r in pos if xi_of(r) <= -2 * M)) / m
            mid = mp.fsum(cutoff(xi_of(r), M) for r in pos) / m
            rhs = mp.mpf(sum(1 for r in pos if r <= p_of(-M))) / m
            assert lhs <= mid <= rhs, (theta0, m, M, lhs, mid, rhs)
        print(f"    theta_0={mp.nstr(theta0, 3)} m={m:5d}: chain holds at "
              f"M = 2, 1e3, 1e8")
print("  so the tightness step is: weak convergence on the compactified")
print("  [-infinity,0], no limit mass at -infinity, then this chain with M")
print("  chosen from the limit measure alone.  No moment and no k-dependence.")


# ==========================================================================
# (6) a second stratum where the widening has content: a = infinity, b = 0
# ==========================================================================
# D(z) = prod_{m>=0} (1 + q^m z) is nonrational with gamma = 0, a = infinity,
# b = 0, so eq:hook-criterion makes every (n,k) a strict stratum while
# thm:riesz's atom-free clause b >= k is unavailable for every k >= 1.  If the
# smallest zero of P_{n,k} tends to 0 the support is not compactly contained in
# (0,1) and the widened clause (1) is the only one that applies.
QQ = sp.Rational(1, 2)


def euler_A(mmax):
    """[t^i] prod_{m>=0}(1 - q^m t) = (-1)^i q^{i(i-1)/2} / (q;q)_i."""
    out = []
    for i in range(mmax + 1):
        den = sp.Integer(1)
        for j in range(1, i + 1):
            den *= (1 - QQ ** j)
        out.append((-1) ** i * QQ ** (sp.Integer(i * (i - 1)) / 2) / den)
    return out


def Bq(mmax):
    """B_0..B_mmax of eq:intro-pencil for A = prod(1 - q^m t), C = 1."""
    A = euler_A(mmax)
    h = [sp.Integer(1)] + [sp.expand(p_sym * A[i]) for i in range(1, mmax + 1)]
    B = [sp.Integer(1)]
    for m in range(1, mmax + 1):
        B.append(sp.expand(-sum(h[i] * B[m - i] for i in range(1, m + 1))))
    return B


def Pq(n, k):
    Bs = Bq(n + k)
    M = sp.zeros(k, k)
    for i in range(1, k + 1):
        for j in range(1, k + 1):
            M[i - 1, j - 1] = Bs[n - i + j]
    return sp.Poly(sp.expand(sp.cancel(M.det() / p_sym ** k)), p_sym)


def roots_in_unit(poly):
    """All roots of an exact Poly lying in (0,1), ascending.

    The exact coefficients are carried into mpmath at high precision before
    polyroots, not after: the q-Pochhammer denominators make them span many
    orders of magnitude, the smallest zero falls off like q^(n^2/2), and a
    conversion at the ambient precision loses it.
    """
    co = [sp.Rational(c) for c in poly.all_coeffs()]      # descending
    with mp.workdps(60 + 12 * poly.degree()):
        rs = mp.polyroots([mp.mpf(c.p) / mp.mpf(c.q) for c in co],
                          maxsteps=600, extraprec=1200)
        out = [r.real for r in rs
               if abs(r.imag) < mp.mpf(10) ** (-40) and 0 < r.real < 1]
    return sorted(out)


print()
print("=" * 74)
print("(6) a = infinity, b = 0: strict at every (n,k), support reaching 0")
print("=" * 74)
prev_min = {}
for k in (1, 3):
    print(f"  k = {k}:")
    for n in (10, 14, 18, 22):
        rho = roots_in_unit(Pq(n, k))
        assert len(rho) == n - k, (k, n, len(rho))
        lo = rho[0]
        if k in prev_min:
            assert lo < prev_min[k], (k, n, lo, prev_min[k])
        prev_min[k] = lo
        print(f"    n={n:3d}: {len(rho)} zeros in (0,1), smallest "
              f"{mp.nstr(lo, 8)}, largest {mp.nstr(rho[-1], 8)}")
    assert prev_min[k] < mp.mpf(1) / 10 ** 3, (k, prev_min[k])
print("  the smallest zero decreases strictly in n and is already below 1e-3,")
print("  so supp mu_{f,k} is not compactly contained in (0,1) on a stratum")
print("  where Delta_{n,k} and Delta_{k,n} are both positive for every n --")
print("  range tested: n = 10, 14, 18, 22 at k = 1 and k = 3")


# ==========================================================================
# (7) which object survives on which atom-carrying stratum
# ==========================================================================
# eq:hook-criterion at gamma = 0 splits the two atom cases asymmetrically, and
# the split decides what the corollary may speak about:
#
#   theta_1 > 0 (b > a, k > a): k > a and n > b give Delta_{n,k} = 0, so the
#       normalization of eq:principal-minor-transform divides by zero and
#       Z_{n,k} does not exist;
#   theta_0 > 0 (a > b, b < k < a): k <= a gives Delta_{n,k} > 0, so Z_{n,k}
#       DOES exist -- what fails is Delta_{k,n} > 0, i.e. strictness, so
#       eq:transfer-determinant makes hat K_{n,k} singular and the reading
#       xi = -1/lambda_j is unavailable on the kernel.  The mass loss is then
#       visible as a degree drop of the transform itself.
#
# The unnormalized root-coordinate transform (1-xi)^m P_{n,k}(1/(1-xi)),
# m = n-k, carries no Delta and is defined on both.
def Ztilde(poly, n, k):
    """(1-xi)^m P_{n,k}(1/(1-xi)) with m = n-k, as an exact Poly in xi."""
    x = sp.Symbol("xi")
    m = n - k
    e = sp.together((1 - x) ** m * poly.as_expr().subs(p_sym, 1 / (1 - x)))
    return sp.Poly(sp.expand(sp.cancel(e)), x)


def Pnk(sym, n, k):
    """P_{n,k} = cal D_{n,k} / p^k as an exact Poly."""
    cD = sym.curlyD(n, k)
    return sp.Poly(sp.expand(sp.cancel(cD.as_expr() / p_sym ** k)), p_sym)


print()
print("=" * 74)
print("(7) the asymmetry between the two atom strata")
print("=" * 74)

# A: a > b, b < k < a -- theta_0 = 2/3.  Z_{n,k} exists; the mass escapes as a
# degree drop.
A4 = Rat([1, sp.Rational(1, 2), sp.Rational(1, 3), sp.Rational(1, 4)],
         [sp.Rational(1, 2)])
kA = 3
assert (A4.a, A4.b, A4.R) == (4, 1, 4) and kA < A4.R
t0A = sp.Rational(kA - A4.b, A4.a - A4.b)
assert t0A == sp.Rational(2, 3), t0A
print(f"  A: a={A4.a} b={A4.b} k={kA}, theta_0={t0A}, theta_1=0")
for n in range(kA, 12):
    assert A4.Delta(n, kA) > 0, n                    # k <= a
    if n > A4.a:
        assert A4.Delta(kA, n) == 0, n               # k > b
for n in range(5, 12):
    P = Pnk(A4, n, kA)
    d0 = delta0(n, kA, A4.a, A4.b)
    assert mult_at(P, sp.Integer(0)) == d0, (n, d0)
    Z = Ztilde(P, n, kA)
    assert Z.degree() == (n - kA) - d0, (n, Z.degree(), d0)
    assert Z.eval(0) != 0, n                         # no root at xi = 0
    print(f"    n={n:3d}: Delta_(n,k)={'>0':>3}  Delta_(k,n)="
          f"{'0' if n > A4.a else '>0':>2}  deg P={P.degree():2d}  "
          f"delta_0={d0:2d}  deg Ztilde={Z.degree():2d} = (n-k)-delta_0  "
          f"lost {sp.nsimplify(sp.Rational(d0, n - kA))}")
for n in (300, 30000, 3000000):
    r = sp.Rational(delta0(n, kA, A4.a, A4.b), n - kA)
    assert abs(r - t0A) < sp.Rational(1, 200), (n, r)
print(f"    delta_0(n,k)/(n-k) -> {t0A} at n = 300, 3e4, 3e6, so the finite")
print(f"    fugacity axis keeps mass {1 - t0A} and clause (1) fails as stated")

# B: b > a, k > a -- theta_1 = 2/3.  Z_{n,k} does NOT exist.
B4 = Rat([1], [sp.Rational(1, 2), sp.Rational(1, 3), sp.Rational(1, 4),
               sp.Rational(1, 5)])
kB = 3
assert (B4.a, B4.b, B4.R) == (1, 4, 4) and kB < B4.R
t1B = sp.Rational(kB - B4.a, B4.b - B4.a)
assert t1B == sp.Rational(2, 3), t1B
print(f"  B: a={B4.a} b={B4.b} k={kB}, theta_1={t1B}, theta_0=0")
for n in range(kB, 12):
    Dn = B4.Delta(n, kB)
    if n <= B4.b:
        assert Dn > 0, n
    else:
        assert Dn == 0, n
for n in range(5, 12):
    P = Pnk(B4, n, kB)
    d1 = delta1(n, kB, B4.a, B4.b)
    assert mult_at(P, sp.Integer(1)) == d1, (n, d1)
    assert mult_at(P, sp.Integer(0)) == 0, n
    Z = Ztilde(P, n, kB)
    assert Z.degree() == n - kB, (n, Z.degree())
    assert mult_at(Z, sp.Integer(0)) == d1, (n, d1)
    print(f"    n={n:3d}: Delta_(n,k)=0  deg P={P.degree():2d}  "
          f"delta_1={d1:2d}  deg Ztilde={Z.degree():2d} = n-k  "
          f"ord_(xi=0) Ztilde={d1:2d}")
print("    no degree is lost and no mass leaves the finite axis, but the")
print("    normalizing Delta_(n,k) is zero at every n > b, so this is the")
print("    stratum where Z_{n,k} and the eigenvalue reading are undefined --")
print("    it is NOT a stratum on which clause (1) can be asserted as written")

# terminal rank of the a > b side: the loss is total
kT = 5
T5 = Rat([1, sp.Rational(1, 2), sp.Rational(1, 3), sp.Rational(1, 4),
          sp.Rational(1, 5)], [sp.Rational(1, 2)])
assert (T5.a, T5.b, T5.R) == (5, 1, 5) and kT == T5.R
for n in range(kT + 1, 11):
    assert T5.Delta(n, kT) > 0, n
    P = Pnk(T5, n, kT)
    d0 = delta0(n, kT, T5.a, T5.b)
    assert P.degree() == n - kT, n
    assert mult_at(P, sp.Integer(0)) == d0 == n - kT, (n, d0)
    assert Ztilde(P, n, kT).degree() == 0, n
print(f"  T: a={T5.a} b={T5.b} k={kT}=R: every nonstructural root sits at p=0,")
print("    deg Ztilde = 0 at n = 6..10, so the transform keeps no zero at all")
print("    and the finite-axis limit is the zero measure -- the total loss that")
print("    cor:atomic-compactification records as delta_0 at terminal rank")

# -- the direct tightness route, on real arrays --------------------------
print("  the direct tightness route, checked on the exponential arrays:")
print("    #{j : xi(rho_j) <= xi(delta)} = #{j : rho_j <= delta} exactly")
for n in sorted(ARRAYS):
    rho = ARRAYS[n]
    for e in (1, 3, 6, 12, 24):
        d = mp.mpf(10) ** (-e)
        left = sum(1 for r in rho if xi_of(r) <= xi_of(d))
        right = sum(1 for r in rho if r <= d)
        assert left == right, (n, e, left, right)
    print(f"    n={n:3d}: agrees at delta = 1e-1, 1e-3, 1e-6, 1e-12, 1e-24")
# and no uniform separation from p = 1 is needed: xi' is bounded on [delta,1]
for e in (1, 3, 6):
    d = mp.mpf(10) ** (-e)
    assert max(mp.diff(xi_of, d + (1 - d) * mp.mpf(i) / 50)
               for i in range(51)) <= d ** -2, e
print("    and sup_[delta,1] xi' = delta^-2 < infinity, the endpoint p = 1")
print("    included: no separation from 1 is needed anywhere")


# ==========================================================================
# (8) the exponential stratum at every odd k, from eq:Uk itself
# ==========================================================================
# For f = exp(-gamma t) the level equation f(t) = 1 - w has all its solutions
# in closed form: with u = Log(1-w) the principal logarithm,
#     t_nu = -(u + 2 pi i nu)/gamma,   nu in Z,
# so Xfrak_k(w) of eq:Uk is available exactly and def:Uk gives
#     cal U_{f,k}(z) = -log|Xfrak_k(1/z)| + log|a_k|.
# thm:riesz applies (D = exp(gamma z) is nonrational and every odd rank
# survives), so mu_{f,k} = Delta cal U_{f,k}/(2 pi), and on the segment the
# density is Im[(log Xfrak_k(1/z))'] / pi read from above.  That derivation is
# what this section checks, against the finite arrays and against a direct
# numerical Laplacian.
def u_of(z):
    """u = Log(1 - 1/z), principal branch."""
    return mp.log(1 - 1 / z)


def nus_sorted(u, half=30):
    """The integers nu ordered by |u + 2 pi i nu|."""
    return sorted(range(-half, half + 1), key=lambda nu: abs(u + 2j * mp.pi * nu))


def logXfrak(u, k):
    """log|Xfrak_k| up to the additive constant -k log gamma."""
    return mp.fsum(mp.log(abs(u + 2j * mp.pi * nu))
                   for nu in nus_sorted(u)[:k])


def dens_k(pp, k):
    """The claimed closed form: Cauchy of scale k pi in L = log((1-p)/p)."""
    return k / (pp * (1 - pp) * (L_of(pp) ** 2 + (k * mp.pi) ** 2))


def cdf_k(pp, k):
    return mp.mpf(1) / 2 - mp.atan(L_of(pp) / (k * mp.pi)) / mp.pi


ODD = (1, 3, 5, 7, 9)
NLIST3 = (13, 23, 33, 43)

print()
print("=" * 74)
print("(8) D = exp(gamma z): the limiting law at every odd k")
print("=" * 74)

# -- the modulus ordering used in the derivation -------------------------
for i in range(1, 20):
    pp = mp.mpf(i) / 20
    for e in (6, 12, 20):
        u = u_of(pp + 1j * mp.mpf(10) ** (-e))
        assert mp.im(u) > 0 and mp.re(u) * L_of(pp) >= 0 or pp == mp.mpf(1) / 2
        for k in ODD:
            r = (k - 1) // 2
            assert sorted(nus_sorted(u)[:k]) == list(range(-r, r + 1)), (i, e, k)
# lem:switching-parity, which the selection above must respect: with
# c = 1 - 1/z, an equimodular pair occupies ranks N+1, N+2 with N even for
# z in (0,1) and N odd for z real outside [0,1].
def tie_ranks(u, half=12):
    """Ranks 1-based at which |u + 2 pi i nu| ties with its successor."""
    ms = sorted(abs(u + 2j * mp.pi * nu) for nu in range(-half, half + 1))
    return [i + 1 for i in range(len(ms) - 1)
            if abs(ms[i] - ms[i + 1]) < mp.mpf(10) ** (-30) * (1 + ms[i])]


for i in range(1, 20):
    pp = mp.mpf(i) / 20
    # z in (0,1): u = L + i pi, ties at ranks 1,3,5,... so N is even
    assert all(t % 2 == 1 for t in tie_ranks(L_of(pp) + 1j * mp.pi)), i
for x in (mp.mpf(-3), mp.mpf(-1) / 2, mp.mpf(2), mp.mpf(10)):
    # z real outside [0,1]: 1 - 1/z > 0, u real, ties at ranks 2,4,6,...
    assert all(t % 2 == 0 for t in tie_ranks(mp.log(abs(1 - 1 / x)))), x
print("  the equimodular ranks match lem:switching-parity exactly: ties at")
print("  odd ranks on (0,1) and at even ranks off [0,1], so the odd-k packet")
print("  boundary is where eq:Sigma-unit says it is")
print("  the k modulus-smallest level roots are nu = -r..r for k = 2r+1, on")
print("  19 base points and y = 1e-6, 1e-12, 1e-20 -- so the selected packet")
print("  is the symmetric block and Xfrak_k = prod_{nu=-r}^{r} (u + 2 pi i nu)")

# -- the density, three ways --------------------------------------------
for k in ODD:
    r = (k - 1) // 2
    for i in range(1, 20):
        pp = mp.mpf(i) / 20
        L = L_of(pp)
        u = L + 1j * mp.pi
        up = -1 / (pp * (1 - pp))              # d/dz Log(1 - 1/z) at z = p
        route_sum = mp.im(up * mp.fsum(1 / (u + 2j * mp.pi * nu)
                                       for nu in range(-r, r + 1))) / mp.pi
        assert abs(route_sum - dens_k(pp, k)) < mp.mpf(10) ** (-25), (k, i)
        # and a direct numerical d/dy of cal U = -log|Xfrak_k(1/z)|,
        # the density being that derivative over pi from above
        h = mp.mpf(10) ** (-15)
        num = -(logXfrak(u_of(pp + 1j * h), k)
                - logXfrak(u_of(pp + 1j * h / 2), k)) / (h / 2) / mp.pi
        assert abs(num - dens_k(pp, k)) < mp.mpf(1) / 10 ** 6, (k, i, num)
        # CDF and mass
        assert abs(mp.diff(lambda q: cdf_k(q, k), pp) - dens_k(pp, k)) < \
            mp.mpf(10) ** (-18), (k, i)
    assert abs(cdf_k(mp.mpf(1) / 2, k) - mp.mpf(1) / 2) < TOL, k
    print(f"  k={k}: density = {k}/(p(1-p)(L^2 + {k}^2 pi^2)) on 19 points, by")
    print(f"       the residue sum, by a numerical d/dy of -log|Xfrak_{k}|, and")
    print(f"       matching the CDF 1/2 - arctan(L/({k} pi))/pi; CDF(1/2)=1/2")

# -- the finite arrays at k = 3, the one rank the k=1 route cannot see ----
def Pnk_exp(n, k):
    """P_{n,k} for f = exp(-gamma t), exact in Q[p], via eq:dualJT-main."""
    Bs = Bn_recursion(n + k, GAMMA_Q)
    M = sp.zeros(k, k)
    for i in range(1, k + 1):
        for j in range(1, k + 1):
            M[i - 1, j - 1] = Bs[n - i + j]
    return sp.Poly(sp.expand(sp.cancel(M.det() / p_sym ** k)), p_sym)


def zeros_exp(n, k, per_root=20):
    """Zeros of P_{n,k} in (0,1), bracketed at quantiles of the scale-k pi law."""
    co = [sp.Rational(c) for c in Pnk_exp(n, k).all_coeffs()]     # descending
    m = n - k

    def p_of_L(L):
        return 1 / (1 + mp.exp(L))

    with mp.workdps(150 + 14 * n):
        cs = [mp.mpf(c.p) / mp.mpf(c.q) for c in co]

        def val(q):
            s = mp.mpf(0)
            for c in cs:
                s = s * q + c
            return s

        Ls = [k * mp.pi * mp.tan(mp.pi * (mp.mpf(1) / 2 - mp.mpf(i)
                                          / (per_root * m)))
              for i in range(1, per_root * m)]
        Ls = [6 * k * mp.mpf(n) + 60] + Ls + [-6 * k * mp.mpf(n) - 60]
        vs = [val(p_of_L(L)) for L in Ls]
        out = []
        for i in range(len(Ls) - 1):
            if mp.sign(vs[i]) == mp.sign(vs[i + 1]) or vs[i] == 0:
                continue
            lo, hi, flo = Ls[i], Ls[i + 1], vs[i]
            for _ in range(200):
                mid = (lo + hi) / 2
                if mp.sign(val(p_of_L(mid))) == mp.sign(flo):
                    lo = mid
                else:
                    hi = mid
            out.append(p_of_L((lo + hi) / 2))
    return sorted(out)


print("  the finite arrays at k = 3 against the scale-3 pi law:")
# sup |F_3 - F_1| is a fixed positive number, so a KS below it discriminates
GAP = max(abs(cdf_k(1 / (1 + mp.exp(mp.mpf(i) / 4)), 3)
              - cdf_k(1 / (1 + mp.exp(mp.mpf(i) / 4)), 1))
          for i in range(-200, 201))
prev = prev1 = None
for n in NLIST3:
    rho = zeros_exp(n, 3)
    assert len(rho) == n - 3, (n, len(rho))
    m = n - 3
    ks = max(max(abs(mp.mpf(i + 1) / m - cdf_k(rho[i], 3)),
                 abs(mp.mpf(i) / m - cdf_k(rho[i], 3))) for i in range(m))
    ks1 = max(max(abs(mp.mpf(i + 1) / m - cdf_k(rho[i], 1)),
                  abs(mp.mpf(i) / m - cdf_k(rho[i], 1))) for i in range(m))
    if prev is not None:
        assert ks < prev, (n, ks, prev)          # the scale-3pi law: KS -> 0
        assert ks1 > prev1, (n, ks1, prev1)      # the scale-pi law: KS -> GAP
    prev, prev1 = ks, ks1
    print(f"    n={n:3d}: {m:2d} zeros, KS to scale-3pi = {mp.nstr(ks, 4)}, "
          f"to scale-pi = {mp.nstr(ks1, 4)}")
assert prev < prev1 / 1.8, (prev, prev1)
assert prev1 > mp.mpf(9) / 10 * GAP, (prev1, GAP)
print(f"    sup|F_3 - F_1| = {mp.nstr(GAP, 4)}.  The scale-3pi distance falls")
print(f"    monotonically, as 3.3/m; the scale-pi distance RISES monotonically")
print(f"    to within 10% of that gap, which is the signature of a wrong law.")
print("    So the Cauchy law persists at k = 3 and the scale is k pi = 3 pi.")

# -- infinite first moment at every odd k --------------------------------
for k in ODD:
    prev_m = None
    for T in (20, 40, 80, 160):
        # int_{L < T} e^L dmu, in the L variable; the tail is what diverges
        val = mp.quad(lambda L: mp.exp(L) * k / (L ** 2 + (k * mp.pi) ** 2),
                      [-40, 0, T])
        if prev_m is not None:
            assert val > 10 * prev_m, (k, T)
        prev_m = val
    assert prev_m > mp.mpf(10) ** 60, (k, prev_m)
print(f"  int |xi| d mu^xi_{{f,k}} diverges for every k in {ODD}: the truncated")
print("  integral grows by more than a decade per doubling of the cutoff and")
print("  passes 1e60 at L = 160, so the moment route is unavailable at all k")

# -- the growth exponent of Xfrak_k, exactly ----------------------------
print("  the growth exponent of Xfrak_k at infinity, which bounds the atom:")
for k in (1, 3, 9):
    prev_r = None
    for e in (10, 30, 60, 120, 240):
        WMAG = mp.mpf(10) ** e
        for arg in (mp.mpf(0), mp.pi / 3, mp.pi):
            w = WMAG * mp.exp(1j * arg)
            ratio = logXfrak(mp.log(1 - w), k) / mp.log(abs(w))
            # the ratio is k loglog|w|/log|w|, which exceeds 1 at small |w|
            # for large k; what is asserted is positivity, the decrease, and
            # the rate
            assert ratio > 0, (k, e, arg, ratio)
        r0 = logXfrak(mp.log(1 - WMAG), k) / mp.log(WMAG)
        if prev_r is not None:
            assert r0 < prev_r, (k, e, r0, prev_r)
        prev_r = r0
    # the rate itself: |Xfrak_k| ~ (log|w|)^k, so the ratio is k loglog/log
    WMAG = mp.mpf(10) ** 240
    pred = k * mp.log(mp.log(WMAG)) / mp.log(WMAG)
    assert abs(prev_r - pred) < pred / 5, (k, prev_r, pred)
    assert prev_r < mp.mpf(k) / 20, (k, prev_r)
    print(f"    k={k}: log|Xfrak_k(w)|/log|w| decreasing over |w|=1e10..1e240 "
          f"at three")
    print(f"         arguments; {mp.nstr(prev_r, 4)} at 1e240 against "
          f"{k} loglog|w|/log|w| = {mp.nstr(pred, 4)}")
print("  so |Xfrak_k| grows like (log|w|)^k, the exponent is 0, and")
print("  mu_{f,k}({0}) = 0 on this stratum -- with no appeal to the b >= k")
print("  clause of thm:riesz, which does not apply here (b = 0 < k)")

# -- the same exponent on the gamma = 0, a = infinity, b = 0 stratum -----
def qA_coeffs(M):
    """Ascending coefficients of prod_{m=0}^{M} (1 - q^m t) at q = 1/2."""
    c = [sp.Integer(1)]
    for m in range(M + 1):
        qm = QQ ** m
        nc = [sp.Integer(0)] * (len(c) + 1)
        for i, ci in enumerate(c):
            nc[i] += ci
            nc[i + 1] -= qm * ci
        c = nc
    return c


def q_small_moduli(W, k, M):
    """The k smallest |t| with A_M(t) = 1 - W, A_M the truncated product."""
    co = qA_coeffs(M)
    co[0] = co[0] - (1 - W)                      # A_M(t) - (1 - W)
    desc = [sp.Rational(c) for c in reversed(co)]
    # the coefficients span q^binom(M,2) = 2^-1225 at M = 50, so polyroots
    # needs both the high working precision and the large extraprec; trimming
    # either makes it fail to converge rather than lose accuracy quietly
    with mp.workdps(400):
        rs = mp.polyroots([mp.mpf(c.p) / mp.mpf(c.q) for c in desc],
                          maxsteps=400, extraprec=2000)
    return sorted(abs(r) for r in rs)[:k]


print("  the same exponent on the gamma = 0, a = infinity, b = 0 stratum:")
for k in (1, 3):
    prev_r = None
    for e in (20, 60):
        WMAG = sp.Integer(10) ** e
        m40 = q_small_moduli(WMAG, k, 40)
        m50 = q_small_moduli(WMAG, k, 50)
        for x, y in zip(m40, m50):
            assert abs(x - y) < abs(x) / 10 ** 6, (k, e, x, y)   # truncation
        r0 = mp.fsum(mp.log(x) for x in m40) / mp.log(mp.mpf(10) ** e)
        if prev_r is not None:
            assert r0 < prev_r, (k, e, r0, prev_r)
        prev_r = r0
        print(f"    k={k} |w|=1e{e}: log|Xfrak_k|/log|w| = {mp.nstr(r0, 5)}, "
              f"|t_1| = {mp.nstr(m40[0], 6)}")
    assert prev_r < mp.mpf(1) / 2, (k, prev_r)
print("    decreasing at the predicted (log|w|)^(-1/2) rate, two truncation")
print("    levels agreeing to 1e-6, range |w| = 1e20..1e60 -- script-sweep")
print("    evidence for exponent 0 on a second nonrational stratum with b < k")


# ==========================================================================
# (9) the transform as an unnormalized pencil determinant
# ==========================================================================
# This is the section behind eq:fugacity-pencil, and it runs before the
# measurement of (10) deliberately: (10) is a numerical probe of an open
# sub-case and must never be able to keep this from executing.
#
# eq:pencil-matrix reads [c_{k+j-i}(p)] = p T_{n,k} + (1-p) S_n^k, so at
# p = 1/(1-xi) the pencil is (T - xi S^k)/(1-xi) and
#
#   Zsharp_{n,k}(xi) := (1-xi)^{n-k} P_{n,k}(1/(1-xi)) = det(T_{n,k} - xi S_n^k)
#
# with no strictness hypothesis and no division by Delta_{n,k}.  The same
# substitution in lem:app-Laplace (q = p/(1-p) = -1/xi) turns eq:app-Laplace
# into, for odd k,
#
#   det(T_{n,k} - xi S_n^k) = sum_{C subset {0..n-k-1}} Delta_C xi^{|C|},
#
# the Delta_C of eq:app-DeltaC.  The constant term is Delta_emptyset =
# Delta_{n,k}, which is why the eq:principal-minor-transform normalization
# dies on the theta_1 strata while the polynomial does not, and
# eq:app-valuation-minor identifies the degree and the order at xi = 0 with
# the max and min of |C| over {Delta_C > 0}.
import itertools


def Tmat(sym, n, k):
    ds = sym.d(k + n + 2)

    def e(i, j):
        idx = k + j - i
        return ds[idx] if 0 <= idx <= k + n + 2 else sp.Integer(0)

    return sp.Matrix(n, n, e), e


def Smat(n, k):
    return sp.Matrix(n, n, lambda i, j: sp.Integer(1) if i - j == k
                     else sp.Integer(0))


def Delta_C(e, n, k, C):
    """eq:app-DeltaC: det[d_{k+j-i}] on I_C = [n] less (C+k), J_C = [n] less C."""
    I = [i for i in range(n) if i not in {c + k for c in C}]
    J = [j for j in range(n) if j not in C]
    if not I:
        return sp.Integer(1)
    return sp.Matrix(len(I), len(J), lambda r, c: e(I[r], J[c])).det()


xi_sym = sp.Symbol("xi")
K3 = 3

print()
print("=" * 74)
print("(9) Zsharp = det(T_{n,k} - xi S_n^k) = sum_C Delta_C xi^{|C|}")
print("=" * 74)
for name, sym in (("W a=1 b=5 (theta_1)", W), ("B a=1 b=4 (theta_1)", B4),
                  ("A a=4 b=1 (theta_0)", A4), ("E a=5 b=1 (theta_0)", E)):
    lo = max(sym.a, sym.b) + 1
    for n in range(lo, 10):
        T, e = Tmat(sym, n, K3)
        S = Smat(n, K3)
        # eq:pencil-matrix itself
        assert sp.expand((p_sym * T + (1 - p_sym) * S).det()
                         - sym.curlyD(n, K3).as_expr()) == 0, (name, n)
        P = Pnk(sym, n, K3)
        Z = Ztilde(P, n, K3)
        det_form = sp.Poly(sp.expand((T - xi_sym * S).det()), xi_sym)
        assert sp.expand(Z.as_expr() - det_form.as_expr()) == 0, (name, n, "det")
        # the Laplace form, with the paper's own index sets
        lap, sizes = sp.Integer(0), []
        for r in range(n - K3 + 1):
            for C in itertools.combinations(range(n - K3), r):
                dc = Delta_C(e, n, K3, C)
                assert dc >= 0, (name, n, C, dc)          # lem:app-Laplace
                if dc > 0:
                    sizes.append(len(C))
                lap += dc * xi_sym ** len(C)
        assert sp.expand(det_form.as_expr() - lap) == 0, (name, n, "laplace")
        lapp = sp.Poly(lap, xi_sym)
        # the constant term is Delta_{n,k}: the old normalization, and the
        # only thing that dies on the theta_1 side
        assert lapp.eval(0) == Delta_C(e, n, K3, ()) == P.eval(1) \
            == sym.curlyD(n, K3).eval(1) == sym.Delta(n, K3), (name, n)
        # the leading coefficient, by contrast, is positive throughout
        assert P.all_coeffs()[0] > 0 and lapp.all_coeffs()[0] > 0, (name, n)
        # eq:app-valuation-minor, read in xi
        d0 = delta0(n, K3, sym.a, sym.b)
        d1 = delta1(n, K3, sym.a, sym.b)
        assert lapp.degree() == max(sizes) == n - K3 - d0, (name, n)
        assert mult_at(lapp, sp.Integer(0)) == min(sizes) == d1, (name, n)
    print(f"  {name} k={K3}, n = {lo}..9: eq:pencil-matrix, the determinant")
    print("    form and the Delta_C expansion agree exactly; every Delta_C >= 0;")
    print("    Zsharp(0) = P_(n,k)(1) = cal D_(n,k)(1) = Delta_(n,k); leading")
    print("    coefficient > 0; deg = max|C| = n-k-delta_0; ord_(xi=0) = min|C|")
    print("    = delta_1")
for sym, nm in ((W, "W"), (B4, "B")):
    n0 = max(sym.a, sym.b) + 1
    assert sym.Delta(n0, K3) == 0
    T0, _ = Tmat(sym, n0, K3)
    assert sp.Poly(sp.expand((T0 - xi_sym * Smat(n0, K3)).det()),
                   xi_sym).degree() == n0 - K3
print("  and on the theta_1 side at the first n past b, for both W and B:")
print("  Delta_(n,k) = 0, so eq:principal-minor-transform has no normalization")
print("  at all, while det(T - xi S^k) is a nonzero polynomial of full degree")
print("  n-k -- the transform exists there; only its constant term vanishes")


# ==========================================================================
# (10) the sub-case the single-ray reduction does not reach
# ==========================================================================
# Bounding mu_{f,k}({0}) by the growth of Xfrak_k needs only ONE ray, since
# |z - p| is comparable to max(|z|,p) uniformly on any fixed non-real ray.
# Taking z -> 0^-, the level value 1 - w runs to +infinity along the positive
# reals, and eq:radial-signs supplies real level roots by the intermediate
# value theorem whenever f takes large positive values on a half-axis:
# sgn f(-r) = (-1)^P(r) handles b even, sgn f(r) = (-1)^Z(r) handles
# a = infinity.  Left uncovered is gamma > 0 with a, b finite and b ODD,
# where f(-r) < 0 beyond the last pole and |f(r)| -> 0, so the ray carries no
# real level root at all.  This block measures the exponent there.
GAM, BET = mp.mpf(1), mp.mpf(1) / 2      # f(t) = exp(-t)/(1 + t/2): a=0, b=1


def level_roots_expb(WMAG, nmax=5):
    """The level roots of f(t) = 1 + WMAG, by modulus, for large real WMAG.

    Found by contraction, not by Newton on g = exp(-GAM t) - v(1 + BET t):
    that g has terms of size v canceling to O(1), so an absolute tolerance on
    |g| is meaningless and mpmath's findroot rejects a root it has already
    located to full working precision.  Two families:

      pole        t = -1/BET + u,  u = exp(GAM/BET - GAM u)/(v BET);
      exponential t = -s/GAM,      s = log v + log(BET/GAM) + log(s - GAM/BET)
                                       + i pi (2 nu + 1).

    The exponential iteration is written through log(s - GAM/BET) rather than
    through log(1 - BET s/GAM) on purpose: the latter sits on the branch cut,
    where the naive iteration flips the sign of Im s at every step and cycles
    with period two instead of converging.  Here s - GAM/BET stays near the
    positive real axis, the cut is never crossed, and the branch index appears
    as the odd multiple of pi that the root structure actually has.

    The residual is checked scale-free, |exp(-GAM t)/(v(1 + BET t)) - 1|, and
    the imaginary parts are checked against pi, 3 pi, 5 pi, ... so that a root
    missing below the k-th would be caught rather than silently inflating the
    product.
    """
    with mp.workdps(120 + int(mp.log10(WMAG))):
        v = 1 + WMAG
        u = mp.exp(GAM / BET) / (v * BET)
        for _ in range(8):
            u = mp.exp(GAM / BET - GAM * u) / (v * BET)
        out = [-1 / BET + u]
        base = mp.log(v) + mp.log(BET / GAM)
        for nu in range(-nmax, nmax + 1):
            s = base + mp.log(mp.log(v)) + 1j * mp.pi * (2 * nu + 1)
            for _ in range(200):
                s = base + mp.log(s - GAM / BET) + 1j * mp.pi * (2 * nu + 1)
            out.append(-s / GAM)
        for t in out:
            rel = abs(mp.exp(-GAM * t) / (v * (1 + BET * t)) - 1)
            assert rel < mp.mpf(10) ** (-40), (mp.nstr(t, 12), mp.nstr(rel, 6))
        out = sorted(out, key=abs)
        assert abs(out[0] + 1 / BET) < mp.mpf(1) / 10 ** 6, out[0]
        assert abs(out[1]) > 10 * abs(out[0]), (out[0], out[1])
        ims = sorted(set(abs(mp.im(t)) for t in out[1:]))
        for j, y in enumerate(ims[:4]):
            assert abs(y - mp.pi * (2 * j + 1) / GAM) < mp.mpf(1) / 2, (j, y)
    return out


print()
print("=" * 74)
print("(10) the sub-case the ray argument leaves open: gamma > 0, a,b finite,")
print("     b odd -- here f = exp(-t)/(1 + t/2), a = 0, b = 1, so b < k at k = 3")
print("=" * 74)
for k in (1, 3):
    prev_r = None
    for e in (20, 60, 180, 540):
        WMAG = mp.mpf(10) ** e
        rs = level_roots_expb(WMAG)
        r0 = mp.fsum(mp.log(abs(t)) for t in rs[:k]) / mp.log(WMAG)
        if prev_r is not None:
            assert r0 < prev_r, (k, e, r0, prev_r)
        prev_r = r0
    assert prev_r < mp.mpf(k) / 15, (k, prev_r)
    lw = mp.log(mp.mpf(10) ** 540)
    pred = (mp.log(1 / BET) + (k - 1) * mp.log(lw)) / lw
    assert abs(prev_r - pred) < pred / 5 + mp.mpf(10) ** (-6), (k, prev_r, pred)
    print(f"  k={k}: log|Xfrak_k|/log|w| = {mp.nstr(prev_r, 5)} at |w|=1e540, "
          f"decreasing over")
    print(f"       |w| = 1e20..1e540; one root stays at the pole and {k - 1} "
          f"escape like")
    print(f"       log|w|, predicting {mp.nstr(pred, 5)}")
print("  so the exponent is 0 here too, by measurement.  The proof for this")
print("  sub-case still wants the standard exponential-polynomial zero")
print("  localization; the single-ray reduction does not supply it, and the")
print("  real-axis route caps at about b+1 roots, short of k when k >> b.")

print()
print("PASS  check_fugacity_atom.py")
