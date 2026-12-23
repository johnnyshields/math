r"""Appendix A -- lem:app-root-convergence, as EdreiClass/RootConvergence.lean formalizes it.

verify_appA_approximant_convergence.py checks the lemma as the paper states it:
radii scanned from an argument-principle count, Rouche stability, packet
coefficients through Newton's identities.  What this script checks is the
*route* the Lean module takes, which departs from the paper's in two places and
has to be validated on its own terms.

  (a) The paper preserves the zero count by Rouche.  Mathlib has neither Rouche
      nor an argument principle; EdreiClass/ZeroCounting.lean builds an argument
      principle for a function presented in FACTORED form, and a Rouche that is
      conditional on a count it cannot itself supply.  The Lean module therefore
      replaces the homotopy by a convergence argument: both counting integrals
      are exact integers, and the integrands converge uniformly on the circle
      because H_N -> H and H_N' -> H' do, so the counts agree for large N.  That
      consumes convergence of the DERIVATIVE on the contour, which the paper's
      Rouche argument does not.  Both hypotheses are checked here.

  (b) The factored form is a hypothesis in the Lean statement, not a conclusion:
      H_z(t) = prod_j (t - a_j) * g(t), with g entire and zero-free on |t| <= r.
      Mathlib has no local Weierstrass factorization, so this is carried in the
      theorem's type.  It is a real hypothesis, and it is checked here to hold
      on the test symbol -- an unsatisfiable hypothesis would make every
      downstream statement vacuous.

The symbol is the one of verify_appA_approximant_convergence.py,

    gamma = 3/10,   alpha_i = (1/2)(3/5)^i,   beta_j = (2/5)(7/10)^j   (i, j >= 0),

so that, with (a; q)_inf the q-Pochhammer symbol,

    A(t) = exp(-gamma t) * (alpha_0 t; 3/5)_inf,     C(t) = (-beta_0 t; 7/10)_inf,

both evaluated in closed form.  No derivative is taken by finite differences:
the logarithmic derivatives are the sums

    A'/A = -gamma + sum_i -alpha_i/(1 - alpha_i t),   C'/C = sum_j beta_j/(1 + beta_j t),

whose terms decay geometrically for every t, so each converges off the zeros of
its own product, at t = 1/alpha_i in {2, 10/3, 50/9, ...} and t = -1/beta_j with
|t| in {5/2, 25/7, 125/49, ...}.  The circles used below have radii 2/5, 11/5
and 13/5, none of which is one of those moduli.

CHECKED HERE, each as a failing assertion.

  (1) The weighted argument principle.  For every phi holomorphic on |t| <= r,

          (2 pi i)^{-1} int_{|t|=r} phi(t) H_z'(t)/H_z(t) dt = sum_j phi(a_j),

      checked at phi = 1, t, t^2, t^3, exp(t) and 1/(3-t).  phi = 1 is the count,
      phi = t^m the power sums sigma_m of eq:app-root-power-sums.  This one
      identity carries assertions 2-3 of the lemma and the whole of parts 3-4.
      The roots a_j are obtained independently of it, by Newton iteration from a
      grid, so no test in this block is circular.

  (2) The factorization hypothesis.  g = H_z / prod_j (t - a_j) extends across
      each a_j with a finite nonzero value, is zero-free on |t| <= r with a
      quantitative lower bound, and reproduces H_z away from the roots.

  (3) Count stability without Rouche.  sup|H_N - H| and sup|H_N' - H'| on the
      circle both tend to zero; the two counting integrals differ by at most
      r * sup|H_N'/H_N - H'/H| (the bound the Lean proof uses); both are within
      quadrature error of integers; hence the counts agree once the bound drops
      below 1.  The N at which that happens is reported.

  (4) Newton's identities over C, in the recursion form the Lean induction uses,

          m * e_m = sum_{i=1..m} (-1)^{i-1} e_{m-i} p_i,

      on pseudo-random complex tuples, then the continuity consequence: power
      sums converging forces the elementary symmetric functions to converge.
      Applied to the packet, this is eq:app-Weierstrass-convergence, and the
      packet polynomial is built twice -- from the roots, and from the contour
      power sums through the recursion -- and the two are compared.

  (5) Holomorphy of sigma_m in z: the z-contour integral over a circle inside U
      vanishes, the mean over that circle reproduces the center value, and the
      first Cauchy coefficient agrees with the z-derivative computed in closed
      form from d_z H = A - C.

  (6) That the hypotheses are load-bearing.  With a root ON the contour the
      counting integrand has no bound and the lower bound on |H_z| is lost; with
      the cofactor allowed a zero inside, the argument principle over-counts by
      exactly one.  Both are exhibited failing.

All contour integrals use the trapezoid rule, exponentially accurate for
periodic analytic integrands; the discretization is validated by refinement.
"""

import mpmath as mp

mp.mp.dps = 30

GAMMA = mp.mpf(3) / 10
ALPHA0 = mp.mpf(1) / 2
ALPHA_Q = mp.mpf(3) / 5
BETA0 = mp.mpf(2) / 5
BETA_Q = mp.mpf(7) / 10

# Truncating the logarithmic-derivative sums at NTERMS leaves a tail bounded by
# beta_0 q^NTERMS / (1 - q) = 0.4 * 0.7^240 / 0.3, about 1e-37, below roundoff.
NTERMS = 240
# The zeros of H_z nearest the contour |t| = 11/5 sit at |t| = 1.4874 inside and
# |t| = 3.6494 outside, so the trapezoid rule converges at rate 1.479^-n; at
# n = 256 that is 1e-43, and the refinement check below confirms saturation.
NQUAD = 256


def alpha(i):
    return ALPHA0 * ALPHA_Q**i


def beta(j):
    return BETA0 * BETA_Q**j


def C_exact(t):
    """C(t) = prod_{j>=0} (1 + beta_j t) = (-beta_0 t; beta_q)_inf."""
    return mp.qp(-BETA0 * t, BETA_Q)


def A_exact(t):
    """A(t) = exp(-gamma t) prod_{i>=0} (1 - alpha_i t) = exp(-gamma t) (alpha_0 t; alpha_q)_inf."""
    return mp.e ** (-GAMMA * t) * mp.qp(ALPHA0 * t, ALPHA_Q)


def dC_exact(t):
    """C'(t) = C(t) sum_j beta_j/(1 + beta_j t); the sum is singular only at t = -1/beta_j."""
    s = mp.mpc(0)
    for j in range(NTERMS):
        s += beta(j) / (1 + beta(j) * t)
    return C_exact(t) * s


def dA_exact(t):
    """A'(t) = A(t) (-gamma + sum_i -alpha_i/(1 - alpha_i t)); the sum is singular only at t = 1/alpha_i."""
    s = mp.mpc(0)
    for i in range(NTERMS):
        s += -alpha(i) / (1 - alpha(i) * t)
    return A_exact(t) * (s - GAMMA)


def C_approx(t, N):
    """C_N(t) = prod_{j<N} (1 + beta_j t), eq:app-approximants."""
    p = mp.mpc(1)
    for j in range(N):
        p *= 1 + beta(j) * t
    return p


def A_approx(t, N):
    """A_N(t) = (1 - gamma t/N)^N prod_{i<N} (1 - alpha_i t), eq:app-approximants."""
    p = (1 - GAMMA * t / N) ** N
    for i in range(N):
        p *= 1 - alpha(i) * t
    return p


def dC_approx(t, N):
    s = mp.mpc(0)
    for j in range(N):
        s += beta(j) / (1 + beta(j) * t)
    return C_approx(t, N) * s


def dA_approx(t, N):
    s = -GAMMA / (1 - GAMMA * t / N)
    for i in range(N):
        s += -alpha(i) / (1 - alpha(i) * t)
    return A_approx(t, N) * s


def H(z, t):
    """H_z(t) = (1 - z) C(t) + z A(t), the pencil of eq:app-Hz."""
    return (1 - z) * C_exact(t) + z * A_exact(t)


def dH(z, t):
    return (1 - z) * dC_exact(t) + z * dA_exact(t)


def H_approx(z, t, N):
    return (1 - z) * C_approx(t, N) + z * A_approx(t, N)


def dH_approx(z, t, N):
    return (1 - z) * dC_approx(t, N) + z * dA_approx(t, N)


class Contour:
    """A circle |t| = radius with C, C', A, A' cached at every quadrature node.

    H_z and H_z' are then linear in z at each node, so sweeping z costs nothing
    beyond the arithmetic.
    """

    def __init__(self, radius, n=NQUAD, centre=mp.mpc(0)):
        self.radius = mp.mpf(radius)
        self.n = n
        self.centre = mp.mpc(centre)
        self.t = [self.centre + self.radius * mp.exp(2j * mp.pi * m / n) for m in range(n)]
        self.Cv = [C_exact(t) for t in self.t]
        self.dCv = [dC_exact(t) for t in self.t]
        self.Av = [A_exact(t) for t in self.t]
        self.dAv = [dA_exact(t) for t in self.t]

    def Hv(self, z):
        return [(1 - z) * c + z * a for c, a in zip(self.Cv, self.Av)]

    def dHv(self, z):
        return [(1 - z) * c + z * a for c, a in zip(self.dCv, self.dAv)]

    def integrate(self, vals):
        """(2 pi i)^{-1} int f(t) dt from f sampled at the nodes."""
        acc = mp.mpc(0)
        for t, v in zip(self.t, vals):
            acc += v * (t - self.centre)
        return acc / self.n


def circle_integral(f, radius, centre=mp.mpc(0), n=NQUAD):
    """(2 pi i)^{-1} int_{|t - center| = radius} f(t) dt, trapezoid rule."""
    acc = mp.mpc(0)
    for m in range(n):
        t = centre + radius * mp.exp(2j * mp.pi * m / n)
        acc += f(t) * (t - centre)
    return acc / n


def esymm(vals, m):
    """e_m of a finite list, by the generating product."""
    k = len(vals)
    coeffs = [mp.mpc(1)] + [mp.mpc(0)] * k
    for v in vals:
        for i in range(k, 0, -1):
            coeffs[i] += coeffs[i - 1] * v
    return coeffs[m]


def psum(vals, m):
    return sum((v**m for v in vals), mp.mpc(0))


def esymm_from_psum(p, k):
    """e_0..e_k from p_1..p_k by m e_m = sum_{i=1..m} (-1)^{i-1} e_{m-i} p_i.

    The recursion the Lean induction runs, transported from
    MvPolynomial.mul_esymm_eq_sum; it divides by m, hence characteristic 0.
    """
    e = [mp.mpc(1)]
    for m in range(1, k + 1):
        acc = mp.mpc(0)
        for i in range(1, m + 1):
            acc += (-1) ** (i - 1) * e[m - i] * p[i - 1]
        e.append(acc / m)
    return e


def packet_roots(z, radius, grid=9):
    """Zeros of H_z in |t| < radius, by Newton iteration from a grid, then deduped.

    Independent of every contour integral below, so the argument-principle
    checks that compare against these roots are not circular.
    """
    starts = []
    for a in range(grid):
        for b in range(grid):
            re = -radius + 2 * radius * mp.mpf(a) / (grid - 1)
            im = -radius + 2 * radius * mp.mpf(b) / (grid - 1)
            if abs(mp.mpc(re, im)) < radius:
                starts.append(mp.mpc(re, im))
    found = []
    for s in starts:
        try:
            r = mp.findroot(lambda t: H(z, t), s, solver="muller", tol=mp.mpf(10) ** -40)
        except (ValueError, ZeroDivisionError):
            continue
        r = mp.mpc(r)
        if abs(r) >= radius * mp.mpf("0.9999"):
            continue
        if abs(H(z, r)) > mp.mpf(10) ** -18:
            continue
        if all(abs(r - q) > mp.mpf(10) ** -12 for q in found):
            found.append(r)
    return sorted(found, key=lambda w: (abs(w), mp.im(w)))


def report(label, text):
    print(f"  {label}: {text}")


# ---------------------------------------------------------------------------
# Setup.  The zeros of H_(z_0) have moduli 0.8164, 1.4874, 3.6494, 4.7436, so a
# packet of k = 2 is separated by the whole annulus 1.4874 < |t| < 3.6494; r_-
# and r_+ are placed inside it, and r_0 below the innermost zero.
# ---------------------------------------------------------------------------

Z0 = mp.mpc("0.35", "0.22")
R0 = mp.mpf("0.4")
RMINUS = mp.mpf("2.2")
RPLUS = mp.mpf("2.6")

print("Appendix A, lem:app-root-convergence: the Lean route")

CM = Contour(RMINUS)
CP = Contour(RPLUS)

# Quadrature validation by refinement.
Hm, dHm = CM.Hv(Z0), CM.dHv(Z0)
cbase = CM.integrate([d / h for d, h in zip(dHm, Hm)])
CM2 = Contour(RMINUS, n=2 * NQUAD)
Hm2, dHm2 = CM2.Hv(Z0), CM2.dHv(Z0)
cfine = CM2.integrate([d / h for d, h in zip(dHm2, Hm2)])
assert abs(cbase - cfine) < mp.mpf(10) ** -22, (cbase, cfine)
report(
    "quadrature",
    f"count integral stable to {mp.nstr(abs(cbase - cfine), 3)} at {NQUAD} -> {2 * NQUAD}",
)

ROOTS = packet_roots(Z0, RMINUS)
K = len(ROOTS)
assert K == 2, (K, ROOTS)
for a in ROOTS:
    assert abs(H(Z0, a)) < mp.mpf(10) ** -18, (a, H(Z0, a))
    assert abs(a) < RMINUS
report(
    "packet",
    f"k = {K} zeros of H_z inside |t| < {RMINUS}, at "
    + ", ".join(mp.nstr(a, 10) for a in ROOTS),
)

# Assertion 1 of the lemma: no zero in |t| <= r_0.  This is the clause
# Deformation.exists_radius_norm_pencilFun_ge already supplies in Lean, with the
# constant 1/2 that lemma proves.
low0 = min(abs(H(Z0, R0 * mp.exp(2j * mp.pi * m / 256))) for m in range(256))
assert low0 > mp.mpf("0.5"), low0
assert not any(abs(a) <= R0 for a in ROOTS)
report("r_0 clause", f"inf |H_z| on |t| = {R0} is {mp.nstr(low0, 6)} > 1/2, and no zero inside")

# Both radii of assertion 1 enclose the same k, with no zero on either circle.
Hp, dHp = CP.Hv(Z0), CP.dHv(Z0)
cp = CP.integrate([d / h for d, h in zip(dHp, Hp)])
assert abs(cp - K) < mp.mpf(10) ** -15, cp
lowm = min(abs(v) for v in Hm)
lowp = min(abs(v) for v in Hp)
assert lowm > 0 and lowp > 0
report(
    "r_- < r_+",
    f"both enclose k = {K}; inf |H_z| is {mp.nstr(lowm, 6)} on |t| = {RMINUS} "
    f"and {mp.nstr(lowp, 6)} on |t| = {RPLUS}",
)


# ---------------------------------------------------------------------------
# (1) The weighted argument principle.
# ---------------------------------------------------------------------------

print("weighted argument principle")

TESTS = [
    ("1", lambda t: mp.mpc(1)),
    ("t", lambda t: t),
    ("t^2", lambda t: t**2),
    ("t^3", lambda t: t**3),
    ("exp t", lambda t: mp.e**t),
    ("1/(3-t)", lambda t: 1 / (3 - t)),
]
worst = mp.mpf(0)
for name, phi in TESTS:
    lhs = CM.integrate([phi(t) * d / h for t, d, h in zip(CM.t, dHm, Hm)])
    rhs = sum((phi(a) for a in ROOTS), mp.mpc(0))
    err = abs(lhs - rhs)
    worst = max(worst, err)
    assert err < mp.mpf(10) ** -18, (name, lhs, rhs, err)
report("phi", "1, t, t^2, t^3, exp t, 1/(3-t) all match sum_j phi(a_j)")
report("worst residual", mp.nstr(worst, 4))

assert abs(cbase - K) < mp.mpf(10) ** -18, (cbase, K)
report("phi = 1", f"count integral = {mp.nstr(mp.re(cbase), 12)}, exactly k = {K}")

# phi(t) = t^m: the power sums sigma_m of eq:app-root-power-sums.
SIGMA = [CM.integrate([t**m * d / h for t, d, h in zip(CM.t, dHm, Hm)]) for m in range(1, K + 1)]
for m in range(1, K + 1):
    assert abs(SIGMA[m - 1] - psum(ROOTS, m)) < mp.mpf(10) ** -18, m
report("sigma_m", f"power sums m = 1..{K} match the enclosed roots")


# ---------------------------------------------------------------------------
# (2) The factorization hypothesis of the Lean statement.
# ---------------------------------------------------------------------------

print("factored form H_z = prod_j (t - a_j) * g")


def cofactor(t):
    p = mp.mpc(1)
    for a in ROOTS:
        p *= t - a
    return H(Z0, t) / p


# g extends across each a_j: the values on a small circle about a_j agree with
# their mean, so there is no pole, and the mean is nonzero, so no extra zero.
for a in ROOTS:
    vals = [cofactor(a + mp.mpf("1e-8") * mp.exp(2j * mp.pi * m / 64)) for m in range(64)]
    mean = sum(vals) / 64
    spread = max(abs(v - mean) for v in vals)
    assert spread < mp.mpf(10) ** -6, (a, spread)
    assert abs(mean) > mp.mpf("1e-3"), (a, mean)
report("removable", "g is finite and nonzero at every a_j (no pole, no extra zero)")

glow = min(
    abs(cofactor(rad * mp.exp(2j * mp.pi * m / 128)))
    for m in range(128)
    for rad in [RMINUS * mp.mpf(s) / 24 for s in range(1, 25)]
)
assert glow > mp.mpf("1e-3"), glow
report("zero-free", f"inf |g| sampled over |t| <= {RMINUS} is {mp.nstr(glow, 6)} > 0")

tcheck = mp.mpc("1.3", "-0.7")
prod = mp.mpc(1)
for a in ROOTS:
    prod *= tcheck - a
assert abs(prod * cofactor(tcheck) - H(Z0, tcheck)) < mp.mpf(10) ** -22
report("identity", "prod_j (t - a_j) * g(t) = H_z(t) off the roots")


# ---------------------------------------------------------------------------
# (3) Count stability from derivative convergence, not from Rouche.
# ---------------------------------------------------------------------------

print("count stability without Rouche")

report("inf |H_z| on the contour", mp.nstr(lowm, 6))

prev_sup = None
first_good = None
rows = []
for N in [4, 8, 16, 32, 64, 128]:
    HN = [H_approx(Z0, t, N) for t in CM.t]
    dHN = [dH_approx(Z0, t, N) for t in CM.t]
    sup0 = max(abs(u - v) for u, v in zip(HN, Hm))
    sup1 = max(abs(u - v) for u, v in zip(dHN, dHm))
    supq = max(abs(dn / hn - d / h) for dn, hn, d, h in zip(dHN, HN, dHm, Hm))
    cN = CM.integrate([d / h for d, h in zip(dHN, HN)])
    gap = abs(cN - cbase)
    # The bound the Lean proof uses: |(2 pi i)^{-1} int (f - g)| <= r sup|f - g|.
    assert gap <= RMINUS * supq * (1 + mp.mpf(10) ** -12), (N, gap, RMINUS * supq)
    rows.append((N, sup0, sup1, supq, gap))
    if prev_sup is not None:
        assert sup0 < prev_sup, (N, sup0, prev_sup)
    prev_sup = sup0
    if RMINUS * supq < 1:
        if first_good is None:
            first_good = N
        # An integer within distance < 1 of an integer IS that integer.
        assert abs(mp.re(cN) - K) < mp.mpf("1e-12"), (N, cN)
        assert abs(mp.im(cN)) < mp.mpf("1e-12"), (N, cN)

for N, s0, s1, sq, gap in rows:
    report(
        f"N = {N:3d}",
        f"sup|H_N - H| = {mp.nstr(s0, 4)}, sup|H_N' - H'| = {mp.nstr(s1, 4)}, "
        f"r*sup|quotient| = {mp.nstr(RMINUS * sq, 4)}, |count gap| = {mp.nstr(gap, 4)}",
    )
assert first_good is not None
report("counts lock", f"the bound drops below 1 at N = {first_good}, and the count is {K} there")

# The neighborhood U of assertion 2: the same k, uniformly in z near z_0.
URAD = mp.mpf("0.05")
NU = 16
for m in range(NU):
    zz = Z0 + URAD * mp.exp(2j * mp.pi * m / NU)
    hv, dhv = CM.Hv(zz), CM.dHv(zz)
    cz = CM.integrate([d / h for d, h in zip(dhv, hv)])
    assert abs(cz - K) < mp.mpf(10) ** -15, (zz, cz)
    hn = [H_approx(zz, t, 64) for t in CM.t]
    dhn = [dH_approx(zz, t, 64) for t in CM.t]
    cn = CM.integrate([d / h for d, h in zip(dhn, hn)])
    assert abs(cn - K) < mp.mpf(10) ** -12, (zz, cn)
report("neighborhood U", f"count is k = {K} for H_z and for H_(N,z) at N = 64, all |z - z_0| = {URAD}")


# ---------------------------------------------------------------------------
# (4) Newton's identities and the continuity they give.
# ---------------------------------------------------------------------------

print("Newton's identities over C")

rng = [mp.mpc(mp.cos(7 * i + 1), mp.sin(3 * i + 2)) * (1 + mp.mpf(i) / 11) for i in range(6)]
for k in range(1, 7):
    vals = rng[:k]
    for m in range(1, k + 1):
        lhs = m * esymm(vals, m)
        rhs = sum(
            ((-1) ** (i - 1) * esymm(vals, m - i) * psum(vals, i) for i in range(1, m + 1)),
            mp.mpc(0),
        )
        assert abs(lhs - rhs) < mp.mpf(10) ** -18 * (1 + abs(lhs)), (k, m, lhs, rhs)
    # and the recursion, run forward from the power sums alone, recovers e.
    got = esymm_from_psum([psum(vals, i) for i in range(1, k + 1)], k)
    for m in range(k + 1):
        assert abs(got[m] - esymm(vals, m)) < mp.mpf(10) ** -18 * (1 + abs(got[m])), (k, m)
report("recursion", "m e_m = sum_{i=1..m} (-1)^{i-1} e_{m-i} p_i for every k <= 6, m <= k")
report("solved forward", "e_0..e_k recovered from p_1..p_k alone, dividing by m")

# The recursion divides by m, so it determines e_m only in characteristic 0: at
# k = m = 2 over a ring of characteristic 2, 2 e_2 = 0 says nothing about e_2.
report("char 0", "the division by m is why the Lean statement is over a characteristic-0 field")

# Continuity: power sums converging forces the esymm to converge.
base = rng[:4]
for eps in [mp.mpf(10) ** -k for k in range(2, 8)]:
    pert = [v + eps * mp.mpc(mp.cos(5 * i), mp.sin(2 * i)) for i, v in enumerate(base)]
    dp = max(abs(psum(pert, m) - psum(base, m)) for m in range(1, 5))
    de = max(abs(esymm(pert, m) - esymm(base, m)) for m in range(1, 5))
    assert de < 200 * dp, (eps, dp, de)
report("continuity", "|Delta e| stays within a fixed multiple of |Delta p| as eps -> 0")

# The packet polynomial, built twice: from the roots, and from the contour power
# sums through the recursion.  eq:app-Weierstrass-convergence is the second
# route applied to H_(N,z).
W_from_roots = [esymm(ROOTS, m) for m in range(K + 1)]
W_from_psums = esymm_from_psum(SIGMA, K)
routes = max(abs(u - v) for u, v in zip(W_from_roots, W_from_psums))
assert routes < mp.mpf(10) ** -18, routes
report("two routes to W_z", f"esymm(roots) vs Newton(sigma) agree to {mp.nstr(routes, 4)}")

last = None
for N in [8, 16, 32, 64, 128]:
    HN = [H_approx(Z0, t, N) for t in CM.t]
    dHN = [dH_approx(Z0, t, N) for t in CM.t]
    sig = [CM.integrate([t**m * d / h for t, d, h in zip(CM.t, dHN, HN)]) for m in range(1, K + 1)]
    WN = esymm_from_psum(sig, K)
    err = max(abs(u - v) for u, v in zip(WN, W_from_roots))
    report(f"W_N at N = {N:3d}", f"sup coefficient error {mp.nstr(err, 4)}")
    if last is not None:
        assert err < last, (N, err, last)
    last = err
assert last < mp.mpf(10) ** -3, last
report("eq:app-Weierstrass-convergence", "W_(N,z) -> W_z coefficientwise, monotonically in N")

Rk = (-1) ** K * ((-1) ** K * W_from_roots[K])
prod_roots = mp.mpc(1)
for a in ROOTS:
    prod_roots *= a
assert abs(Rk - prod_roots) < mp.mpf(10) ** -20, (Rk, prod_roots)
report("R_k of eq:app-R-products", f"(-1)^k W_z(0) = prod_j a_j = {mp.nstr(Rk, 12)}")


# ---------------------------------------------------------------------------
# (5) Holomorphy of the power sums in z.
# ---------------------------------------------------------------------------

print("holomorphy of the power sums in z")

RHO = mp.mpf("0.05")
NZ = 48


def sigma(zz, m):
    hv, dhv = CM.Hv(zz), CM.dHv(zz)
    return CM.integrate([t**m * d / h for t, d, h in zip(CM.t, dhv, hv)])


def dsigma_dz(zz, m):
    """d/dz of sigma_m in closed form: d_z H = A - C, so d_z(H'/H) = (A'-C')/H - H'(A-C)/H^2."""
    hv, dhv = CM.Hv(zz), CM.dHv(zz)
    return CM.integrate(
        [
            t**m * ((da - dc) / h - d * (a - c) / h**2)
            for t, c, dc, a, da, h, d in zip(CM.t, CM.Cv, CM.dCv, CM.Av, CM.dAv, hv, dhv)
        ]
    )


for m in range(0, K + 1):
    vals = [sigma(Z0 + RHO * mp.exp(2j * mp.pi * l / NZ), m) for l in range(NZ)]
    # Cauchy's theorem: the plain closed-curve integral vanishes.
    raw = sum(v * mp.exp(2j * mp.pi * l / NZ) for l, v in enumerate(vals)) / NZ
    assert abs(raw) < mp.mpf(10) ** -18, (m, raw)
    # Cauchy's formula: the mean over the circle reproduces the center value.
    mean = sum(vals) / NZ
    assert abs(mean - sigma(Z0, m)) < mp.mpf(10) ** -18, (m, mean)
    # and the first Cauchy coefficient is the z-derivative.
    d1 = sum(v * mp.exp(-2j * mp.pi * l / NZ) for l, v in enumerate(vals)) / (NZ * RHO)
    assert abs(d1 - dsigma_dz(Z0, m)) < mp.mpf(10) ** -18, (m, d1, dsigma_dz(Z0, m))
report("Cauchy", f"m = 0..{K}: closed integral 0, mean = center, first coefficient = d/dz")
report("consequence", "the packet coefficients e_m(z) are holomorphic on U, by the recursion")


# ---------------------------------------------------------------------------
# (6) The hypotheses are load-bearing.
# ---------------------------------------------------------------------------

print("the hypotheses are not decorative")

# A root ON the contour: take the radius through the smallest packet root.
ron = abs(ROOTS[0])
vals_on = [abs(H(Z0, ron * mp.exp(2j * mp.pi * m / 4096))) for m in range(4096)]
assert min(vals_on) < mp.mpf("1e-3"), min(vals_on)
report(
    "root on the circle",
    f"inf |H_z| on |t| = {mp.nstr(ron, 8)} is {mp.nstr(min(vals_on), 3)}, no positive lower bound",
)

# The cofactor must be zero-free: give it a zero inside and the argument
# principle counts that too, so the identity of (1) fails by exactly one.
zin = mp.mpc("0.9", "0.4")
assert abs(zin) < RMINUS
bad = CM.integrate([d / h + 1 / (t - zin) for t, d, h in zip(CM.t, dHm, Hm)])
assert abs(bad - (K + 1)) < mp.mpf(10) ** -15, bad
assert abs(bad - K) > mp.mpf("0.5")
report("cofactor with a zero", f"the count reads {mp.nstr(mp.re(bad), 10)} = k + 1, not k")

print("PASS")
