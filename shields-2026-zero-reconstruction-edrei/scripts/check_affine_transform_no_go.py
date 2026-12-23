r"""Paper section 5.7 (Duality and intrinsic nonlinearity) -- prop:no-Markov, affine form.

prop:no-Markov excludes a universal Borel pushforward and a fixed Markov kernel.  This
probe settles whether the SAME witness pair excludes the strictly weaker hypothesis of an
affine positive transform, i.e. a map T on the Borel probability measures of [0,1] with

    T(s mu + (1-s) nu) = s T mu + (1-s) T nu      (0 <= s <= 1),

which need not satisfy the barycentric identity T mu = int T delta_p dmu(p) and so need not
be a kernel at all.  The route is absolute continuity rather than extreme points:

  (i)  an affine T into the probability measures extends to a positive linear map on the
       finite signed measures with ||T mu|| <= ||mu||, hence propagates mu << nu to
       T mu << T nu (truncation plus total variation);
  (ii) prop:no-Markov's own witnesses at the balanced terminal stratum a = b = k,

           D_1(z) = ((1+z)/(1-z))^k                 -> p_1 = 1/2
           D_2(z) = (1+z)^k/((1-2z)(1-z)^{k-1})     -> p_2 = 2/3

       satisfy mu_2 << mu_1 while T_k mu_1 = delta_{p_1} and T_k mu_2 = delta_{p_2} are
       mutually singular.  So (i) fails on the pair, and no affine positive T exists.

Checked here, in order:

  A  exact:  p_*(D_1) = 1/2, p_*(D_2) = 2/3 for k = 3, 5, 7, from eq:balanced-collapse and
     independently from the exact zeros of P_{n,k}, which are all equal to p_*.
  B  mu_1 is the fractional Cayley germ eq:app-fractional-Cayley at a = k: its closed-form
     density eq:app-fractional-density is strictly positive on (0,1), integrates to 1, and
     its distribution function matches the empirical zero measure of P_{n,1} for D_1.
  C  mu_2 is absolutely continuous with support in [0,1], so a mu_1-null set is Lebesgue-null
     and hence mu_2-null: mu_2 << mu_1.  Checked as no repeated zero of P_{n,1} for D_2 and
     containment of the empirical support.
  D  the mechanism of (i) on the finite-dimensional instance: for random positive affine maps
     (stochastic matrices) and random pairs mu = h nu with nu > 0, the truncations
     mu_M = min(h,M) nu satisfy 0 <= T mu_M <= M T nu entrywise and ||mu - mu_M|| -> 0, and
     T mu << T nu always follows.
  E  the pair violates it: delta_{p_2} is not absolutely continuous with respect to
     delta_{p_1} when p_1 != p_2.

A affine >= kernel is a strict weakening that no finite-dimensional check can witness: on a
finite grid every positive affine map IS a stochastic matrix.  D therefore verifies the
mechanism, not the strictness; the strictness is the failure of the barycentric identity.
"""

import random

import mpmath as mp
import sympy as sp

mp.mp.dps = 40

FAILURES = []


def check(name, cond, detail=""):
    status = "ok  " if cond else "FAIL"
    print(f"  [{status}] {name}" + (f"   {detail}" if detail else ""))
    if not cond:
        FAILURES.append(name)


# --------------------------------------------------------------------------- A

p = sp.Symbol("p")
t = sp.Symbol("t")


def params(k, which):
    """alpha, beta for f(t) = prod(1 - alpha_i t)/prod(1 + beta_j t), f(t) = D(-t)."""
    if which == 1:
        return [sp.Integer(1)] * k, [sp.Integer(1)] * k
    return [sp.Integer(1)] * k, [sp.Integer(2)] + [sp.Integer(1)] * (k - 1)


def p_star(alpha, beta):
    A = sp.prod(alpha)
    B = sp.prod(beta)
    return sp.Rational(B, A + B)


def B_coeffs(alpha, beta, n_max):
    """Exact Taylor coefficients B_0..B_{n_max} of 1/(1 - p + p f(t)), polynomial in p."""
    f = sp.Integer(1)
    for a in alpha:
        f *= 1 - a * t
    for b in beta:
        f /= 1 + b * t
    ser = sp.series(1 / (1 - p + p * f), t, 0, n_max + 1).removeO()
    poly = sp.Poly(sp.expand(ser), t)
    return [sp.expand(poly.coeff_monomial(t ** m)) for m in range(n_max + 1)]


def P_nk(alpha, beta, n, k):
    """P_{n,k}(p) = det[B_{n-i+j}]_{i,j=1}^{k} / p^k, exact in p."""
    B = B_coeffs(alpha, beta, n + k)
    M = sp.Matrix(k, k, lambda i, j: B[n - (i + 1) + (j + 1)])
    return sp.cancel(sp.expand(M.det()) / p ** k)


print("A  terminal points of the two witnesses, exact")
for k in (3, 5, 7):
    a1, b1 = params(k, 1)
    a2, b2 = params(k, 2)
    ps1, ps2 = p_star(a1, b1), p_star(a2, b2)
    check(f"k={k}: a=b=k for both", len(a1) == len(b1) == len(a2) == len(b2) == k)
    check(f"k={k}: p_*(D_1)=1/2, p_*(D_2)=2/3", ps1 == sp.Rational(1, 2) and ps2 == sp.Rational(2, 3),
          f"{ps1}, {ps2}")
    check(f"k={k}: p_1 != p_2, both in (0,1)", ps1 != ps2 and 0 < ps1 < 1 and 0 < ps2 < 1)

print()
print("   independent route: every zero of P_{n,k} equals p_*  (eq:balanced-collapse)")
for k in (3, 5):
    for which, ps in ((1, sp.Rational(1, 2)), (2, sp.Rational(2, 3))):
        al, be = params(k, which)
        for n in (k + 1, k + 2, k + 3):
            Pk = sp.Poly(sp.expand(P_nk(al, be, n, k)), p)
            lead = Pk.LC()
            target = sp.Poly(sp.expand(lead * (p - ps) ** (n - k)), p)
            check(f"k={k}, D_{which}, n={n}: P_{{n,k}} = c (p - p_*)^{{n-k}}",
                  sp.expand(Pk.as_expr() - target.as_expr()) == 0,
                  f"deg {Pk.degree()}, c = {lead}")

# --------------------------------------------------------------------------- B

def frac_cayley_density(a, x):
    """eq:app-fractional-density for the normalized germ eq:app-fractional-Cayley."""
    a = mp.mpf(a)
    r = ((1 - x) / x) ** (1 / a)
    th = mp.pi / a
    num = 2 * r * (1 + r ** 2) * mp.sin(th)
    den = mp.pi * a * x * (1 - x) * (1 - 2 * r ** 2 * mp.cos(2 * th) + r ** 4)
    return num / den


def frac_cdf(a, x):
    """int_0^x of the density, through x = u^a which removes the endpoint singularity."""
    a = mp.mpf(a)
    return mp.quad(lambda u: frac_cayley_density(a, u ** a) * a * u ** (a - 1),
                   [0, x ** (1 / a)])


print()
print("B  mu_1 is the fractional Cayley germ at a = k: density positive, mass 1, CDF match")
for k in (3, 5, 7):
    grid = [mp.mpf(j) / 400 for j in range(1, 400)]
    vals = [frac_cayley_density(k, x) for x in grid]
    check(f"k={k}: density > 0 on (0,1)", min(vals) > 0, f"min {mp.nstr(min(vals), 6)}")
    # r_a(1-x) = 1/r_a(x) leaves the density fixed, so it is symmetric about 1/2 --
    # which is D_1 being self-dual (alpha = beta)
    sym = max(abs(frac_cayley_density(k, x) - frac_cayley_density(k, 1 - x)) for x in grid)
    check(f"k={k}: density symmetric about 1/2", sym < mp.mpf("1e-30"),
          f"max asymmetry {mp.nstr(sym, 4)}")
    # the endpoint singularity is x^{1/a-1}; x = u^a regularizes it, and symmetry
    # halves the interval
    mass = 2 * frac_cdf(k, mp.mpf(1) / 2)
    check(f"k={k}: density integrates to 1", abs(mass - 1) < mp.mpf("1e-25"),
          f"mass {mp.nstr(mass, 25)}")


def rank_one_zeros_num(alpha, beta, n):
    """Real zeros of P_{n,1}: exact CRootOf objects, evaluated at 25 digits."""
    Pn = sp.Poly(sp.expand(P_nk(alpha, beta, n, 1)), p)
    return [mp.mpf(str(sp.N(r, 25))) for r in sorted(Pn.real_roots())]


N_EMP = 30
for k in (3, 5):
    al, be = params(k, 1)
    zs = rank_one_zeros_num(al, be, N_EMP)
    check(f"k={k}: P_{{{N_EMP},1}} has n-1 real zeros in (0,1)",
          len(zs) == N_EMP - 1 and 0 < zs[0] and zs[-1] < 1, f"{len(zs)} zeros")
    # empirical CDF against the closed-form CDF of eq:app-fractional-density
    worst = mp.mpf(0)
    for x in [mp.mpf(j) / 20 for j in range(1, 20)]:
        emp = mp.mpf(sum(1 for z in zs if z <= x)) / len(zs)
        cdf = frac_cdf(k, x) if x <= mp.mpf(1) / 2 else 1 - frac_cdf(k, 1 - x)
        worst = max(worst, abs(emp - cdf))
    check(f"k={k}: empirical CDF of P_{{n,1}} zeros matches the germ CDF",
          worst < mp.mpf("0.09"), f"sup|F_emp - F| = {mp.nstr(worst, 4)} at n={N_EMP}")

# --------------------------------------------------------------------------- C

print()
print("C  mu_2 absolutely continuous, support inside [0,1], so mu_2 << mu_1")
for k in (3, 5):
    al, be = params(k, 2)
    zs = rank_one_zeros_num(al, be, N_EMP)
    gaps = [zs[i + 1] - zs[i] for i in range(len(zs) - 1)]
    check(f"k={k}: P_{{{N_EMP},1}} zeros of D_2 simple and inside (0,1) (no atom)",
          len(zs) == N_EMP - 1 and min(gaps) > mp.mpf("1e-12") and 0 < zs[0] and zs[-1] < 1,
          f"min gap {mp.nstr(min(gaps), 4)}, support [{mp.nstr(zs[0],5)}, {mp.nstr(zs[-1],5)}]")
    # mu_1 has strictly positive density on all of (0,1), so it dominates any a.c. measure
    lo, hi = zs[0], zs[-1]
    dens_on_supp = [frac_cayley_density(k, lo + (hi - lo) * mp.mpf(j) / 200) for j in range(1, 200)]
    check(f"k={k}: mu_1 density bounded below on supp(mu_2)", min(dens_on_supp) > 0,
          f"min {mp.nstr(min(dens_on_supp), 6)}")

# --------------------------------------------------------------------------- D

print()
print("D  the affine mechanism on the finite-dimensional instance")
random.seed(20260820)
m = 12
bad_prop = 0
bad_trunc = 0
for trial in range(300):
    K = [[random.random() + 1e-3 for _ in range(m)] for _ in range(m)]
    # make some columns deterministic so T is not strictly positive
    for j in range(0, m, 4):
        K[random.randrange(m)][j] = 0.0
    for j in range(m):
        s = sum(K[i][j] for i in range(m))
        for i in range(m):
            K[i][j] /= s
    nu = [random.random() + 1e-6 for _ in range(m)]
    s = sum(nu)
    nu = [x / s for x in nu]
    h = [random.random() * 40 for _ in range(m)]
    mu = [h[j] * nu[j] for j in range(m)]
    s = sum(mu)
    mu = [x / s for x in mu]
    h = [mu[j] / nu[j] for j in range(m)]

    def apply(v):
        return [sum(K[i][j] * v[j] for j in range(m)) for i in range(m)]

    Tnu, Tmu = apply(nu), apply(mu)
    # a.c. propagation: Tnu_i = 0 forces Tmu_i = 0
    if any(Tnu[i] <= 1e-15 < Tmu[i] for i in range(m)):
        bad_prop += 1
    # truncation bound and TV convergence
    prev = None
    for M in (1.0, 4.0, 16.0, 64.0, 1e6):
        muM = [min(h[j], M) * nu[j] for j in range(m)]
        TmuM = apply(muM)
        if any(TmuM[i] > M * Tnu[i] + 1e-12 for i in range(m)):
            bad_trunc += 1
        tv = sum(abs(mu[j] - muM[j]) for j in range(m))
        if prev is not None and tv > prev + 1e-12:
            bad_trunc += 1
        prev = tv
    if prev > 1e-9:
        bad_trunc += 1

check("300 random positive affine maps all propagate absolute continuity", bad_prop == 0,
      f"violations {bad_prop}")
check("truncation bound T mu_M <= M T nu and ||mu - mu_M|| -> 0 hold throughout",
      bad_trunc == 0, f"violations {bad_trunc}")

# --------------------------------------------------------------------------- E

print()
print("E  the witness pair violates the propagated property")
p1, p2 = sp.Rational(1, 2), sp.Rational(2, 3)
# delta_{p_2} << delta_{p_1} would need delta_{p_2}(complement of {p_1}) = 0
mass_off = 1 if p2 != p1 else 0
check("delta_{p_2}(complement of {p_1}) = 1, so delta_{p_2} is not << delta_{p_1}",
      mass_off == 1, f"p_1 = {p1}, p_2 = {p2}")
check("so no affine positive T sends mu_1, mu_2 (with mu_2 << mu_1) to delta_{p_1}, delta_{p_2}",
      mass_off == 1)

print()
if FAILURES:
    raise SystemExit("FAILURES: " + ", ".join(FAILURES))
print("ALL PASS")
