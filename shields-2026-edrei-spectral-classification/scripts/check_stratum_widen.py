r"""Paper section 9 (Generic bi-infinite bands and two sinc edges) -- sec:bands,
thm:principal-pair and eq:sigma-band; and section 7 (Non-escape of fixed rank) --
subsec:asymptotic-nonomission, lem:rank-critical-points and eq:pkpm.

Both statements are printed on the generic bi-infinite simple-factor stratum
(a = b = infinity, all alpha_i distinct, all beta_j distinct).  This script tests
whether their proofs consume only the rank-local hypothesis

    (W_k)   D nonrational,  a >= k+1,  b >= k+1,  x_k < x_{k+1},  y_k < y_{k+1},

where x_i = 1/alpha_i are the positive zeros of f and -y_j = -1/beta_j its poles,
each listed with multiplicity and in increasing order.  (W_k) is self-dual under
f -> f^vee = 1/f(-t), which swaps a with b and the x's with the y's.

Eight witnesses, all with a genuine closed form so that H_p = (1-p)C + pA is
evaluated exactly rather than through a truncated symbol.  Four satisfy (W_k)
while violating the printed stratum, and four fail one clause of (W_k) and are
there to show that clause is load-bearing:

  W1  a = infinity, b = 2, k = 1.        A = sin(sqrt t)/sqrt t,  C = (1+t)(1+t/2).
      Off the printed stratum because b is FINITE; satisfies (W_1).
  W2  a = b = infinity, k = 1, with a DOUBLE numerator zero at 9 pi^2.
      A = (1 - t/(9 pi^2)) sin(sqrt t)/sqrt t,  C = sinh(sqrt t)/sqrt t.
      Off the printed stratum because the alpha_i are not distinct; satisfies (W_1).
  W3  a = infinity, b = 4, k = 3.        A = sin(sqrt t)/sqrt t,
      C = (1+t)(1+t/2)(1+t/3)(1+t/4).   b = k+1 exactly; satisfies (W_3).
  W6  a = b = infinity, k = 3, DOUBLE numerator zero at 4 pi^2, so x_2 = x_3
      while x_3 < x_4.  A = (1 - t/(4 pi^2)) sin(sqrt t)/sqrt t, C as in W2.
      Satisfies (W_3) with a repeated parameter immediately BELOW the rank-k gap,
      which the weaker reading "the first k+1 parameters are separated" excludes.
  W4  a = 0, gamma = 1, k = 1.           A = e^{-t},  C = sinh(sqrt t)/sqrt t.
      Fails a >= k+1.  Sharpness witness.
  W5  a = b = infinity, k = 1, DOUBLE numerator zero at pi^2, so x_1 = x_2.
      A = (1 - t/pi^2) sin(sqrt t)/sqrt t,  C = sinh(sqrt t)/sqrt t.
      Fails x_k < x_{k+1}.  Sharpness witness.
  W7  b = 0, a = infinity, k = 1.        A = sin(sqrt t)/sqrt t,  C = 1.
      Fails b >= k+1.  Sharpness witness, the Edrei dual of W4.
  W8  a = 1 = k, b = infinity.           A = 1 - t,  C = sinh(sqrt t)/sqrt t.
      Fails a >= k+1 but satisfies a >= k, and the conclusion STILL HOLDS: the
      rank-k gap on the positive axis is the unbounded one (x_k, infinity), where
      f vanishes at x_k and tends to 0 at +infinity, so tau_{k,+} exists in it.
      So (W_k) is sufficient but not necessary, and the true boundary of the
      argument is a >= k, b >= k with x_{a+1} = y_{b+1} = +infinity.  Run through
      the argument principle alone, the escaping ranks above k+1 putting no bound
      on the radius a truncation would have to cover.

For W1, W2, W3, W6 the full conclusion of thm:principal-pair is checked: the rank-k
critical points of lem:rank-critical-points exist and are unique on each
half-axis, their radial ranks are k (checked by counting zeros of H_p inside the
critical modulus, which is what lem:radial-rank asserts), 0 < p_{k,-} < p_{k,+} < 1,
the ranks k and k+1 level roots are a nonreal conjugate pair exactly on
(p_{k,-}, p_{k,+}) and real with separated moduli off [p_{k,-}, p_{k,+}], the pair
is separated from ranks k-1 and k+2 throughout, and the two ends of (0,1) are not
equimodular -- the last being the one paragraph of the printed proof that names the
stratum.  W6 is the sharpest of the four: there the printed sentence "the first
k+1 moduli are eventually pairwise distinct" is FALSE, the first four moduli
tending to pi^2, 4pi^2, 4pi^2, 9pi^2, while ranks 3 and 4 separate all the same.

For W4, W5 and W7 the failure of (W_k) is fatal: no rank-k critical point exists
on the half-axis in question, so p_{k,+} (respectively p_{k,-}) is undefined, and
the ranks 1, 2 roots stay equimodular as p -> 1^- (respectively p -> 0^+), so
Sigma_1 cap (0,1) is not a compact subinterval of (0,1) and eq:sigma-band fails.

Two independent root routes are run and compared:

  (A) truncate the Taylor series of H_p and call mp.polyroots.  A and C here are
      entire of order 1/2 in t (or e^{-t}), so the tail is bounded by the terms
      dropped and the truncation error is asserted, not assumed.
  (B) the argument principle: count zeros of H_p in |t| < r by integrating
      H_p'/H_p, then recover them from the power sums s_m = sum t_i^m via
      Newton's identities.  Route B uses only closed-form evaluations of A, C,
      A', C' and no series at all.

Every displayed quantity is asserted.  The run takes about half an hour, the cost
being one Durand-Kerner call per tested parameter on a truncation of degree 54 to
84, which is what buys the root positions with no float64 anywhere.
"""

import mpmath as mp

mp.mp.dps = 60

PI2 = mp.pi ** 2


# ------------------------------------------------------------------ utilities

CHECKS = [0]


def ok(cond, msg):
    CHECKS[0] += 1
    if not cond:
        raise AssertionError(msg)


def fact(n):
    return mp.factorial(n)


def taylor_sin_sqrt(N):
    """sin(sqrt t)/sqrt t = sum_{n>=0} (-1)^n t^n/(2n+1)!."""
    return [(-1) ** n / fact(2 * n + 1) for n in range(N + 1)]


def taylor_sinh_sqrt(N):
    """sinh(sqrt t)/sqrt t = sum_{n>=0} t^n/(2n+1)!."""
    return [mp.mpf(1) / fact(2 * n + 1) for n in range(N + 1)]


def taylor_exp_minus(N):
    """e^{-t} = sum (-1)^n t^n/n!."""
    return [(-1) ** n / fact(n) for n in range(N + 1)]


def poly_mul(u, v, N):
    """Truncated product of two coefficient lists, ascending order."""
    out = [mp.mpf(0)] * (N + 1)
    for i, ui in enumerate(u):
        if i > N:
            break
        for j, vj in enumerate(v):
            if i + j > N:
                break
            out[i + j] += ui * vj
    return out


def poly_from_poles_ascending(ys):
    """Coefficients, ascending, of prod_j (1 + t/y_j) -- a finite C of eq:fAC."""
    out = [mp.mpf(1)]
    for y in ys:
        nxt = [mp.mpf(0)] * (len(out) + 1)
        for i, c in enumerate(out):
            nxt[i] += c
            nxt[i + 1] += c / y
        out = nxt
    return out


def even_sqrt(fpos, fneg, at_zero):
    """Wrap an even function of sqrt(t) so that a real t of either sign returns a
    real mpf.  mp.sqrt of a negative real gives a pure imaginary, and the
    cancellation that makes the value real again leaves a spurious imaginary
    part that would break every sign comparison below."""
    def g(t):
        if mp.im(t) == 0:
            x = mp.mpf(mp.re(t))
            if x == 0:
                return at_zero
            return fpos(mp.sqrt(x)) if x > 0 else fneg(mp.sqrt(-x))
        return fpos(mp.sqrt(t))
    return g


# sin(sqrt t)/sqrt t and its derivative; for t < 0 the same function is
# sinh(s)/s with s = sqrt(-t).
sinc_sqrt = even_sqrt(lambda u: mp.sin(u) / u,
                      lambda s: mp.sinh(s) / s,
                      mp.mpf(1))
sinc_sqrt_prime = even_sqrt(
    lambda u: (u * mp.cos(u) - mp.sin(u)) / (2 * u ** 3),
    lambda s: (mp.sinh(s) - s * mp.cosh(s)) / (2 * s ** 3),
    -mp.mpf(1) / 6)

sinhc_sqrt = even_sqrt(lambda u: mp.sinh(u) / u,
                       lambda s: mp.sin(s) / s,
                       mp.mpf(1))
sinhc_sqrt_prime = even_sqrt(
    lambda u: (u * mp.cosh(u) - mp.sinh(u)) / (2 * u ** 3),
    lambda s: (mp.sin(s) - s * mp.cos(s)) / (2 * s ** 3),
    mp.mpf(1) / 6)

# sqrt(z) cot(sqrt z) and sqrt(z) coth(sqrt z), the two logarithmic-derivative
# kernels of the transcendental factors.
u_cot_u = even_sqrt(lambda u: u * mp.cos(u) / mp.sin(u),
                    lambda s: s * mp.cosh(s) / mp.sinh(s),
                    mp.mpf(1))
u_coth_u = even_sqrt(lambda u: u * mp.cosh(u) / mp.sinh(u),
                     lambda s: s * mp.cos(s) / mp.sin(s),
                     mp.mpf(1))


# ------------------------------------------------------------------- symbols

class Symbol:
    """f = A/C, with closed forms for A, C, A', C', the Taylor lists of A and C,
    and the closed form of the Pick function R = -z f'/f of eq:PickR."""

    def __init__(self, name, A, Ap, C, Cp, Ataylor, Ctaylor, R, xs, ys,
                 a_finite, b_finite, gamma=0):
        self.name = name
        self.A, self.Ap, self.C, self.Cp = A, Ap, C, Cp
        self.Ataylor, self.Ctaylor = Ataylor, Ctaylor
        self.R = R
        self.xs, self.ys = xs, ys          # increasing, with multiplicity
        self.a_finite, self.b_finite = a_finite, b_finite
        self.gamma = gamma
        self._cache = {}

    def f(self, t):
        return self.A(t) / self.C(t)

    def H(self, p, t):
        return (1 - p) * self.C(t) + p * self.A(t)

    def Hp(self, p, t):
        return (1 - p) * self.Cp(t) + p * self.Ap(t)

    def taylors(self, N):
        if N not in self._cache:
            self._cache[N] = (self.Ataylor(N), self.Ctaylor(N))
        return self._cache[N]

    def Htaylor(self, p, N):
        a, c = self.taylors(N)
        return [(1 - p) * c[i] + p * a[i] for i in range(N + 1)]

    def f2(self, t):
        return mp.diff(self.f, t, 2)


def make_W1():
    ys = [mp.mpf(1), mp.mpf(2)]
    Cco = poly_from_poles_ascending(ys)                 # (1+t)(1+t/2)

    def C(t):
        return (1 + t) * (1 + t / 2)

    def Cp(t):
        return mp.mpf(3) / 2 + t

    def R(z):
        return (1 - u_cot_u(z)) / 2 + z / (z + 1) + z / (z + 2)

    return Symbol(
        "W1  a=inf, b=2, k=1",
        sinc_sqrt, sinc_sqrt_prime, C, Cp,
        taylor_sin_sqrt, lambda N: Cco + [mp.mpf(0)] * (N + 1 - len(Cco)),
        R,
        [n ** 2 * PI2 for n in range(1, 12)], ys,
        a_finite=None, b_finite=2)


def make_W2():
    x0 = 9 * PI2                       # the doubled numerator zero

    def A(t):
        return (1 - t / x0) * sinc_sqrt(t)

    def Ap(t):
        return -sinc_sqrt(t) / x0 + (1 - t / x0) * sinc_sqrt_prime(t)

    def Ataylor(N):
        return poly_mul(taylor_sin_sqrt(N), [mp.mpf(1), -1 / x0], N)

    def R(z):
        return (1 - u_cot_u(z)) / 2 + z / (x0 - z) + (u_coth_u(z) - 1) / 2

    xs = sorted([n ** 2 * PI2 for n in range(1, 12)] + [x0])
    return Symbol(
        "W2  a=b=inf, double alpha at 9pi^2, k=1",
        A, Ap, sinhc_sqrt, sinhc_sqrt_prime, Ataylor, taylor_sinh_sqrt, R,
        xs, [n ** 2 * PI2 for n in range(1, 12)],
        a_finite=None, b_finite=None)


def make_W3():
    ys = [mp.mpf(y) for y in (1, 2, 3, 4)]
    Cco = poly_from_poles_ascending(ys)

    def C(t):
        out = mp.mpf(1)
        for y in ys:
            out *= 1 + t / y
        return out

    def Cp(t):
        s = mp.mpf(0)
        for y in ys:
            term = 1 / y
            for w in ys:
                if w is not y:
                    term *= 1 + t / w
            s += term
        return s

    def R(z):
        return (1 - u_cot_u(z)) / 2 + sum(z / (z + y) for y in ys)

    return Symbol(
        "W3  a=inf, b=4, k=3",
        sinc_sqrt, sinc_sqrt_prime, C, Cp,
        taylor_sin_sqrt, lambda N: Cco + [mp.mpf(0)] * (N + 1 - len(Cco)),
        R,
        [n ** 2 * PI2 for n in range(1, 12)], ys,
        a_finite=None, b_finite=4)


def make_W7():
    """b = 0: f = A is entire, so f > 0 on the whole negative axis and there is no
    rank-k critical point with negative critical value there.  This is the Edrei
    dual of W4 under f -> f^vee = 1/f(-t), which swaps a with b."""
    def R(z):
        return (1 - u_cot_u(z)) / 2

    return Symbol(
        "W7  b=0, a=inf, k=1 (sharpness of b >= k+1, dual to W4)",
        sinc_sqrt, sinc_sqrt_prime, lambda t: mp.mpf(1), lambda t: mp.mpf(0),
        taylor_sin_sqrt, lambda N: [mp.mpf(1)] + [mp.mpf(0)] * N, R,
        [n ** 2 * PI2 for n in range(1, 12)], [],
        a_finite=None, b_finite=0)


def make_W6():
    """a = b = infinity with x_2 = x_3 = 4 pi^2: a repeated parameter sitting
    immediately BELOW the rank-3 gap, which (W_3) allows and the reading
    "the first k+1 parameters are separated" would not."""
    x0 = 4 * PI2

    def A(t):
        return (1 - t / x0) * sinc_sqrt(t)

    def Ap(t):
        return -sinc_sqrt(t) / x0 + (1 - t / x0) * sinc_sqrt_prime(t)

    def Ataylor(N):
        return poly_mul(taylor_sin_sqrt(N), [mp.mpf(1), -1 / x0], N)

    def R(z):
        return (1 - u_cot_u(z)) / 2 + z / (x0 - z) + (u_coth_u(z) - 1) / 2

    xs = sorted([n ** 2 * PI2 for n in range(1, 12)] + [x0])
    return Symbol(
        "W6  a=b=inf, x_2 = x_3 = 4pi^2, k=3",
        A, Ap, sinhc_sqrt, sinhc_sqrt_prime, Ataylor, taylor_sinh_sqrt, R,
        xs, [n ** 2 * PI2 for n in range(1, 12)],
        a_finite=None, b_finite=None)


def make_W8():
    """a = 1 = k with b = infinity: the rank-k gap on the positive axis is the
    UNBOUNDED one (x_1, infinity), where f vanishes at x_1 and tends to 0 at
    +infinity, so tau_{k,+} still exists.  This is the case a = k, one step
    below a >= k+1."""
    def A(t):
        return 1 - t

    def Ap(t):
        return mp.mpf(-1)

    def R(z):
        return z / (1 - z) + (u_coth_u(z) - 1) / 2

    return Symbol(
        "W8  a=1=k, b=inf (the unbounded rank-k gap)",
        A, Ap, sinhc_sqrt, sinhc_sqrt_prime,
        lambda N: [mp.mpf(1), mp.mpf(-1)] + [mp.mpf(0)] * (N - 1),
        taylor_sinh_sqrt, R,
        [mp.mpf(1)], [n ** 2 * PI2 for n in range(1, 12)],
        a_finite=1, b_finite=None)


def make_rational(name, xs, ys, k):
    """gamma = 0 with both parameter families FINITE: D is rational.  H_p is then
    a polynomial of degree R = max(a,b) off the zero set of its leading
    coefficient, so its level roots are exact and no truncation is involved."""
    xs = [mp.mpf(x) for x in xs]
    ys = [mp.mpf(y) for y in ys]
    Aco = poly_from_zeros_ascending(xs)
    Cco = poly_from_poles_ascending(ys)

    def A(t):
        out = mp.mpf(1)
        for x in xs:
            out *= 1 - t / x
        return out

    def Ap(t):
        s_ = mp.mpf(0)
        for i, x in enumerate(xs):
            term = -1 / x
            for j, w in enumerate(xs):
                if j != i:
                    term *= 1 - t / w
            s_ += term
        return s_

    def C(t):
        out = mp.mpf(1)
        for y in ys:
            out *= 1 + t / y
        return out

    def Cp(t):
        s_ = mp.mpf(0)
        for i, y in enumerate(ys):
            term = 1 / y
            for j, w in enumerate(ys):
                if j != i:
                    term *= 1 + t / w
            s_ += term
        return s_

    def R(z):
        return (sum(z / (x - z) for x in xs) + sum(z / (z + y) for y in ys))

    sym = Symbol(name, A, Ap, C, Cp,
                 lambda N: Aco + [mp.mpf(0)] * (N + 1 - len(Aco)),
                 lambda N: Cco + [mp.mpf(0)] * (N + 1 - len(Cco)),
                 R, xs, ys, a_finite=len(xs), b_finite=len(ys))
    sym.Aco, sym.Cco, sym.k = Aco, Cco, k
    return sym


def poly_from_zeros_ascending(xs):
    """Coefficients, ascending, of prod_i (1 - t/x_i)."""
    out = [mp.mpf(1)]
    for x in xs:
        nxt = [mp.mpf(0)] * (len(out) + 1)
        for i, c in enumerate(out):
            nxt[i] += c
            nxt[i + 1] -= c / x
        out = nxt
    return out


def make_W4():
    def A(t):
        return mp.e ** (-t)

    def Ap(t):
        return -mp.e ** (-t)

    def R(z):
        return z + (u_coth_u(z) - 1) / 2

    return Symbol(
        "W4  a=0, gamma=1, b=inf, k=1 (sharpness of a >= k+1)",
        A, Ap, sinhc_sqrt, sinhc_sqrt_prime,
        taylor_exp_minus, taylor_sinh_sqrt, R,
        [], [n ** 2 * PI2 for n in range(1, 12)],
        a_finite=0, b_finite=None, gamma=1)


def make_W5():
    def A(t):
        return (1 - t / PI2) * sinc_sqrt(t)

    def Ap(t):
        return -sinc_sqrt(t) / PI2 + (1 - t / PI2) * sinc_sqrt_prime(t)

    def Ataylor(N):
        return poly_mul(taylor_sin_sqrt(N), [mp.mpf(1), -1 / PI2], N)

    def R(z):
        return (1 - u_cot_u(z)) / 2 + z / (PI2 - z) + (u_coth_u(z) - 1) / 2

    xs = sorted([n ** 2 * PI2 for n in range(1, 12)] + [PI2])
    return Symbol(
        "W5  a=b=inf, x_1 = x_2 = pi^2, k=1 (sharpness of x_k < x_{k+1})",
        A, Ap, sinhc_sqrt, sinhc_sqrt_prime, Ataylor, taylor_sinh_sqrt, R,
        xs, [n ** 2 * PI2 for n in range(1, 12)],
        a_finite=None, b_finite=None)


# ----------------------------------------------------------- root route (A)

def truncation_tail(coeffs_full, N, rad):
    """Bound sum_{n>N} |c_n| rad^n from the coefficients that were dropped."""
    return sum(abs(c) * rad ** n for n, c in enumerate(coeffs_full) if n > N)


def refine_root(sym, p, t0):
    """Polish an approximate root against the CLOSED FORM of H_p."""
    t = mp.findroot(lambda t: sym.H(p, t), t0, solver="secant",
                    tol=mp.mpf(10) ** (-mp.mp.dps))
    ok(abs(t - t0) < mp.mpf("0.05") * max(abs(t0), mp.mpf(1)),
       "%s: refinement moved from %s to %s -- a different root" % (sym.name, t0, t))
    return t


def smallest_roots(sym, p, count, N):
    """The `count` modulus-smallest roots of H_p.

    The truncation is validated rather than trusted.  A circle |t| = R is chosen
    in a modulus gap above the roots wanted; the dropped tail of the series is
    bounded on that circle and compared with the minimum of the truncation over
    it (a sampled Rouche comparison), so the truncation and H_p have the same
    number of zeros inside; the count inside is asserted to be the expected one,
    which is what fixes the modulus RANKS.  The roots themselves are located
    approximately from the truncation and then polished against the closed form
    of H_p, with the residual asserted.
    """
    co = sym.Htaylor(p, N)
    rev = list(reversed(co))
    with mp.workdps(30):
        approx = sorted(mp.polyroots(rev, maxsteps=800, extraprec=300),
                        key=lambda t: abs(t))
    ok(len(approx) > count, "%s: truncation degree %d too small for %d roots"
       % (sym.name, N, count))
    # Walk up to the first modulus gap at or above rank `count`: ranks k+2, k+3
    # can themselves be equimodular, and a circle through a root proves nothing.
    j = count
    while (j < len(approx) - 1
           and not abs(approx[j]) > abs(approx[j - 1]) * (1 + mp.mpf(10) ** (-6))):
        j += 1
    ok(j < len(approx) - 1, "%s: no modulus gap above rank %d" % (sym.name, count))
    R = mp.sqrt(abs(approx[j - 1]) * abs(approx[j]))
    tail = truncation_tail(sym.Htaylor(p, 2 * N + 40), N, R)
    lo = min(abs(mp.polyval(rev, R * mp.exp(2j * mp.pi * m / 128)))
             for m in range(128))
    ok(lo > mp.mpf(10) ** 6 * tail,
       "%s: at p=%s the dropped tail %s is not negligible against %s on |t|=%s"
       % (sym.name, mp.nstr(p, 8), tail, lo, mp.nstr(R, 8)))
    inside = sum(1 for t in approx if abs(t) < R)
    ok(inside == j, "%s: at p=%s found %d roots inside |t|<%s, expected %d"
       % (sym.name, mp.nstr(p, 8), inside, mp.nstr(R, 8), j))
    rs = [refine_root(sym, p, t) for t in approx[:count]]
    for i, t in enumerate(rs):
        scale = max(abs(sym.A(t)), abs(sym.C(t)), mp.mpf(1))
        ok(abs(sym.H(p, t)) / scale < mp.mpf(10) ** (-25),
           "%s: residual %s at p=%s root %s"
           % (sym.name, abs(sym.H(p, t)) / scale, mp.nstr(p, 8), t))
        for u in rs[:i]:
            ok(abs(t - u) > mp.mpf(10) ** (-20) * max(abs(t), 1),
               "%s: refinement collapsed two roots at p=%s" % (sym.name, mp.nstr(p, 8)))
    return rs


# ----------------------------------------------------------- root route (B)

def contour_moment(sym, p, r, m):
    """(1/2 pi i) oint_{|t|=r} t^m H_p'/H_p dt = sum of t_i^m over |t_i| < r."""
    def integrand(th):
        t = r * mp.exp(1j * th)
        return (t ** (m + 1)) * sym.Hp(p, t) / sym.H(p, t)

    val = mp.quad(integrand, [0, mp.pi / 2, mp.pi, 3 * mp.pi / 2, 2 * mp.pi],
                  maxdegree=8) / (2 * mp.pi)
    return val


def roots_in_disk(sym, p, r):
    """Roots of H_p in |t| < r via the argument principle and Newton's identities."""
    n = contour_moment(sym, p, r, 0)
    ok(abs(mp.im(n)) < mp.mpf("1e-12") and abs(mp.re(n) - mp.nint(mp.re(n))) < mp.mpf("1e-10"),
       "%s: zero count %s not an integer at p=%s r=%s" % (sym.name, n, p, r))
    N = int(mp.nint(mp.re(n)))
    if N == 0:
        return []
    s = [None] + [contour_moment(sym, p, r, m) for m in range(1, N + 1)]
    e = [mp.mpf(1)] + [mp.mpf(0)] * N
    for kk in range(1, N + 1):
        acc = mp.mpc(0)
        for i in range(1, kk + 1):
            acc += (-1) ** (i - 1) * e[kk - i] * s[i]
        e[kk] = acc / kk
    co = [(-1) ** j * e[j] for j in range(N + 1)]      # descending powers
    rs = mp.polyroots(co, maxsteps=400, extraprec=400)
    return sorted(rs, key=lambda t: abs(t))


def count_zeros(fun, funp, r):
    """Zeros of `fun` in |t| < r, by the argument principle.  A count needs only
    a few digits, so it is taken at reduced precision."""
    def integrand(th):
        t = r * mp.exp(1j * th)
        return t * funp(t) / fun(t)

    with mp.workdps(30):
        val = mp.quad(integrand, [0, mp.pi / 2, mp.pi, 3 * mp.pi / 2, 2 * mp.pi],
                      maxdegree=8) / (2 * mp.pi)
    ok(abs(mp.re(val) - mp.nint(mp.re(val))) < mp.mpf("1e-10"),
       "zero count %s not an integer at r=%s" % (val, r))
    return int(mp.nint(mp.re(val)))


def radius_with_count(sym, p, target, r0=mp.mpf(1)):
    """A radius carrying exactly `target` zeros of H_p, found by doubling and
    then bisecting on the argument-principle count.  Uses no series at all."""
    def cnt(r):
        return count_zeros(lambda t: sym.H(p, t), lambda t: sym.Hp(p, t), r)

    lo, hi = r0, r0
    while cnt(hi) < target:
        hi *= 2
        ok(hi < mp.mpf(10) ** 8, "%s: no radius carries %d roots at p=%s"
           % (sym.name, target, mp.nstr(p, 8)))
    if cnt(hi) == target:
        return hi
    while cnt(lo) >= target and lo > mp.mpf(10) ** (-8):
        lo /= 2
    for _ in range(40):
        mid = mp.sqrt(lo * hi)
        c = cnt(mid)
        if c < target:
            lo = mid
        elif c > target:
            hi = mid
        else:
            return mid
    ok(False, "%s: no radius isolates %d roots at p=%s (the pair may be "
              "equimodular with rank %d)" % (sym.name, target, mp.nstr(p, 8), target + 1))


def pair_by_route_B(sym, p, k):
    """The first k+1 roots of H_p through the argument principle alone."""
    r = radius_with_count(sym, p, k + 1)
    rs = roots_in_disk(sym, p, r)
    ok(len(rs) == k + 1, "%s: route B returned %d roots, expected %d"
       % (sym.name, len(rs), k + 1))
    for t in rs:
        scale = max(abs(sym.A(t)), abs(sym.C(t)), mp.mpf(1))
        ok(abs(sym.H(p, t)) / scale < mp.mpf(10) ** (-20),
           "%s: route B residual %s at p=%s" % (sym.name, abs(sym.H(p, t)) / scale,
                                                mp.nstr(p, 8)))
    return rs


# --------------------------------------------------- critical points, eq:pkpm

def bisect_R(sym, lo, hi):
    """The unique zero of R in (lo, hi); R is strictly increasing there by eq:Rprime."""
    lo, hi = mp.mpf(lo), mp.mpf(hi)
    a, b = lo + (hi - lo) / mp.mpf(10) ** 12, hi - (hi - lo) / mp.mpf(10) ** 12
    fa, fb = sym.R(a), sym.R(b)
    ok(fa < 0 < fb, "%s: R does not change sign on (%s,%s): %s, %s"
       % (sym.name, lo, hi, fa, fb))
    for _ in range(300):
        m = (a + b) / 2
        if sym.R(m) < 0:
            a = m
        else:
            b = m
    return (a + b) / 2


def check_R_closed_form(sym, pts):
    """The closed form of R against -z f'(z)/f(z) computed by differentiation."""
    for z in pts:
        lhs = sym.R(mp.mpf(z))
        rhs = -mp.mpf(z) * mp.diff(sym.f, mp.mpf(z)) / sym.f(mp.mpf(z))
        ok(abs(lhs - rhs) < mp.mpf(10) ** (-25) * max(abs(rhs), 1),
           "%s: R closed form %s != -z f'/f = %s at z=%s"
           % (sym.name, lhs, rhs, z))


# ------------------------------------------------------ per-witness routines

def widened_hypothesis(sym, k, r_between_x, r_above_x, r_between_y, r_above_y):
    """(W_k) verified from the functions, not from the parameter lists:
    A has exactly k zeros inside a radius between x_k and x_{k+1} and at least
    k+1 inside a larger radius, and likewise C for the poles."""
    nk = count_zeros(sym.A, sym.Ap, r_between_x)
    ok(nk == k, "%s: A has %d zeros in |t|<%s, expected %d"
       % (sym.name, nk, r_between_x, k))
    nk1 = count_zeros(sym.A, sym.Ap, r_above_x)
    ok(nk1 >= k + 1, "%s: A has only %d zeros in |t|<%s, need >= %d"
       % (sym.name, nk1, r_above_x, k + 1))
    mk = count_zeros(sym.C, sym.Cp, r_between_y)
    ok(mk == k, "%s: C has %d zeros in |t|<%s, expected %d"
       % (sym.name, mk, r_between_y, k))
    mk1 = count_zeros(sym.C, sym.Cp, r_above_y)
    ok(mk1 >= k + 1, "%s: C has only %d zeros in |t|<%s, need >= %d"
       % (sym.name, mk1, r_above_y, k + 1))
    print("  (W_%d) holds: A has %d zeros below the gap and >= %d overall; "
          "C has %d and >= %d." % (k, nk, k + 1, mk, k + 1))


def critical_pair(sym, k):
    """tau_{k,+} in (x_k, x_{k+1}), tau_{k,-} in (-y_{k+1}, -y_k); eq:pkpm."""
    tp = bisect_R(sym, sym.xs[k - 1], sym.xs[k])
    tm = bisect_R(sym, -sym.ys[k], -sym.ys[k - 1])
    for tau, sign in ((tp, +1), (tm, -1)):
        ok(sym.f(tau) < 0, "%s: f(tau)=%s not negative" % (sym.name, sym.f(tau)))
        ok(mp.sign(tau) == sign, "%s: tau %s on the wrong half-axis" % (sym.name, tau))
    ok(sym.f2(tp) > 0, "%s: f''(tau_+)=%s not positive" % (sym.name, sym.f2(tp)))
    ok(sym.f2(tm) < 0, "%s: f''(tau_-)=%s not negative" % (sym.name, sym.f2(tm)))
    pp = 1 / (1 - sym.f(tp))
    pm = 1 / (1 - sym.f(tm))
    ok(0 < pm < pp < 1, "%s: ordering 0 < %s < %s < 1 fails" % (sym.name, pm, pp))
    print("  tau_{k,+} = %s,  tau_{k,-} = %s" % (mp.nstr(tp, 12), mp.nstr(tm, 12)))
    print("  p_{k,-}   = %s,  p_{k,+}   = %s" % (mp.nstr(pm, 15), mp.nstr(pp, 15)))
    return tp, tm, pp, pm


def unique_rank_k_on_positive_axis(sym, k, jmax):
    """lem:rank-critical-points' uniqueness clause, run gap by gap: on the
    positive axis the only gap carrying a negative critical value of radial
    rank k is (x_k, x_{k+1}).  Radial rank in the gap (x_j, x_{j+1}) is j
    (lem:radial-rank), and sgn f = (-1)^j there by eq:radial-signs."""
    hits = []
    for j in range(0, jmax):
        lo = mp.mpf(0) if j == 0 else sym.xs[j - 1]
        hi = sym.xs[j]
        if hi - lo < mp.mpf(10) ** (-20):
            continue                              # degenerate gap: repeated zero
        mid = (lo + hi) / 2
        sgn = mp.sign(sym.f(mid))
        ok(sgn == (-1) ** j,
           "%s: sgn f = %s on gap %d, eq:radial-signs predicts %d"
           % (sym.name, sgn, j, (-1) ** j))
        if sgn < 0:
            hits.append(j)
    ok(k in hits,
       "%s: rank k=%d not among the negative-value gaps %s" % (sym.name, k, hits))
    ok(hits.count(k) == 1,
       "%s: rank k=%d occurs %d times among %s" % (sym.name, k, hits.count(k), hits))
    print("  negative-critical-value gaps on the positive axis (by radial rank): %s"
          % hits)


def unique_rank_k_on_negative_axis(sym, k, jmax, b_finite):
    """The mirror of the positive-axis clause, and the part that is new when b is
    finite: on the negative axis the only gap carrying a negative critical value
    of radial rank k is (-y_{k+1}, -y_k), and the unbounded gap beyond the last
    pole -- which exists exactly when b < infinity -- has radial rank b.  Radial
    rank in (-y_{j+1}, -y_j) is j (lem:radial-rank) and sgn f = (-1)^j there by
    eq:radial-signs."""
    hits = []
    bound = jmax if b_finite is None else min(jmax, b_finite)
    for j in range(0, bound):
        hi = mp.mpf(0) if j == 0 else -sym.ys[j - 1]
        lo = -sym.ys[j]
        if hi - lo < mp.mpf(10) ** (-20):
            continue                              # degenerate gap: repeated pole
        mid = (lo + hi) / 2
        sgn = mp.sign(sym.f(mid))
        ok(sgn == (-1) ** j,
           "%s: sgn f = %s on pole gap %d, eq:radial-signs predicts %d"
           % (sym.name, sgn, j, (-1) ** j))
        if sgn < 0:
            hits.append(j)
    tail = []
    if b_finite is not None:
        # the unbounded gap beyond the last pole
        for r in (sym.ys[b_finite - 1] * 2, sym.ys[b_finite - 1] * 100,
                  sym.ys[b_finite - 1] * 10000):
            sgn = mp.sign(sym.f(-r))
            ok(sgn == (-1) ** b_finite,
               "%s: sgn f(%s) = %s, eq:radial-signs predicts %d"
               % (sym.name, -r, sgn, (-1) ** b_finite))
        if (-1) ** b_finite < 0:
            tail = [b_finite]
        ok(b_finite != k, "%s: the unbounded pole gap has radial rank b = %d = k"
           % (sym.name, b_finite))
    ok(hits.count(k) == 1,
       "%s: rank k=%d occurs %d times among the negative-value pole gaps %s"
       % (sym.name, k, hits.count(k), hits + tail))
    print("  negative-critical-value gaps on the negative axis (by radial rank): "
          "%s%s" % (hits, (" plus the unbounded gap of rank %d" % tail[0]) if tail
                    else (" (no negative-value unbounded gap)" if b_finite is not None
                          else "")))


def radial_rank_at_endpoint(sym, k, tau, p_star):
    """lem:radial-rank, checked directly: at p = p_star the double level root at
    tau occupies modulus ranks k and k+1, i.e. H_{p_star} has exactly k-1 zeros
    of modulus < |tau| and exactly k+1 of modulus <= |tau|."""
    r = abs(tau)
    inner = count_zeros(lambda t: sym.H(p_star, t), lambda t: sym.Hp(p_star, t),
                        r * (1 - mp.mpf(10) ** (-6)))
    outer = count_zeros(lambda t: sym.H(p_star, t), lambda t: sym.Hp(p_star, t),
                        r * (1 + mp.mpf(10) ** (-6)))
    ok(inner == k - 1, "%s: %d zeros inside |tau|, expected %d"
       % (sym.name, inner, k - 1))
    ok(outer == k + 1, "%s: %d zeros within |tau|(1+eps), expected %d"
       % (sym.name, outer, k + 1))
    print("  radial rank at tau=%s: %d inside, %d within -- ranks %d,%d confirmed"
          % (mp.nstr(tau, 10), inner, outer, k, k + 1))


def band_grid(sym, k, pp, pm, N, npts=5):
    """eq:sigma-band: ranks k,k+1 equimodular exactly on [p_{k,-},p_{k,+}]."""
    width = pp - pm
    collar = width / 200
    inside, outside = 0, 0
    for i in range(npts):
        for p, expect in (
                (pm + collar + (width - 2 * collar) * mp.mpf(i) / (npts - 1), True),
                (pm * mp.mpf(i + 1) / (npts + 1), False),
                (pp + (1 - pp) * mp.mpf(i + 1) / (npts + 1), False)):
            rs = smallest_roots(sym, p, k + 2, N)
            tk, tk1, tk2 = rs[k - 1], rs[k], rs[k + 1]
            gap_lo = abs(rs[k - 2]) if k >= 2 else mp.mpf(0)
            ratio = abs(tk1) / abs(tk) - 1
            if expect:
                ok(abs(ratio) < mp.mpf(10) ** (-25),
                   "%s: p=%s inside band but |t_{k+1}|/|t_k|-1 = %s"
                   % (sym.name, mp.nstr(p, 10), ratio))
                ok(abs(mp.im(tk)) > mp.mpf(10) ** (-15) * abs(tk),
                   "%s: p=%s inside band but t_k real" % (sym.name, mp.nstr(p, 10)))
                ok(abs(tk1 - mp.conj(tk)) < mp.mpf(10) ** (-25) * abs(tk),
                   "%s: p=%s inside band but pair not conjugate"
                   % (sym.name, mp.nstr(p, 10)))
                inside += 1
            else:
                ok(ratio > mp.mpf(10) ** (-12),
                   "%s: p=%s outside band but moduli agree (ratio-1 = %s)"
                   % (sym.name, mp.nstr(p, 10), ratio))
                ok(abs(mp.im(tk)) < mp.mpf(10) ** (-20) * max(abs(tk), 1)
                   and abs(mp.im(tk1)) < mp.mpf(10) ** (-20) * max(abs(tk1), 1),
                   "%s: p=%s outside band but pair not real" % (sym.name, mp.nstr(p, 10)))
                outside += 1
            # eq:packet-gaps: the pair never touches ranks k-1 or k+2
            ok(abs(tk2) > abs(tk1) * (1 + mp.mpf(10) ** (-12)),
               "%s: p=%s rank k+1 not separated from k+2" % (sym.name, mp.nstr(p, 10)))
            if k >= 2:
                ok(abs(tk) > gap_lo * (1 + mp.mpf(10) ** (-12)),
                   "%s: p=%s rank k not separated from k-1" % (sym.name, mp.nstr(p, 10)))
    print("  eq:sigma-band verified: %d interior points equimodular with a "
          "conjugate pair, %d exterior points real and separated" % (inside, outside))


def ends_not_equimodular(sym, k, pp, pm, N, tol):
    """The one paragraph of thm:principal-pair's proof that names the stratum:
    as p -> 1^- the level roots converge to the zeros of A and as p -> 0^+ to
    those of C, so ranks k, k+1 separate at both ends.  The test parameters are
    taken outside [p_{k,-}, p_{k,+}] and driven to the two ends of (0,1)."""
    xk, xk1 = sym.xs[k - 1], sym.xs[k]
    prev = None
    for e in range(1, 5):
        p = 1 - (1 - pp) * mp.mpf(10) ** (-e)
        rs = smallest_roots(sym, p, k + 1, N)
        err = max(abs(rs[k - 1] - xk), abs(rs[k] - xk1))
        ok(abs(rs[k]) > abs(rs[k - 1]) * (1 + mp.mpf(10) ** (-6)),
           "%s: ranks k,k+1 not separated at 1-p = (1-p_+)*1e-%d" % (sym.name, e))
        ok(abs(mp.im(rs[k - 1])) < mp.mpf(10) ** (-20) * abs(rs[k - 1]),
           "%s: t_k not real at 1-p = (1-p_+)*1e-%d" % (sym.name, e))
        if prev is not None:
            ok(err < prev, "%s: convergence to the zeros of A not monotone" % sym.name)
            # A simple zero draws its level root in like (1-p); a zero of
            # multiplicity m like (1-p)^{1/m}, so the rate per decade is
            # 10^{-1/m} and W6's x_3 = x_2 is double.
            ok(mp.mpf("0.03") < err / prev < mp.mpf("0.4"),
               "%s: rate to the zeros of A is %s per decade, expected 10^{-1/m} "
               "for a zero of multiplicity m" % (sym.name, err / prev))
        prev = err
    ok(prev < tol * max(abs(xk), abs(xk1)),
       "%s: level roots do not converge to the zeros of A (err %s)"
       % (sym.name, prev))
    print("  p -> 1^-: t_k -> x_k, t_{k+1} -> x_{k+1} (final error %s), moduli split"
          % mp.nstr(prev, 6))

    yk, yk1 = sym.ys[k - 1], sym.ys[k]
    prev = None
    for e in range(1, 5):
        p = pm * mp.mpf(10) ** (-e)
        rs = smallest_roots(sym, p, k + 1, N)
        err = max(abs(rs[k - 1] + yk), abs(rs[k] + yk1))
        ok(abs(rs[k]) > abs(rs[k - 1]) * (1 + mp.mpf(10) ** (-6)),
           "%s: ranks k,k+1 not separated at p = p_-*1e-%d" % (sym.name, e))
        ok(abs(mp.im(rs[k - 1])) < mp.mpf(10) ** (-20) * abs(rs[k - 1]),
           "%s: t_k not real at p = p_-*1e-%d" % (sym.name, e))
        if prev is not None:
            ok(err < prev, "%s: convergence to the zeros of C not monotone" % sym.name)
            ok(mp.mpf("0.03") < err / prev < mp.mpf("0.4"),
               "%s: rate to the zeros of C is %s per decade, expected 10^{-1/m} "
               "for a pole of multiplicity m" % (sym.name, err / prev))
        prev = err
    ok(prev < tol * max(abs(yk), abs(yk1)),
       "%s: level roots do not converge to the zeros of C (err %s)"
       % (sym.name, prev))
    print("  p -> 0^+: t_k -> -y_k, t_{k+1} -> -y_{k+1} (final error %s), moduli split"
          % mp.nstr(prev, 6))


def cross_check_routes(sym, p, k, N, r_disk):
    """Route A (series truncation) against route B (argument principle).

    The two lists are matched by nearest neighbor rather than sorted: an
    equimodular conjugate pair has two roots whose moduli agree to the last bit
    and not beyond it, so any sort keyed on the modulus can order the pair one
    way in one route and the other way in the other.
    """
    ra = smallest_roots(sym, p, k + 1, N)
    rb = roots_in_disk(sym, p, r_disk)
    ok(len(rb) >= k + 1, "%s: route B found only %d roots in |t|<%s"
       % (sym.name, len(rb), r_disk))
    used = []
    for i, t in enumerate(ra):
        j = min((m for m in range(len(rb)) if m not in used),
                key=lambda m: abs(rb[m] - t))
        ok(abs(rb[j] - t) < mp.mpf(10) ** (-20) * max(abs(t), 1),
           "%s: routes disagree at rank %d, p=%s: %s vs %s"
           % (sym.name, i + 1, mp.nstr(p, 8), t, rb[j]))
        used.append(j)
    print("  routes A and B agree on the first %d roots at p=%s"
          % (k + 1, mp.nstr(p, 8)))


# ---------------------------------------------------------------- the witnesses

def run_positive_witness(sym, k, N, gaps, hyp_radii, cross_p, tol_targets):
    print("\n%s" % sym.name)
    check_R_closed_form(sym, gaps["Rpts"])
    widened_hypothesis(sym, k, *hyp_radii)
    unique_rank_k_on_positive_axis(sym, k, gaps["jmax"])
    unique_rank_k_on_negative_axis(sym, k, gaps["jmax"], sym.b_finite)
    tp, tm, pp, pm = critical_pair(sym, k)
    radial_rank_at_endpoint(sym, k, tp, pp)
    radial_rank_at_endpoint(sym, k, tm, pm)
    ends_not_equimodular(sym, k, pp, pm, N, tol_targets)
    band_grid(sym, k, pp, pm, N)
    cross_check_routes(sym, cross_p, k, N, gaps["r_disk"])
    return pp, pm


def off_stratum_W1(sym):
    """b = 2 < infinity: the printed hypothesis a = b = infinity fails."""
    big = mp.mpf(10) ** 6
    nC = count_zeros(sym.C, sym.Cp, big)
    ok(nC == 2, "W1: C has %d zeros in a huge disk of radius %s, expected 2"
       % (nC, big))
    # A's zeros are n^2 pi^2, so their count in |t| < r is floor(sqrt(r)/pi) and
    # grows without bound: a = infinity.
    for r in (mp.mpf(40) ** 2, mp.mpf(120) ** 2):
        nA = count_zeros(sym.A, sym.Ap, r)
        pred = int(mp.floor(mp.sqrt(r) / mp.pi))
        ok(nA == pred, "W1: A has %d zeros in |t|<%s, predicted %d"
           % (nA, r, pred))
    print("  off the printed stratum: b = %d is finite while a = infinity "
          "(%d zeros of A already inside |t| < 120^2)." % (nC, nA))


def off_stratum_W2(sym):
    """A has a DOUBLE zero at 9 pi^2: the alpha_i are not distinct."""
    x0 = 9 * PI2
    ok(abs(sym.A(x0)) < mp.mpf(10) ** (-40), "W2: A(9pi^2) != 0")
    ok(abs(sym.Ap(x0)) < mp.mpf(10) ** (-40), "W2: A'(9pi^2) != 0")
    ok(abs(mp.diff(sym.A, x0, 2)) > mp.mpf(10) ** (-6), "W2: A''(9pi^2) = 0")
    n = count_zeros(sym.A, sym.Ap, x0 * (1 + mp.mpf(10) ** (-6)))
    ok(n == 4, "W2: %d zeros of A within 9pi^2, expected 4 (a double one)" % n)
    nA = count_zeros(sym.A, sym.Ap, mp.mpf(60) ** 2)
    nC = count_zeros(sym.C, sym.Cp, mp.mpf(60) ** 2)
    ok(nA >= 15 and nC >= 15, "W2: not bi-infinite in the tested range")
    print("  off the printed stratum: alpha has a repeated member (double zero of "
          "A at 9pi^2), while a = b = infinity holds.")


def off_stratum_W3(sym):
    big = mp.mpf(10) ** 6
    nC = count_zeros(sym.C, sym.Cp, big)
    ok(nC == 4, "W3: C has %d zeros, expected 4" % nC)
    print("  off the printed stratum: b = %d = k+1 is finite." % nC)


def off_stratum_W6(sym):
    """A has a double zero at 4 pi^2, so x_2 = x_3 while x_3 < x_4 holds."""
    x0 = 4 * PI2
    ok(abs(sym.A(x0)) < mp.mpf(10) ** (-40), "W6: A(4pi^2) != 0")
    ok(abs(sym.Ap(x0)) < mp.mpf(10) ** (-40), "W6: A'(4pi^2) != 0")
    n = count_zeros(sym.A, sym.Ap, x0 * (1 + mp.mpf(10) ** (-6)))
    ok(n == 3, "W6: %d zeros of A within 4pi^2, expected 3 (a double one)" % n)
    print("  off the printed stratum: x_2 = x_3 = 4pi^2 sits immediately below "
          "the rank-3 gap (x_3, x_4) = (4pi^2, 9pi^2), while a = b = infinity.")


def sharpness(sym, k, reason, N, ps):
    """(W_k) fails; show p_{k,+} is undefined and Sigma_k reaches 1."""
    print("\n%s" % sym.name)
    print("  failing clause: %s" % reason)
    # No admissible rank-k critical point on the positive half-axis: every gap
    # below the first negative-value gap carries f > 0, and that gap's radial
    # rank is not k.
    hits = []
    for j in range(0, 6):
        lo = mp.mpf(0) if j == 0 else sym.xs[j - 1] if sym.xs else None
        hi = sym.xs[j] if len(sym.xs) > j else None
        if hi is None:
            break
        if hi - lo < mp.mpf(10) ** (-20):
            continue
        mid = (lo + hi) / 2
        if mp.sign(sym.f(mid)) < 0:
            hits.append(j)
    ok(k not in hits,
       "%s: rank %d gap present after all: %s" % (sym.name, k, hits))
    if not sym.xs:
        for z in (mp.mpf("0.01"), mp.mpf(1), mp.mpf(10), mp.mpf(100), mp.mpf(1000)):
            ok(sym.R(z) > 0, "%s: R(%s) = %s is not positive" % (sym.name, z, sym.R(z)))
        print("  R > 0 on the positive axis: f has no positive critical point at all, "
              "so tau_{k,+} and p_{k,+} do not exist.")
    else:
        print("  negative-critical-value gaps on the positive axis (by radial rank): "
              "%s -- rank %d absent, so tau_{k,+} and p_{k,+} do not exist." % (hits, k))
    # And the ranks k, k+1 roots stay equimodular as p -> 1^-.
    for p in ps:
        rs = smallest_roots(sym, p, k + 1, N)
        tk, tk1 = rs[k - 1], rs[k]
        ok(abs(abs(tk1) / abs(tk) - 1) < mp.mpf(10) ** (-25),
           "%s: p=%s not equimodular (ratio-1 = %s)"
           % (sym.name, mp.nstr(p, 10), abs(tk1) / abs(tk) - 1))
        ok(abs(mp.im(tk)) > mp.mpf(10) ** (-15) * abs(tk),
           "%s: p=%s equimodular pair is real" % (sym.name, mp.nstr(p, 10)))
    print("  ranks %d,%d equimodular (nonreal conjugate pair) at p = %s: "
          "Sigma_%d cap (0,1) is not a compact subinterval and eq:sigma-band fails."
          % (k, k + 1, ", ".join(mp.nstr(p, 8) for p in ps), k))


def sharpness_lower(sym, k, reason, N, ps):
    """(W_k) fails on the pole side; show p_{k,-} is undefined and Sigma_k
    reaches 0, the mirror image of `sharpness`."""
    print("\n%s" % sym.name)
    print("  failing clause: %s" % reason)
    for r in (mp.mpf("0.01"), mp.mpf(1), mp.mpf(10), mp.mpf(100), mp.mpf(1000)):
        ok(sym.f(-r) > 0,
           "%s: f(%s) = %s is not positive" % (sym.name, -r, sym.f(-r)))
    print("  f > 0 on the whole negative axis: no critical point there carries a "
          "negative critical value, so tau_{k,-} and p_{k,-} do not exist.")
    for p in ps:
        rs = smallest_roots(sym, p, k + 1, N)
        tk, tk1 = rs[k - 1], rs[k]
        ok(abs(abs(tk1) / abs(tk) - 1) < mp.mpf(10) ** (-25),
           "%s: p=%s not equimodular (ratio-1 = %s)"
           % (sym.name, mp.nstr(p, 10), abs(tk1) / abs(tk) - 1))
        ok(abs(mp.im(tk)) > mp.mpf(10) ** (-15) * abs(tk),
           "%s: p=%s equimodular pair is real" % (sym.name, mp.nstr(p, 10)))
    print("  ranks %d,%d equimodular (nonreal conjugate pair) at p = %s: "
          "Sigma_%d cap (0,1) reaches 0 and eq:sigma-band fails."
          % (k, k + 1, ", ".join(mp.nstr(p, 8) for p in ps), k))


def run_unbounded_gap_witness(sym, k):
    """W8: a = k, so the rank-k gap on the positive axis is unbounded.  Run
    entirely through the argument principle -- no series truncation anywhere,
    because the escaping ranks above k+1 put no bound on the radius needed."""
    print("\n%s" % sym.name)
    check_R_closed_form(sym, (mp.mpf("0.5"), mp.mpf(3), mp.mpf(20), mp.mpf(-5)))
    nA = count_zeros(sym.A, sym.Ap, mp.mpf(10) ** 4)
    ok(nA == 1, "W8: A has %d zeros, expected exactly 1 = k" % nA)
    print("  off the printed stratum: a = %d = k, so there is no x_{k+1} at all "
          "and the printed statement's interval (x_k, x_{k+1}) is undefined." % nA)
    # The only negative-value gap on the positive axis is the unbounded one, of
    # radial rank k = 1: f > 0 on (0, x_1) and f < 0 on (x_1, infinity).
    ok(sym.f(sym.xs[0] / 2) > 0, "W8: f not positive on (0, x_1)")
    for t in (mp.mpf("1.5"), mp.mpf(5), mp.mpf(50), mp.mpf(500)):
        ok(sym.f(t) < 0, "W8: f(%s) = %s not negative" % (t, sym.f(t)))
    tp = bisect_R(sym, sym.xs[0], mp.mpf(10) ** 6)
    tm = bisect_R(sym, -sym.ys[1], -sym.ys[0])
    ok(sym.f(tp) < 0 and sym.f(tm) < 0, "W8: a critical value is not negative")
    ok(sym.f2(tp) > 0 and sym.f2(tm) < 0, "W8: wrong second-derivative signs")
    pp, pm = 1 / (1 - sym.f(tp)), 1 / (1 - sym.f(tm))
    ok(0 < pm < pp < 1, "W8: ordering 0 < %s < %s < 1 fails" % (pm, pp))
    print("  tau_{k,+} = %s in the unbounded gap, tau_{k,-} = %s"
          % (mp.nstr(tp, 12), mp.nstr(tm, 12)))
    print("  p_{k,-}   = %s,  p_{k,+}   = %s" % (mp.nstr(pm, 12), mp.nstr(pp, 12)))
    radial_rank_at_endpoint(sym, k, tp, pp)
    radial_rank_at_endpoint(sym, k, tm, pm)
    # Inside the band the pair is a nonreal conjugate pair; outside it is real.
    for p, expect in ((pm + (pp - pm) / 4, True), ((pm + pp) / 2, True),
                      (pm / 2, False), ((1 + pp) / 2, False)):
        rs = pair_by_route_B(sym, p, k)
        tk, tk1 = rs[k - 1], rs[k]
        if expect:
            ok(abs(abs(tk1) / abs(tk) - 1) < mp.mpf(10) ** (-20),
               "%s: p=%s inside band but moduli differ" % (sym.name, mp.nstr(p, 8)))
            ok(abs(tk1 - mp.conj(tk)) < mp.mpf(10) ** (-20) * abs(tk),
               "%s: p=%s inside band but pair not conjugate" % (sym.name, mp.nstr(p, 8)))
        else:
            ok(abs(tk1) > abs(tk) * (1 + mp.mpf(10) ** (-10)),
               "%s: p=%s outside band but moduli agree" % (sym.name, mp.nstr(p, 8)))
            ok(abs(mp.im(tk)) < mp.mpf(10) ** (-15) * abs(tk),
               "%s: p=%s outside band but t_k not real" % (sym.name, mp.nstr(p, 8)))
    print("  eq:sigma-band holds at the four tested parameters: conjugate pair "
          "inside, real and separated on both sides")
    # p -> 1^-: t_k -> x_k while t_{k+1} escapes, so the moduli separate even
    # though A has only k zeros.
    prev = None
    for e in (2, 3, 4):
        p = 1 - mp.mpf(10) ** (-e)
        n = count_zeros(lambda t: sym.H(p, t), lambda t: sym.Hp(p, t), mp.mpf(5))
        ok(n == k, "%s: %d roots inside |t|<5 at p=1-1e-%d, expected %d"
           % (sym.name, n, e, k))
        t1 = roots_in_disk(sym, p, mp.mpf(5))[0]
        err = abs(t1 - sym.xs[0])
        if prev is not None:
            ok(err < prev, "%s: t_k not converging to x_k" % sym.name)
        prev = err
    ok(prev < mp.mpf("1e-3"), "%s: t_k -> x_k fails (err %s)" % (sym.name, prev))
    print("  p -> 1^-: exactly k roots stay in |t| < 5 and t_k -> x_k "
          "(final error %s); rank k+1 escapes, so the ends are not equimodular"
          % mp.nstr(prev, 6))


# ---------------------------------------------------- the rational witnesses

def exact_level_roots(sym, p):
    """All roots of H_p, exactly: for a rational symbol H_p is a polynomial and
    its coefficient list is finite, so there is no truncation and no tail."""
    a, c = sym.Aco, sym.Cco
    n = max(len(a), len(c))
    co = [(1 - p) * (c[i] if i < len(c) else mp.mpf(0))
          + p * (a[i] if i < len(a) else mp.mpf(0)) for i in range(n)]
    while len(co) > 1 and abs(co[-1]) < mp.mpf(10) ** (-40):
        co.pop()
    if len(co) == 1:
        return []
    rs = mp.polyroots(list(reversed(co)), maxsteps=400, extraprec=400)
    for t in rs:
        scale = max(abs(sym.A(t)), abs(sym.C(t)), mp.mpf(1))
        ok(abs(sym.H(p, t)) / scale < mp.mpf(10) ** (-25),
           "%s: residual %s at p=%s" % (sym.name, abs(sym.H(p, t)) / scale,
                                        mp.nstr(p, 8)))
    return sorted(rs, key=lambda t: abs(t))


def level_degree(sym, p):
    a, c = sym.Aco, sym.Cco
    n = max(len(a), len(c))
    co = [(1 - p) * (c[i] if i < len(c) else mp.mpf(0))
          + p * (a[i] if i < len(a) else mp.mpf(0)) for i in range(n)]
    d = len(co) - 1
    while d > 0 and abs(co[d]) < mp.mpf(10) ** (-40):
        d -= 1
    return d


def r_at_infinity(sym):
    """For gamma = 0 and finite families, R(z) -> b - a as z -> +infty and as
    z -> -infty.  This is what decides the terminal branch: R increases on the
    tail beyond the last zero, so it has a zero there exactly when b > a."""
    aa, bb = sym.a_finite, sym.b_finite
    for z in (mp.mpf(10) ** 6, mp.mpf(10) ** 8):
        ok(abs(sym.R(z) - (bb - aa)) < mp.mpf(10) ** (-4),
           "%s: R(%s) = %s, expected b - a = %d" % (sym.name, z, sym.R(z), bb - aa))
        ok(abs(sym.R(-z) - (bb - aa)) < mp.mpf(10) ** (-4),
           "%s: R(%s) = %s, expected b - a = %d" % (sym.name, -z, sym.R(-z), bb - aa))
    print("  R(+-infinity) = b - a = %d, which is what decides the terminal branch"
          % (bb - aa))


def run_rational_witness(sym, k, gap_plus, gap_minus, npts=9):
    """A RATIONAL symbol (gamma = 0, a and b finite) satisfying the rank-k gaps.
    Nonrationality is printed as a hypothesis of lem:no-escape and
    lem:real-switching; prop:app-L1-rational supplies the same inputs here.
    Everything is exact: H_p is a polynomial."""
    print("\n%s" % sym.name)
    aa, bb = sym.a_finite, sym.b_finite
    Rmax = max(aa, bb)
    print("  rational: gamma = 0, a = %d, b = %d, R = %d" % (aa, bb, Rmax))
    check_R_closed_form(sym, (mp.mpf("0.25"), mp.mpf(2), mp.mpf(7), mp.mpf("-0.25")))
    r_at_infinity(sym)
    # The degree of H_p on (0,1): prop:app-L1-rational says the drop set meets
    # (0,1) only when a = b = R with R odd.
    degs = set()
    for i in range(1, 40):
        degs.add(level_degree(sym, mp.mpf(i) / 40))
    if aa == bb and Rmax % 2 == 1:
        ok(degs <= {Rmax, Rmax - 1}, "%s: degrees %s off the drop pattern"
           % (sym.name, sorted(degs)))
    else:
        ok(degs == {Rmax}, "%s: degree is %s on (0,1), expected %d"
           % (sym.name, sorted(degs), Rmax))
    ok(Rmax >= k + 1, "%s: R = %d < k+1, rank k+1 does not exist"
       % (sym.name, Rmax))
    print("  deg H_p = %s throughout (0,1), so ranks k and k+1 both exist"
          % sorted(degs))
    # the rank-k critical points
    tp = bisect_R(sym, *gap_plus)
    tm = bisect_R(sym, *gap_minus)
    ok(sym.f(tp) < 0 and sym.f(tm) < 0, "%s: a critical value is not negative"
       % sym.name)
    ok(sym.f2(tp) > 0 and sym.f2(tm) < 0, "%s: wrong second-derivative signs"
       % sym.name)
    pp, pm = 1 / (1 - sym.f(tp)), 1 / (1 - sym.f(tm))
    ok(0 < pm < pp < 1, "%s: ordering 0 < %s < %s < 1 fails" % (sym.name, pm, pp))
    print("  tau_{k,+} = %s,  tau_{k,-} = %s" % (mp.nstr(tp, 12), mp.nstr(tm, 12)))
    print("  p_{k,-}   = %s,  p_{k,+}   = %s" % (mp.nstr(pm, 12), mp.nstr(pp, 12)))
    # lem:radial-rank at the two endpoints, by an exact root count
    for tau, ps in ((tp, pp), (tm, pm)):
        rs = exact_level_roots(sym, ps)
        inner = sum(1 for t in rs if abs(t) < abs(tau) * (1 - mp.mpf(10) ** (-8)))
        onc = sum(1 for t in rs if abs(abs(t) - abs(tau))
                  < mp.mpf(10) ** (-8) * abs(tau))
        ok(inner == k - 1, "%s: %d roots inside |tau|, expected %d"
           % (sym.name, inner, k - 1))
        ok(onc == 2, "%s: %d roots on |tau|, expected the double one"
           % (sym.name, onc))
    print("  radial ranks k, k+1 confirmed at both endpoints by an exact count")
    # eq:sigma-band on a grid
    width = pp - pm
    collar = width / 200
    ins = out = 0
    for i in range(npts):
        for q, expect in (
                (pm + collar + (width - 2 * collar) * mp.mpf(i) / (npts - 1), True),
                (pm * mp.mpf(i + 1) / (npts + 1), False),
                (pp + (1 - pp) * mp.mpf(i + 1) / (npts + 1), False)):
            rs = exact_level_roots(sym, q)
            ok(len(rs) >= k + 1, "%s: only %d level roots at p=%s"
               % (sym.name, len(rs), mp.nstr(q, 8)))
            tk, tk1 = rs[k - 1], rs[k]
            ratio = abs(tk1) / abs(tk) - 1
            if expect:
                ok(abs(ratio) < mp.mpf(10) ** (-25),
                   "%s: p=%s inside band but |t_{k+1}|/|t_k|-1 = %s"
                   % (sym.name, mp.nstr(q, 10), ratio))
                ok(abs(tk1 - mp.conj(tk)) < mp.mpf(10) ** (-25) * abs(tk),
                   "%s: p=%s inside band but pair not conjugate"
                   % (sym.name, mp.nstr(q, 10)))
                ins += 1
            else:
                ok(ratio > mp.mpf(10) ** (-12),
                   "%s: p=%s outside band but moduli agree" % (sym.name, mp.nstr(q, 10)))
                ok(abs(mp.im(tk)) < mp.mpf(10) ** (-20) * max(abs(tk), 1),
                   "%s: p=%s outside band but t_k not real" % (sym.name, mp.nstr(q, 10)))
                out += 1
            if len(rs) > k + 1:
                ok(abs(rs[k + 1]) > abs(tk1) * (1 + mp.mpf(10) ** (-12)),
                   "%s: p=%s rank k+1 not separated from k+2"
                   % (sym.name, mp.nstr(q, 10)))
    print("  eq:sigma-band verified: %d interior points equimodular with a "
          "conjugate pair, %d exterior points real and separated" % (ins, out))
    # the two ends of (0,1)
    for e in (2, 4, 6):
        q = 1 - (1 - pp) * mp.mpf(10) ** (-e)
        rs = exact_level_roots(sym, q)
        ok(abs(rs[k]) > abs(rs[k - 1]) * (1 + mp.mpf(10) ** (-6)),
           "%s: ranks k,k+1 not separated near p=1" % sym.name)
        q = pm * mp.mpf(10) ** (-e)
        rs = exact_level_roots(sym, q)
        ok(abs(rs[k]) > abs(rs[k - 1]) * (1 + mp.mpf(10) ** (-6)),
           "%s: ranks k,k+1 not separated near p=0" % sym.name)
    print("  neither end of (0,1) is equimodular, over three decades at each end")
    return pm, pp


def rational_terminal_sharpness():
    """The second disjunct of the endpoint condition, refuted where it fails.
    With a = k, gamma = 0 and b <= a, deg H_p = max(a,b) = k on all of (0,1), so
    there is no (k+1)-st level root and ranks k, k+1 do not both exist: the
    conclusion of thm:principal-pair is not merely unproved, it is unstatable.
    This is the exact content of the clause "gamma > 0 or b > a"."""
    print("\nSharpness of the terminal branch (a = k with gamma = 0)")
    for name, xs, ys, k in (("a=b=1, k=1", [1], [1], 1),
                            ("a=1, b=0, k=1", [1], [], 1),
                            ("a=3, b=2, k=3", [1, 2, 4], [1, 3], 3)):
        sym = make_rational("  " + name, xs, ys, k)
        aa, bb = sym.a_finite, sym.b_finite
        ok(aa == k and bb <= aa, "%s: not the case under test" % name)
        for i in range(1, 20):
            d = level_degree(sym, mp.mpf(i) / 20)
            # at most max(a,b) = a = k, and one degree lower still at the
            # balanced terminal drop point of prop:app-L1-rational
            ok(d <= k, "%s: deg H_p = %d at p = %s, expected at most k = %d"
               % (name, d, mp.nstr(mp.mpf(i) / 20, 4), k))
        # and R has no zero in the terminal tail, since R -> b - a <= 0 there
        ok(sym.R(mp.mpf(10) ** 6) <= 0,
           "%s: R(+infinity) = %s is positive" % (name, sym.R(mp.mpf(10) ** 6)))
        for z in (xs[-1] * mp.mpf("1.001"), xs[-1] * 2, xs[-1] * 100,
                  xs[-1] * mp.mpf(10) ** 5):
            ok(sym.R(z) < 0, "%s: R(%s) = %s is not negative in the tail"
               % (name, z, sym.R(z)))
        print("    %s: deg H_p <= max(a,b) = %d <= k on (0,1), so rank k+1 is "
              "absent, and R < 0 on the terminal tail, so tau_{k,+} does not exist"
              % (name, max(aa, bb)))


def main():
    W1 = make_W1()
    print("\n%s" % W1.name)
    off_stratum_W1(W1)
    run_positive_witness(
        W1, 1, N=54,
        gaps={"jmax": 6, "r_disk": mp.mpf(45), "Rpts": (mp.mpf("0.5"), mp.mpf(5),
                                                        mp.mpf(20), mp.mpf("-0.5"))},
        hyp_radii=(mp.mpf(20), mp.mpf(45), mp.mpf("1.5"), mp.mpf("2.5")),
        cross_p=mp.mpf("0.5"), tol_targets=mp.mpf(10) ** (-3))

    W2 = make_W2()
    print("\n%s" % W2.name)
    off_stratum_W2(W2)
    run_positive_witness(
        W2, 1, N=54,
        gaps={"jmax": 4, "r_disk": mp.mpf(45), "Rpts": (mp.mpf("0.5"), mp.mpf(5),
                                                        mp.mpf(20), mp.mpf("-5"))},
        hyp_radii=(mp.mpf(20), mp.mpf(45), mp.mpf(20), mp.mpf(45)),
        cross_p=mp.mpf("0.5"), tol_targets=mp.mpf(10) ** (-3))

    W3 = make_W3()
    print("\n%s" % W3.name)
    off_stratum_W3(W3)
    run_positive_witness(
        W3, 3, N=84,
        gaps={"jmax": 6, "r_disk": mp.mpf(165), "Rpts": (mp.mpf("0.5"), mp.mpf(5),
                                                         mp.mpf(50), mp.mpf("-0.5"))},
        hyp_radii=(mp.mpf(120), mp.mpf(165), mp.mpf("3.5"), mp.mpf("4.5")),
        cross_p=mp.mpf("0.5"), tol_targets=mp.mpf(10) ** (-3))

    W6 = make_W6()
    print("\n%s" % W6.name)
    off_stratum_W6(W6)
    run_positive_witness(
        W6, 3, N=84,
        gaps={"jmax": 6, "r_disk": mp.mpf(200), "Rpts": (mp.mpf("0.5"), mp.mpf(5),
                                                         mp.mpf(50), mp.mpf("-5"))},
        hyp_radii=(mp.mpf(60), mp.mpf(160), mp.mpf(120), mp.mpf(170)),
        cross_p=mp.mpf("0.5"), tol_targets=mp.mpf(10) ** (-3))

    sharpness(make_W4(), 1, "a = 0 < k+1 = 2", N=60,
              ps=(mp.mpf("0.9"), mp.mpf("0.99"), mp.mpf("0.999")))
    sharpness(make_W5(), 1, "x_1 = x_2 = pi^2, so x_k < x_{k+1} fails",
              N=54,
              ps=(mp.mpf("0.9"), mp.mpf("0.99"), mp.mpf("0.9999")))

    sharpness_lower(make_W7(), 1, "b = 0 < k+1 = 2", N=54,
                    ps=(mp.mpf("0.1"), mp.mpf("0.01"), mp.mpf("0.002")))

    run_unbounded_gap_witness(make_W8(), 1)

    # ---- rational witnesses: the substance of dropping nonrationality
    R1 = make_rational("R1  rational, a=2, b=4, k=1 (both rank gaps present)",
                       [1, 3], [mp.mpf("0.5"), mp.mpf("1.5"), mp.mpf("2.5"), 4], 1)
    run_rational_witness(R1, 1, (mp.mpf(1), mp.mpf(3)),
                         (-mp.mpf("1.5"), -mp.mpf("0.5")))

    R2 = make_rational("R2  rational, a=b=2=k+1, k=1 (R = k+1 exactly, no rank k+2)",
                       [1, 3], [mp.mpf("0.5"), mp.mpf("1.5")], 1)
    run_rational_witness(R2, 1, (mp.mpf(1), mp.mpf(3)),
                         (-mp.mpf("1.5"), -mp.mpf("0.5")))

    R3 = make_rational("R3  rational, a=1=k, b=3, k=1 (the terminal branch)",
                       [1], [mp.mpf("0.5"), mp.mpf("1.5"), mp.mpf("2.5")], 1)
    run_rational_witness(R3, 1, (mp.mpf(1), mp.mpf(10) ** 6),
                         (-mp.mpf("1.5"), -mp.mpf("0.5")))

    rational_terminal_sharpness()

    print("\nALL PASS -- %d assertions" % CHECKS[0])


if __name__ == "__main__":
    main()
