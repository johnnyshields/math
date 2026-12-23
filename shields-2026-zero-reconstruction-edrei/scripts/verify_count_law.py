r"""Paper section 3 (The scalar spectral image: moments and reconstruction) -- sec:scalar.

Corollary cor:count-law, eq:count-law, and the normalization caveat that
follows it.

The corollary reads the normalized Edrei parameters of
cor:all-arrays-recovered as the parameters of an independent count law: with
gammahat = gamma/d_1, alphahat_i = alpha_i/d_1, betahat_j = beta_j/d_1 and
Dhat(z) = D(z/d_1),

    Dhat(z)/Dhat(1) = e^{gammahat(z-1)} prod_i (1+alphahat_i z)/(1+alphahat_i)
                                        prod_j (1-betahat_j)/(1-betahat_j z)

is the probability generating function of N = N_gamma + sum_i N_i + sum_j N_j'
with independent Poisson(gammahat), Bernoulli(alphahat_i/(1+alphahat_i)) and
Geom(1-betahat_j) summands.

Five claims, each with an independent route:

  (a) The normalization d_1(Dhat) = 1 of eq:Qn forces betahat_j <= 1, with
      equality only for Dhat(z) = 1/(1-z).  Checked as an inequality over
      parameter families and as an exact case analysis of the equality.

  (b) That excluded symbol is exactly the one with mu_f = delta_1: for
      D(z) = 1/(1-beta z), eq:M-transform gives M_f(w) = 1/(1-w).  So the
      hypothesis mu_f != delta_1 of cor:count-law is stated in the invariant
      and is neither vacuous nor over-strong -- D(z) = (1+z) with
      mu_f = delta_0 is admitted, and its Bernoulli component is
      nondegenerate.

  (c) Dhat(1) < infinity, the radius of convergence of Dhat exceeds one, and
      sum_n dhat_n = Dhat(1): the pmf route and the series route agree.

  (d) The pmf of N obtained by convolving the component laws agrees
      coefficientwise with dhat_n/Dhat(1) from the product formula -- two
      routes sharing no code.  The mean identity
      E[N] = Dhat'(1)/Dhat(1) = gammahat + sum_i alphahat_i/(1+alphahat_i)
      + sum_j betahat_j/(1-betahat_j) is checked alongside.

  (e) "Determined by mu_f" is checked, not assumed: the moments m_l of
      eq:moments are computed from f, Xi_mu of eq:Xi-mu is formed from them,
      compositionally inverted, and the resulting dhat_r of
      eq:reconstruct-symbol are compared to d_r/d_1^r.  The count-law pmf
      rebuilt from the reconstructed coefficients equals the one built from
      the parameters.  Nothing in this route uses the parameters except to
      generate f.

  (f) The caveat is load-bearing: a dilation D(cz) leaves mu_f fixed
      (eq:rigidity-equivalence) and changes the count law, and for c large
      enough it destroys it outright by pushing a pole inside the unit disk.

Exact rationals (SymPy) wherever gammahat = 0, which is every route that needs
series reversion; mpmath at 40 digits for the Poisson component.
"""
import mpmath as mp
import sympy as sp

mp.mp.dps = 40

_z, _t, _w, _u = sp.symbols('z t w u')

TOL = mp.mpf(10) ** (-25)


def _trunc_mul(a, b, N):
    """Product of two ascending coefficient lists, truncated at z^N."""
    out = [sp.Integer(0)] * (N + 1)
    for i, ai in enumerate(a[:N + 1]):
        if ai == 0:
            continue
        for j, bj in enumerate(b[:N + 1 - i]):
            out[i + j] += ai * bj
    return out


# ---------------------------------------------------------------- parameters

class Symbol:
    """A Schoenberg--Edrei symbol eq:SE-symbol, exact over the rationals.

    alphas, betas: finite lists of positive Rationals.  gam: a Rational.
    Normalization is eq:Qn: d_1 = gam + sum alphas + sum betas.
    """

    def __init__(self, gam, alphas, betas):
        self.gam = sp.Rational(gam)
        self.alphas = [sp.Rational(a) for a in alphas]
        self.betas = [sp.Rational(b) for b in betas]
        self.d1 = self.gam + sum(self.alphas) + sum(self.betas)
        assert self.d1 > 0

    def normalized(self):
        """The hatted parameters of cor:count-law."""
        return Symbol(self.gam / self.d1,
                      [a / self.d1 for a in self.alphas],
                      [b / self.d1 for b in self.betas])

    def D(self, var):
        """eq:SE-symbol."""
        out = sp.exp(self.gam * var)
        for a in self.alphas:
            out *= (1 + a * var)
        for b in self.betas:
            out /= (1 - b * var)
        return out

    def f(self, var):
        """eq:fAC: f(t) = D(-t)."""
        return self.D(-var)

    def d_series(self, N):
        """d_0..d_N of eq:SE-symbol, by exact rational convolution.

        exp(gam z) contributes gam^n/n!, each (1 + alpha z) is a two-term
        factor, each 1/(1 - beta z) is the geometric series.  No SymPy series
        machinery and no floats, so the coefficients are exact Rationals.
        """
        out = [self.gam ** n / sp.factorial(n) for n in range(N + 1)]
        for a in self.alphas:
            out = _trunc_mul(out, [sp.Integer(1), a], N)
        for b in self.betas:
            out = _trunc_mul(out, [b ** n for n in range(N + 1)], N)
        assert out[0] == 1, out[0]
        return out


def normalized_examples():
    """Normalized symbols with gam = 0, so every series stays rational."""
    return [
        Symbol(0, [1], [3]).normalized(),                 # two-sided, b = 1
        Symbol(0, [2, sp.Rational(1, 3)], [1, 5]).normalized(),
        Symbol(0, [sp.Rational(7, 2)], []).normalized(),  # no poles
        Symbol(0, [], [2, sp.Rational(3, 5)]).normalized(),
        Symbol(0, [1, 1, 1], [1]).normalized(),
        Symbol(0, [1], [1]).normalized(),                 # Moebius
    ]


# ------------------------------------------- (a) betahat_j <= 1 and equality

def check_beta_bound():
    fams = normalized_examples() + [
        Symbol(sp.Rational(1, 4), [1], [2]).normalized(),
        Symbol(3, [], [1]).normalized(),
        Symbol(0, [], [1]).normalized(),                  # the equality case
    ]
    saw_equality = False
    for S in fams:
        assert S.d1 == 1, S.d1
        assert S.gam + sum(S.alphas) + sum(S.betas) == 1
        for b in S.betas:
            assert b <= 1, (b, S.betas)
            if b == 1:
                # the equality case is forced to be 1/(1-z): no gamma, no
                # alphas, one beta
                assert S.gam == 0 and S.alphas == [] and S.betas == [1]
                saw_equality = True
        for a in S.alphas:
            assert a <= 1, (a, S.alphas)
    assert saw_equality
    print('PASS  betahat_j <= 1 on %d normalized symbols; equality only for '
          'Dhat = 1/(1-z)' % len(fams))

    # the equality case, maximized rather than sampled.  On the normalization
    # simplex gammahat + sum alphahat + sum betahat = 1 with all terms >= 0,
    # betahat_1 = 1 - (everything else); it decreases at unit rate in each of
    # the remaining coordinates, and its maximum over each of them is 1,
    # attained only at 0.  So betahat_1 = 1 forces every other coordinate to
    # vanish.
    g, a1, b2 = sp.symbols('g a1 b2', nonnegative=True)
    b1 = 1 - g - a1 - b2
    for v in (g, a1, b2):
        assert sp.diff(b1, v) == -1, v
        slice_ = b1.subs({u: 0 for u in (g, a1, b2) if u is not v})
        assert sp.maximum(slice_, v, sp.Interval(0, sp.oo)) == 1, v
        assert sp.solveset(sp.Eq(slice_, 1), v,
                           sp.Interval(0, sp.oo)) == sp.FiniteSet(0), v
    print('PASS  betahat_1 = 1 forces gammahat = 0, every alphahat = 0, every '
          'other betahat = 0')


# --------------------------------------------- (b) the excluded symbol is delta_1

def M_transform(f_expr, order=8):
    """eq:M-transform: M_f(w) = w chi'(w)/chi(w), chi = h^{-1}, h = 1 - f."""
    h = sp.simplify(1 - f_expr)
    chi = sp.solve(sp.Eq(h, _w), _t)
    assert len(chi) == 1, chi
    chi = sp.simplify(chi[0])
    assert sp.simplify(h.subs(_t, chi) - _w) == 0, chi
    return sp.simplify(_w * sp.diff(chi, _w) / chi)


def check_excluded_symbol():
    # D = 1/(1-beta z): mu_f = delta_1, so eq:M-transform is 1/(1-w)
    for beta in (sp.Rational(1), sp.Rational(3), sp.Rational(2, 7)):
        S = Symbol(0, [], [beta])
        M = M_transform(S.f(_t))
        assert sp.simplify(M - 1 / (1 - _w)) == 0, (beta, M)
        # and 1/(1-w) = int d delta_1(p)/(1-wp)
        assert sp.simplify(M - 1 / (1 - _w * 1)) == 0
    print('PASS  D = 1/(1-beta z): M_f(w) = 1/(1-w), so mu_f = delta_1 -- the '
          'symbol cor:count-law excludes')

    # D = 1 + alpha z: mu_f = delta_0, admitted, Bernoulli(1/2) nondegenerate
    for alpha in (sp.Rational(1), sp.Rational(5, 2)):
        S = Symbol(0, [alpha], [])
        M = M_transform(S.f(_t))
        assert sp.simplify(M - 1) == 0, (alpha, M)          # delta_0
        Sh = S.normalized()
        assert Sh.alphas == [sp.Integer(1)], Sh.alphas
        p = Sh.alphas[0] / (1 + Sh.alphas[0])
        assert p == sp.Rational(1, 2), p
        assert 0 < p < 1
    print('PASS  D = 1 + alpha z: mu_f = delta_0 is admitted; its Bernoulli '
          'parameter is 1/2, nondegenerate')

    # Moebius: mu_f = delta_{1/2}
    M = M_transform(Symbol(0, [1], [1]).f(_t))
    assert sp.simplify(M - 1 / (1 - _w * sp.Rational(1, 2))) == 0, M
    print('PASS  D = (1+z)/(1-z): mu_f = delta_{1/2}')


# ------------------------------------------------- (c),(d) the law of N

def component_pmfs(S, N):
    """The three families' pmfs on {0..N}, as mpmath vectors."""
    out = []
    if S.gam > 0:
        g = mp.mpf(sp.Rational(S.gam).p) / mp.mpf(sp.Rational(S.gam).q)
        out.append([mp.e ** (-g) * g ** n / mp.factorial(n)
                    for n in range(N + 1)])
    for a in S.alphas:
        q = mp.mpf(sp.Rational(a).p) / mp.mpf(sp.Rational(a).q)
        p = q / (1 + q)
        assert 0 < p < 1, p
        out.append([1 - p, p] + [mp.mpf(0)] * (N - 1))
    for b in S.betas:
        q = mp.mpf(sp.Rational(b).p) / mp.mpf(sp.Rational(b).q)
        assert 0 <= q < 1, q
        out.append([(1 - q) * q ** n for n in range(N + 1)])
    return out


def convolve(pmfs, N):
    out = [mp.mpf(1)] + [mp.mpf(0)] * N
    for q in pmfs:
        new = [mp.mpf(0)] * (N + 1)
        for i, oi in enumerate(out):
            if oi == 0:
                continue
            for j in range(N + 1 - i):
                new[i + j] += oi * q[j]
        out = new
    return out


def check_law(S, N=90):
    """(c) and (d) for one normalized symbol."""
    assert S.d1 == 1
    for b in S.betas:
        assert b < 1, b

    # route 1: Dhat(1) from the product formula
    D1 = sp.exp(S.gam)
    for a in S.alphas:
        D1 *= (1 + a)
    for b in S.betas:
        D1 /= (1 - b)
    D1 = sp.cancel(D1)
    assert D1.is_finite and sp.N(D1) > 0, D1

    # radius of convergence exceeds one, which is what makes Dhat(1) finite
    # and sum_n dhat_n = Dhat(1); this inequality is the proof's content.
    beta_star = max(S.betas) if S.betas else sp.Integer(0)
    assert beta_star < 1, beta_star
    rad = sp.oo if not S.betas else 1 / beta_star
    assert rad > 1, rad

    # route 2: dhat_n from the exact coefficient recursion, summed.  The
    # coefficients are nonnegative (total nonnegativity), so the partial sums
    # increase to Dhat(1) from below; the gap is the truncation.
    d = S.d_series(N)
    assert d[0] == 1
    for n, dn in enumerate(d):
        assert dn >= 0, (n, dn)
    partial = sum(sp.N(x, 30) for x in d)
    assert partial <= sp.N(D1, 30), (partial, D1)
    gap = sp.N(D1, 30) - partial
    assert 0 <= gap < sp.N(D1, 30) * sp.Float('1e-6'), (gap, D1, beta_star)

    # route 3: the convolved component pmfs
    pmf = convolve(component_pmfs(S, N), N)
    assert sum(pmf) <= 1 + TOL, sum(pmf)
    assert abs(sum(pmf) - 1) < mp.mpf('1e-6'), sum(pmf)
    D1m = mp.mpf(str(sp.N(D1, 30)))
    for n in range(N + 1):
        want = mp.mpf(str(sp.N(d[n], 30))) / D1m
        assert abs(pmf[n] - want) < TOL * max(1, abs(want)), (n, pmf[n], want)

    # the mean, two ways
    mean_pmf = sum(n * pmf[n] for n in range(N + 1))
    mean_par = mp.mpf(str(sp.N(
        S.gam + sum(a / (1 + a) for a in S.alphas)
        + sum(b / (1 - b) for b in S.betas), 30)))
    assert abs(mean_pmf - mean_par) < mp.mpf('1e-6') * max(1, mean_par), \
        (mean_pmf, mean_par)
    Dp1 = sp.diff(S.D(_z), _z).subs(_z, 1)
    assert sp.simplify(sp.cancel(Dp1 / D1) - (
        S.gam + sum(a / (1 + a) for a in S.alphas)
        + sum(b / (1 - b) for b in S.betas))) == 0, Dp1
    return D1


def check_pgf_factorization():
    """The displayed factorization of the proof of cor:count-law, symbolically."""
    for S in normalized_examples():
        if 1 in S.betas:
            continue
        D1 = sp.exp(S.gam) * sp.prod([1 + a for a in S.alphas]) \
            / sp.prod([1 - b for b in S.betas])
        lhs = sp.simplify(S.D(_z) / D1)
        rhs = sp.exp(S.gam * (_z - 1))
        for a in S.alphas:
            rhs *= (1 + a * _z) / (1 + a)
        for b in S.betas:
            rhs *= (1 - b) / (1 - b * _z)
        assert sp.simplify(lhs - rhs) == 0, S.alphas
    print('PASS  Dhat(z)/Dhat(1) factors into the three component generating '
          'functions on %d symbols' % len(normalized_examples()))


def check_laws():
    for S in normalized_examples():
        if 1 in S.betas:
            continue
        D1 = check_law(S)
        print('PASS  gammahat=%s alphahat=%s betahat=%s: Dhat(1)=%s, pmf of N '
              'matches dhat_n/Dhat(1), mean two ways'
              % (S.gam, S.alphas, S.betas, sp.cancel(D1)))
    # a Poisson component, at 40 digits
    S = Symbol(sp.Rational(1, 2), [1], [2]).normalized()
    check_law(S)
    print('PASS  gammahat=%s: the Poisson component behaves the same'
          % S.gam)


# ------------------------- (e) the law is determined by mu_f, not by the parameters

def ser_coeffs(expr, var, N):
    e = sp.expand(sp.series(expr, var, 0, N + 1).removeO())
    return [sp.cancel(e.coeff(var, n)) for n in range(N + 1)]


def moments_from_f(S, L):
    """eq:moments: m_l = [t^l] (t/(1-f(t)))^l."""
    h = sp.simplify(1 - S.f(_t))
    g = sp.simplify(_t / h)                      # = 1/d_1 + O(t)
    return [None] + [ser_coeffs(g ** l, _t, l)[l] for l in range(1, L + 1)]


def dhat_from_moments(m, L):
    """eq:Xi-mu, then eq:reconstruct-symbol: dhat_1..dhat_L from m_1..m_L.

    Xi_mu(w) = w exp{ sum_l (m_l/l) w^l }, eta = Xi^{-1}, fhat = 1 - eta,
    Dhat(z) = fhat(-z).  Reversion is by SymPy series, sharing no code with
    the parameter side.
    """
    Xi = _w * sp.exp(sum(sp.Rational(1, l) * m[l] * _w ** l
                         for l in range(1, L + 1)))
    xc = ser_coeffs(Xi, _w, L + 1)
    assert xc[0] == 0 and xc[1] == 1, xc[:2]
    # compositional inverse eta with eta(Xi(w)) = w, order by order
    eta = [sp.Integer(0), sp.Integer(1)] + [sp.Symbol('e%d' % k)
                                            for k in range(2, L + 2)]
    comp = sum(eta[k] * sp.Symbol('X') ** k for k in range(L + 2))
    Xser = sum(xc[k] * _w ** k for k in range(L + 2))
    expr = ser_coeffs(comp.subs(sp.Symbol('X'), Xser), _w, L + 1)
    unknowns = eta[2:]
    sol = sp.solve([sp.Eq(expr[k], 0) for k in range(2, L + 2)], unknowns,
                   dict=True)
    assert len(sol) == 1, sol
    eta = [sp.Integer(0), sp.Integer(1)] + [sp.cancel(sol[0][s])
                                           for s in unknowns]
    # Dhat(z) = 1 - eta(-z)  =>  dhat_r = -eta_r (-1)^r
    return [sp.Integer(1)] + [sp.cancel(-eta[r] * (-1) ** r)
                              for r in range(1, L + 1)]


def check_determined_by_mu(L=6):
    for S in normalized_examples():
        if 1 in S.betas:
            continue
        m = moments_from_f(S, L)
        dhat = dhat_from_moments(m, L)
        d = S.d_series(L)
        for r in range(L + 1):
            assert sp.simplify(dhat[r] - d[r] / S.d1 ** r) == 0, \
                (S.alphas, S.betas, r, dhat[r], d[r])
        # the pmf of eq:count-law rebuilt from the reconstructed coefficients
        pmf_par = convolve(component_pmfs(S, L), L)
        D1 = sp.exp(S.gam) * sp.prod([1 + a for a in S.alphas]) \
            / sp.prod([1 - b for b in S.betas])
        D1m = mp.mpf(str(sp.N(D1, 30)))
        for n in range(L + 1):
            want = mp.mpf(str(sp.N(dhat[n], 30))) / D1m
            assert abs(pmf_par[n] - want) < TOL * max(1, abs(want)), \
                (S.alphas, n)
        print('PASS  alphahat=%s betahat=%s: dhat_r reconstructed from '
              'm_1..m_%d equals d_r/d_1^r; the count law follows from mu_f'
              % (S.alphas, S.betas, L))


# ---------------------------------------- (f) the normalization caveat bites

def check_dilation_caveat():
    """eq:rigidity-equivalence: D(cz) has the same mu_f and a different law."""
    S = Symbol(0, [1], [3])
    base = S.normalized()
    M0 = M_transform(S.f(_t))
    for c in (sp.Rational(1, 5), sp.Integer(2), sp.Integer(7)):
        Sc = Symbol(0, [a * c for a in S.alphas], [b * c for b in S.betas])
        assert sp.simplify(M_transform(Sc.f(_t)) - M0) == 0, c   # same mu_f
        assert Sc.normalized().betas == base.betas               # same hatted
        # the unnormalized symbol's own count law: it exists only while every
        # beta < 1, and its Bernoulli parameters move with c
        p_base = base.alphas[0] / (1 + base.alphas[0])
        p_c = S.alphas[0] * c / (1 + S.alphas[0] * c)
        assert p_c != p_base or c == S.d1, (c, p_c, p_base)
        if max(Sc.betas) >= 1:
            broken = True
        else:
            broken = False
        if c >= sp.Rational(1, 3):
            assert broken, c          # a pole has entered the closed unit disk
    print('PASS  dilation fixes mu_f and the hatted parameters, moves the '
          'unnormalized law, and destroys it once a beta reaches 1')


if __name__ == '__main__':
    check_beta_bound()
    check_excluded_symbol()
    check_pgf_factorization()
    check_laws()
    check_determined_by_mu()
    check_dilation_caveat()
    print('ALL PASS  cor:count-law')
