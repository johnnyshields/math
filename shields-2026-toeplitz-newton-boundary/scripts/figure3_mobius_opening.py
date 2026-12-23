r"""Paper section 4 (Möbius collapse and universal point-to-band opening) -- sec:mobius-opening.

sec:mobius-opening: Mobius collapse, the crossed-factor
unfolding, and the plot data hard-coded in Figure fig:mobius-opening.

Crossed-factor family eq:crossed-unfolding

    D_eps(z) = (1 + alpha z)(1 + eps beta z) / ((1 - beta z)(1 - eps alpha z)),

read through the pencil conventions eq:SE-symbol, eq:fAC, eq:Hp, eq:candD and the
rank-one array Q_n = B_n / (p d_1^n) of thm:first-staircase, with B_n = [t^n] F_p.

Checks:

  (1) d_n of D_eps; the pencil denominator in the thm:chebyshev-unfolding proof,
          H_{eps,p}(t) = 1 + [beta + eps alpha - (alpha+beta)(1+eps) p] t
                           + eps alpha beta t^2,
      equals (1-p) C + p A, and reduces exactly to 1 - 2 x r t + r^2 t^2 with
      r = sqrt(eps alpha beta) and x = (p - m_eps)/eta_eps of eq:mh-eps.
  (2) eq:Cheb-Q: Q_{n,eps}(p) = (eta_eps/2)^{n-1} U_{n-1}((p-m_eps)/eta_eps),
      symbolically in (alpha, beta, eps, p) for 1 <= n <= 9.
  (3) eq:mobius-Q: the eps = 0 collapse Q_{n,0}(p) = (p - p_*)^{n-1},
      p_* = beta/(alpha+beta).
  (4) alpha = beta = 1: m_eps = 1/2 and eta_eps = sqrt(eps)/(1+eps); eq:eps-band in
      the (sqrt(beta) +- sqrt(eps alpha))^2 / ((alpha+beta)(1+eps)) form.
  (5) eq:Cheb-roots: rho_{n,j} = m_eps + eta_eps cos(j pi/n), 1 <= j <= n-1, are
      exactly the roots of Q_{n,eps}: residuals at high precision, an exact Sturm
      root count over the closed band, and strict interiority.
  (6) eq:arcsine integrates to 1 over the band by direct quadrature, and the
      empirical measure of the n-point array converges to it in moments.
  (7) cor:Cheb-sinc: the n^{-2} edge rescaling of eq:Cheb-Q is the sinc profile,
      with edge constant pi^2 eta_eps / 2 at both endpoints.
  (8) eq:mobius-defect / eq:width-defect on this family: d(D_eps) is exactly
      eps alpha beta / ((alpha+beta)^2 (1+eps)^2), so 4 sqrt(d) = 2 eta_eps
      identically -- no residual to plot.
  (9) The data hard-coded in fig:mobius-opening: the four (eta_eps, p_-, p_+)
      triples, the twelve n = 12 zeros at eps = 4/25, and the parametric start
      angles that clip the arcsine density at y = 6.

Exact rational / radical arithmetic via sympy; every numeric value via mpmath at
50 digits.  No float arithmetic on a verification path.
"""

import sympy as sp
import mpmath as mp

mp.mp.dps = 50

t, p, z = sp.symbols('t p z')
a, b, e = sp.symbols('alpha beta varepsilon', positive=True)
r = sp.symbols('r', positive=True)

# Plotted values of eps.  Each is a square over a square, so eta_eps is rational.
EPS_LIST = [sp.Integer(0), sp.Rational(1, 100), sp.Rational(1, 25), sp.Rational(4, 25)]
NPLOT = 12
YMAX = sp.Integer(6)          # arcsine-density clip level used by the figure


# ---------------------------------------------------------------------------
# symbol data
# ---------------------------------------------------------------------------

def AC_crossed(al, be, ep):
    """A(t), C(t) of eq:fAC for the crossed-factor symbol eq:crossed-unfolding.

    Numerator parameters alpha_i = (al, ep*be); denominator beta_j = (be, ep*al).
    """
    A = sp.expand((1 - al * t) * (1 - ep * be * t))
    C = sp.expand((1 + be * t) * (1 + ep * al * t))
    return A, C


def H_pencil(al, be, ep):
    """H_p(t) = (1-p) C(t) + p A(t) of eq:Hp."""
    A, C = AC_crossed(al, be, ep)
    return sp.expand((1 - p) * C + p * A)


def one_over_quadratic(H1, H2, N):
    """g_0..g_N with sum_n g_n t^n = 1/(1 + H1 t + H2 t^2)."""
    g = [sp.Integer(1)]
    for n in range(1, N + 1):
        val = -H1 * g[n - 1]
        if n >= 2:
            val -= H2 * g[n - 2]
        g.append(sp.cancel(sp.expand(val)))
    return g


def B_coeffs(al, be, ep, N):
    """B_n(p) = [t^n] F_p(t) = [t^n] C(t)/H_p(t), n = 0..N (eq:Hp, eq:candD)."""
    A, C = AC_crossed(al, be, ep)
    H = sp.expand((1 - p) * C + p * A)
    H1, H2 = sp.cancel(H.coeff(t, 1)), sp.cancel(H.coeff(t, 2))
    assert sp.cancel(H.coeff(t, 0) - 1) == 0
    C1, C2 = C.coeff(t, 1), C.coeff(t, 2)
    g = one_over_quadratic(H1, H2, N)
    out = []
    for n in range(N + 1):
        val = g[n]
        if n >= 1:
            val += C1 * g[n - 1]
        if n >= 2:
            val += C2 * g[n - 2]
        out.append(sp.cancel(sp.expand(val)))
    return out


def d_coeffs(al, be, ep, N):
    """d_0..d_N of eq:SE-symbol for the crossed-factor symbol."""
    D = (1 + al * z) * (1 + ep * be * z) / ((1 - be * z) * (1 - ep * al * z))
    ser = sp.series(D, z, 0, N + 1).removeO()
    return [sp.cancel(sp.expand(ser.coeff(z, n))) for n in range(N + 1)]


def chebU(n, arg):
    """U_n(arg) as an explicit polynomial."""
    x = sp.Symbol('x_cheb')
    poly = sp.chebyshevu_poly(n, x)
    return sp.expand(poly.subs(x, arg))


# ---------------------------------------------------------------------------
# (1) d_n, the pencil denominator, and its Chebyshev normal form
# ---------------------------------------------------------------------------

dvec = d_coeffs(a, b, e, 3)
assert sp.cancel(dvec[0] - 1) == 0
assert sp.cancel(dvec[1] - (a + b) * (1 + e)) == 0

H_sym = H_pencil(a, b, e)
H_paper = sp.expand(1 + (b + e * a - (a + b) * (1 + e) * p) * t + e * a * b * t**2)
assert sp.expand(H_sym - H_paper) == 0

# rational parametrization: eps = r^2/(alpha beta), so r = sqrt(eps alpha beta)
eps_r = r**2 / (a * b)
m_r = sp.cancel((b + eps_r * a) / ((a + b) * (1 + eps_r)))
eta_r = sp.cancel(2 * r / ((a + b) * (1 + eps_r)))
assert sp.cancel(m_r - a * (b**2 + r**2) / ((a + b) * (a * b + r**2))) == 0
assert sp.cancel(eta_r - 2 * a * b * r / ((a + b) * (a * b + r**2))) == 0

x_r = sp.cancel((p - m_r) / eta_r)
H_r = sp.expand(H_pencil(a, b, eps_r))
H_cheb = sp.expand(1 - 2 * x_r * r * t + r**2 * t**2)
for k in range(3):
    assert sp.cancel(sp.together(H_r.coeff(t, k) - H_cheb.coeff(t, k))) == 0, k
assert sp.cancel(sp.together(sp.expand(H_r - H_cheb))) == 0

# eta_eps/2 = r/d_1
d1_r = sp.cancel((a + b) * (1 + eps_r))
assert sp.cancel(eta_r / 2 - r / d1_r) == 0


# ---------------------------------------------------------------------------
# (2) eq:Cheb-Q
# ---------------------------------------------------------------------------

NMAX = 9
Bv = B_coeffs(a, b, eps_r, NMAX)
for n in range(1, NMAX + 1):
    lhs = sp.cancel(Bv[n] / (p * d1_r**n))
    rhs = sp.cancel((eta_r / 2)**(n - 1) * chebU(n - 1, x_r))
    assert sp.cancel(sp.together(lhs - rhs)) == 0, ('eq:Cheb-Q', n)

# independent route for a few n: symbolic series of C/H in t, no recursion
A_chk, C_chk = AC_crossed(a, b, eps_r)
F_chk = sp.cancel(C_chk / sp.expand((1 - p) * C_chk + p * A_chk))
ser_chk = sp.series(F_chk, t, 0, 5).removeO()
for n in range(1, 5):
    assert sp.cancel(sp.together(sp.expand(ser_chk.coeff(t, n)) - Bv[n])) == 0, n


# ---------------------------------------------------------------------------
# (3) eq:mobius-Q at eps = 0
# ---------------------------------------------------------------------------

B0 = B_coeffs(a, b, sp.Integer(0), NMAX)
p_star = b / (a + b)
for n in range(1, NMAX + 1):
    lhs = sp.cancel(B0[n] / (p * (a + b)**n))
    assert sp.cancel(sp.together(lhs - (p - p_star)**(n - 1))) == 0, ('eq:mobius-Q', n)
assert sp.cancel(m_r.subs(r, 0) - p_star) == 0
assert sp.cancel(eta_r.subs(r, 0)) == 0


# ---------------------------------------------------------------------------
# (4) alpha = beta = 1 reductions and eq:eps-band
# ---------------------------------------------------------------------------

m_e = sp.cancel((b + e * a) / ((a + b) * (1 + e)))
eta_e = sp.cancel(2 * sp.sqrt(e * a * b) / ((a + b) * (1 + e)))
assert sp.simplify(m_e.subs({a: 1, b: 1}) - sp.Rational(1, 2)) == 0
assert sp.simplify(eta_e.subs({a: 1, b: 1}) - sp.sqrt(e) / (1 + e)) == 0

band_plus = (sp.sqrt(b) + sp.sqrt(e * a))**2 / ((a + b) * (1 + e))
band_minus = (sp.sqrt(b) - sp.sqrt(e * a))**2 / ((a + b) * (1 + e))
assert sp.simplify(sp.expand(m_e + eta_e - band_plus)) == 0
assert sp.simplify(sp.expand(m_e - eta_e - band_minus)) == 0

# eq:mobius-defect: d(D) = (d_2^2 - d_1 d_3)/d_1^4 on this family
defect = sp.cancel((dvec[2]**2 - dvec[1] * dvec[3]) / dvec[1]**4)
defect_claim = sp.cancel(e * a * b / ((a + b)**2 * (1 + e)**2))
assert sp.cancel(defect - defect_claim) == 0
# eq:width-defect is an identity here, not an asymptotic: 4 sqrt(d) = 2 eta_eps.
# Compare squares (both sides positive), then a numeric spot check on the radicals.
assert sp.cancel(16 * defect - 4 * eta_e**2) == 0
for ep_num in (sp.Rational(1, 100), sp.Rational(1, 25), sp.Rational(4, 25), sp.Rational(3, 7)):
    for al_num, be_num in ((1, 1), (2, 5), (sp.Rational(1, 3), 4)):
        sub = {e: ep_num, a: al_num, b: be_num}
        lhs = mp.mpf(str(sp.N(4 * sp.sqrt(defect.subs(sub)), 40)))
        rhs = mp.mpf(str(sp.N(2 * eta_e.subs(sub), 40)))
        assert abs(lhs - rhs) < mp.mpf('1e-35'), (ep_num, al_num, be_num)


# ---------------------------------------------------------------------------
# helpers at alpha = beta = 1
# ---------------------------------------------------------------------------

def m_of(ep):
    return sp.Rational(1, 2)


def eta_of(ep):
    """eta_eps = sqrt(eps)/(1+eps) at alpha = beta = 1; exact (rational for EPS_LIST)."""
    return sp.nsimplify(sp.sqrt(sp.Rational(ep)) / (1 + sp.Rational(ep)))


def Q_poly(ep, n):
    """Q_{n,eps}(p) at alpha = beta = 1 as an exact sympy polynomial in p."""
    Bn = B_coeffs(sp.Integer(1), sp.Integer(1), sp.Rational(ep), n)[n]
    d1 = 2 * (1 + sp.Rational(ep))
    return sp.Poly(sp.cancel(sp.expand(Bn / (p * d1**n))), p)


def root_exact(ep, n, j):
    """eq:Cheb-roots, exact."""
    return m_of(ep) + eta_of(ep) * sp.cos(sp.pi * sp.Integer(j) / sp.Integer(n))


for ep in EPS_LIST[1:]:
    eta = eta_of(ep)
    assert eta.is_Rational, (ep, eta)
    assert sp.cancel(eta - sp.sqrt(sp.Rational(ep)) / (1 + sp.Rational(ep))) == 0


# ---------------------------------------------------------------------------
# (5) eq:Cheb-roots are exactly the roots of Q_{12,eps}
# ---------------------------------------------------------------------------

for ep in EPS_LIST[1:]:
    eta, mm = eta_of(ep), m_of(ep)
    Qp = Q_poly(ep, NPLOT)
    assert Qp.degree() == NPLOT - 1, (ep, Qp.degree())
    assert sp.cancel(Qp.LC() - 1) == 0                      # monic

    # exact factorization against eq:Cheb-Q at this eps
    xr = (p - mm) / eta
    assert sp.cancel(Qp.as_expr() - (eta / 2)**(NPLOT - 1) * chebU(NPLOT - 1, xr)) == 0

    # high-precision residual at each closed-form root
    coeffs = [mp.mpf(sp.Rational(c).p) / mp.mpf(sp.Rational(c).q) for c in Qp.all_coeffs()]
    lo = mp.mpf(sp.Rational(mm - eta).p) / mp.mpf(sp.Rational(mm - eta).q)
    hi = mp.mpf(sp.Rational(mm + eta).p) / mp.mpf(sp.Rational(mm + eta).q)
    etanum = mp.mpf(sp.Rational(eta).p) / mp.mpf(sp.Rational(eta).q)
    roots = []
    for j in range(1, NPLOT):
        rho = mp.mpf('0.5') + etanum * mp.cos(mp.pi * j / NPLOT)
        assert abs(mp.polyval(coeffs, rho)) < mp.mpf('1e-40'), (ep, j)
        assert lo < rho < hi, (ep, j)                       # strictly inside
        roots.append(rho)
    for j in range(len(roots) - 1):
        assert roots[j] > roots[j + 1] + mp.mpf('1e-30')    # simple, decreasing

    # exact Sturm count: no root of Q_{12,eps} outside the closed band
    assert Qp.count_roots(mm - eta, mm + eta) == NPLOT - 1, ep

    # the same statement at two further degrees; the exact vanishing goes through
    # the Chebyshev variable, where U_{n-1}(cos(j pi/n)) = sin(j pi)/sin(j pi/n) = 0
    for n in (5, 8):
        Qn = Q_poly(ep, n)
        assert Qn.count_roots(mm - eta, mm + eta) == n - 1, (ep, n)
        assert sp.cancel(Qn.as_expr()
                         - (eta / 2)**(n - 1) * chebU(n - 1, (p - mm) / eta)) == 0, (ep, n)

for n in (5, 8, NPLOT):
    for j in range(1, n):
        assert sp.simplify(chebU(n - 1, sp.cos(sp.pi * sp.Integer(j) / sp.Integer(n)))) == 0, (n, j)


# ---------------------------------------------------------------------------
# (6) eq:arcsine: total mass and moment convergence
# ---------------------------------------------------------------------------

for ep in EPS_LIST[1:]:
    eta = eta_of(ep)
    etanum = mp.mpf(sp.Rational(eta).p) / mp.mpf(sp.Rational(eta).q)
    mnum = mp.mpf('0.5')
    lo, hi = mnum - etanum, mnum + etanum

    def dens(q, etanum=etanum, mnum=mnum):
        return 1 / (mp.pi * mp.sqrt(etanum**2 - (q - mnum)**2))

    mass = mp.quadts(dens, [lo, mnum, hi])
    assert abs(mass - 1) < mp.mpf('1e-25'), (ep, mass)

    # centered moments of eq:arcsine: eta^k binom(k,k/2)/2^k for even k, 0 for odd
    for k in range(1, 7):
        num = mp.quadts(lambda q: (q - mnum)**k * dens(q), [lo, mnum, hi])
        if k % 2:
            tgt = mp.mpf(0)
        else:
            tgt = etanum**k * mp.binomial(k, k // 2) / mp.mpf(2)**k
        assert abs(num - tgt) < mp.mpf('1e-22'), (ep, k, num, tgt)

    # empirical measure of the n-point array eq:Cheb-roots -> eq:arcsine
    prev_err = {}
    for n in (12, 24, 48, 96, 192):
        cs = [mp.cos(mp.pi * j / n) for j in range(1, n)]
        for k in range(1, 7):
            emp = sum(c**k for c in cs) / (n - 1)
            if k % 2:
                assert abs(emp) < mp.mpf('1e-40'), (ep, n, k, emp)  # exact parity
                continue
            tgt = mp.binomial(k, k // 2) / mp.mpf(2)**k
            err = abs(emp - tgt)
            assert err < mp.mpf('1.5') / n, (ep, n, k, err)
            if k in prev_err:
                assert err < mp.mpf('0.75') * prev_err[k], (ep, n, k)
            prev_err[k] = err
    # k = 2 has the closed form 1/2 - 1/(2(n-1)); check it
    for n in (12, 37, 96):
        emp = sum(mp.cos(mp.pi * j / n)**2 for j in range(1, n)) / (n - 1)
        assert abs(emp - (mp.mpf(1) / 2 - mp.mpf(1) / (2 * (n - 1)))) < mp.mpf('1e-40'), n


# ---------------------------------------------------------------------------
# (7) cor:Cheb-sinc: n^{-2} edge rescaling and the edge constant pi^2 eta_eps/2
# ---------------------------------------------------------------------------

def U_at(nn, xx):
    """U_{nn}(xx) = sin((nn+1) theta)/sin(theta), xx = cos(theta), |xx| <= 1."""
    th = mp.acos(xx)
    return mp.sin((nn + 1) * th) / mp.sin(th)


for v in (mp.mpf(1), mp.mpf('2.5'), mp.mpf(7)):
    tgt = mp.sin(mp.sqrt(v)) / mp.sqrt(v)
    errs = []
    for n in (100, 200, 400, 800):
        val = U_at(n - 1, 1 - v / (2 * n**2)) / n
        errs.append(abs(val - tgt))
    assert errs[-1] < mp.mpf('1e-5'), (v, errs[-1])
    for i in range(len(errs) - 1):
        assert errs[i + 1] < mp.mpf('0.30') * errs[i], (v, i, errs)   # O(n^-2)

for ep in EPS_LIST[1:]:
    eta = eta_of(ep)
    etanum = mp.mpf(sp.Rational(eta).p) / mp.mpf(sp.Rational(eta).q)
    pplus, pminus = mp.mpf('0.5') + etanum, mp.mpf('0.5') - etanum
    for j in (1, 2, 3):
        tgt = mp.pi**2 * etanum * j**2 / 2
        errs_up, errs_dn = [], []
        for n in (200, 400, 800, 1600):
            rho_hi = mp.mpf('0.5') + etanum * mp.cos(mp.pi * j / n)
            rho_lo = mp.mpf('0.5') + etanum * mp.cos(mp.pi * (n - j) / n)
            errs_up.append(abs(n**2 * (pplus - rho_hi) - tgt))
            errs_dn.append(abs(n**2 * (rho_lo - pminus) - tgt))
        for errs in (errs_up, errs_dn):
            for i in range(len(errs) - 1):
                assert errs[i + 1] < mp.mpf('0.30') * errs[i], (ep, j, errs)
            assert errs[-1] < mp.mpf('1e-3'), (ep, j, errs[-1])


# ---------------------------------------------------------------------------
# (9) plot data hard-coded in fig:mobius-opening
# ---------------------------------------------------------------------------

def f2s(x, nd=17):
    return mp.nstr(x, nd, strip_zeros=False)


print('fig:mobius-opening --- left panel: bands [m_eps - eta_eps, m_eps + eta_eps],'
      ' alpha = beta = 1, m_eps = 1/2')
print('   eps        eta_eps (exact)      eta_eps                 p_-                   p_+')
band_data = []
for ep in EPS_LIST:
    eta = eta_of(ep)
    etanum = mp.mpf(sp.Rational(eta).p) / mp.mpf(sp.Rational(eta).q)
    lo, hi = mp.mpf('0.5') - etanum, mp.mpf('0.5') + etanum
    band_data.append((ep, eta, etanum, lo, hi))
    # closed forms: eq:mh-eps and eq:eps-band at alpha = beta = 1
    assert abs(etanum - mp.sqrt(mp.mpf(sp.Rational(ep).p) / mp.mpf(max(sp.Rational(ep).q, 1)))
               / (1 + mp.mpf(sp.Rational(ep).p) / mp.mpf(max(sp.Rational(ep).q, 1)))) \
        < mp.mpf('1e-40'), ep
    epn = mp.mpf(sp.Rational(ep).p) / mp.mpf(max(sp.Rational(ep).q, 1))
    assert abs(hi - (1 + mp.sqrt(epn))**2 / (2 * (1 + epn))) < mp.mpf('1e-40'), ep
    assert abs(lo - (1 - mp.sqrt(epn))**2 / (2 * (1 + epn))) < mp.mpf('1e-40'), ep
    print(f'   {str(ep):<10} {str(eta):<18} {f2s(etanum)}  {f2s(lo)}  {f2s(hi)}')

assert band_data[0][2] == 0                      # eps = 0 band is the point p_* = 1/2
assert band_data[0][3] == band_data[0][4] == mp.mpf('0.5')
for i in range(len(band_data) - 1):
    assert band_data[i][2] < band_data[i + 1][2]   # bands open monotonically

print()
print(f'fig:mobius-opening --- right panel: zeros rho^(eps)_{{n,j}}, n = {NPLOT},'
      ' eps = 4/25, eta_eps = 10/29')
ep = sp.Rational(4, 25)
eta = eta_of(ep)
assert eta == sp.Rational(10, 29)
etanum = mp.mpf(10) / mp.mpf(29)
for j in range(1, NPLOT):
    rho = mp.mpf('0.5') + etanum * mp.cos(mp.pi * j / NPLOT)
    exact = sp.simplify(root_exact(ep, NPLOT, j))
    assert abs(rho - mp.mpf(str(sp.N(exact, 45)))) < mp.mpf('1e-40'), j
    print(f'   j = {j:>2}   rho = {f2s(rho)}   (exact {exact})')

print()
print('fig:mobius-opening --- right panel: parametric clip angles.')
print('The density is drawn as (p, y) = (m + eta cos(theta), 1/(pi eta sin(theta))) for')
print(f'theta in [theta_0, 180 - theta_0]; theta_0 clips the divergence at y = {YMAX}.')
print('   eps        theta_0 (deg)   theta_0 used   y at theta_0 used   p at theta_0 used')
THETA_USED = {sp.Rational(1, 100): mp.mpf('32.41'),
              sp.Rational(1, 25): mp.mpf('16.02'),
              sp.Rational(4, 25): mp.mpf('8.86')}
for ep in EPS_LIST[1:]:
    eta = eta_of(ep)
    etanum = mp.mpf(sp.Rational(eta).p) / mp.mpf(sp.Rational(eta).q)
    th0 = mp.asin(1 / (mp.pi * etanum * YMAX)) * 180 / mp.pi
    used = THETA_USED[ep]
    yused = 1 / (mp.pi * etanum * mp.sin(used * mp.pi / 180))
    pused = mp.mpf('0.5') + etanum * mp.cos(used * mp.pi / 180)
    # the hard-coded angle must clip strictly below YMAX, and lose nothing visible
    assert used > th0, (ep, used, th0)
    assert yused < YMAX, (ep, yused)
    assert yused > YMAX - mp.mpf('0.02'), (ep, yused)
    # center value of the density, for the record: 1/(pi eta_eps)
    assert abs(1 / (mp.pi * etanum) - 1 / (mp.pi * etanum * mp.sin(mp.pi / 2))) < mp.mpf('1e-40')
    print(f'   {str(ep):<10} {f2s(th0, 10):<15} {f2s(used, 6):<14} '
          f'{f2s(yused, 12):<19} {f2s(pused)}')

print()
print('   density at band center, 1/(pi eta_eps):')
for ep in EPS_LIST[1:]:
    eta = eta_of(ep)
    etanum = mp.mpf(sp.Rational(eta).p) / mp.mpf(sp.Rational(eta).q)
    assert 1 / (mp.pi * etanum) < YMAX, ep          # every curve is visible below the clip
    print(f'      eps = {str(ep):<8} {f2s(1 / (mp.pi * etanum))}')


# ---------------------------------------------------------------------------
# the figure draws the density in the Chebyshev angle: the expression it
# evaluates, 1/(pi eta sin(theta)) at p = m + eta cos(theta), is eq:arcsine itself
# ---------------------------------------------------------------------------

for ep in EPS_LIST[1:]:
    eta = eta_of(ep)
    etanum = mp.mpf(sp.Rational(eta).p) / mp.mpf(sp.Rational(eta).q)
    for i in range(1, 60):
        th = mp.pi * i / 60
        q = mp.mpf('0.5') + etanum * mp.cos(th)
        drawn = 1 / (mp.pi * etanum * mp.sin(th))
        arcsine = 1 / (mp.pi * mp.sqrt(etanum**2 - (q - mp.mpf('0.5'))**2))
        assert abs(drawn - arcsine) < mp.mpf('1e-35') * max(1, drawn), (ep, i)


# ---------------------------------------------------------------------------
# the decimal literals appearing in fig:mobius-opening, against their closed
# forms.  Any edit to the figure's numbers must keep these assertions true.
# ---------------------------------------------------------------------------

FIG_LITERALS = {
    # eta_eps used inside the density expressions
    'eta(1/100)': (mp.mpf('0.0990099'), sp.Rational(10, 101)),
    'eta(1/25)': (mp.mpf('0.1923077'), sp.Rational(5, 26)),
    'eta(4/25)': (mp.mpf('0.3448276'), sp.Rational(10, 29)),
    # band endpoints in the left panel
    'p-(1/100)': (mp.mpf('0.400990'), sp.Rational(1, 2) - sp.Rational(10, 101)),
    'p+(1/100)': (mp.mpf('0.599010'), sp.Rational(1, 2) + sp.Rational(10, 101)),
    'p-(1/25)': (mp.mpf('0.307692'), sp.Rational(1, 2) - sp.Rational(5, 26)),
    'p+(1/25)': (mp.mpf('0.692308'), sp.Rational(1, 2) + sp.Rational(5, 26)),
    'p-(4/25)': (mp.mpf('0.155172'), sp.Rational(1, 2) - sp.Rational(10, 29)),
    'p+(4/25)': (mp.mpf('0.844828'), sp.Rational(1, 2) + sp.Rational(10, 29)),
}
for name, (lit, exact) in FIG_LITERALS.items():
    ref = mp.mpf(exact.p) / mp.mpf(exact.q)
    assert abs(lit - ref) <= mp.mpf('5e-7'), (name, lit, ref)

# pi eta_eps is folded into a single numeral so the figure never relies on a
# built-in pi in the plotting math parser
FIG_PI_H = {
    'pi*eta(1/100)': (mp.mpf('0.3110487776'), sp.Rational(10, 101)),
    'pi*eta(1/25)': (mp.mpf('0.6041524334'), sp.Rational(5, 26)),
    'pi*eta(4/25)': (mp.mpf('1.0833078116'), sp.Rational(10, 29)),
}
print()
print('fig:mobius-opening --- right panel: pi eta_eps, folded into one numeral')
for name, (lit, exact) in FIG_PI_H.items():
    ref = mp.pi * mp.mpf(exact.p) / mp.mpf(exact.q)
    assert abs(lit - ref) <= mp.mpf('5e-11'), (name, lit, ref)
    print(f'   {name:<14} {f2s(lit, 12):<16} exact {f2s(ref)}')

FIG_ZEROS = [mp.mpf(s) for s in
             ('0.833078', '0.798629', '0.743830', '0.672414', '0.589248', '0.500000',
              '0.410752', '0.327586', '0.256170', '0.201371', '0.166922')]
etanum = mp.mpf(10) / mp.mpf(29)
assert len(FIG_ZEROS) == NPLOT - 1
for j in range(1, NPLOT):
    ref = mp.mpf('0.5') + etanum * mp.cos(mp.pi * j / NPLOT)
    assert abs(FIG_ZEROS[j - 1] - ref) <= mp.mpf('5e-7'), (j, FIG_ZEROS[j - 1], ref)

FIG_THETA = {sp.Rational(1, 100): (mp.mpf('32.41'), mp.mpf('147.59')),
             sp.Rational(1, 25): (mp.mpf('16.02'), mp.mpf('163.98')),
             sp.Rational(4, 25): (mp.mpf('8.86'), mp.mpf('171.14'))}
for ep, (th_lo, th_hi) in FIG_THETA.items():
    assert th_lo + th_hi == 180, ep          # the drawn arc is symmetric about m_eps
    eta = eta_of(ep)
    etan = mp.mpf(sp.Rational(eta).p) / mp.mpf(sp.Rational(eta).q)
    for th in (th_lo, th_hi):
        assert 1 / (mp.pi * etan * mp.sin(th * mp.pi / 180)) < YMAX, (ep, th)

print()
print('ALL CHECKS PASSED')
