r"""Paper section 5.6 (Exteriorization in Xi-coordinates) -- subsec:riesz-Xi.

Claims verified:
  C1 (thm:exterior-Xi, Stieltjes step):  G_{f,k}(z) = -(d/dz) log Xfrak_k(1/z),
       equivalently  M_{mu_{f,k}}(w) = w Xfrak_k'(w)/Xfrak_k(w).
  C2 (thm:exterior-Xi, eq:Xi-exterior): Xi_{mu_{f,k}} = Xfrak_k / a_k = P_{mu_f,k}/a_{mu_f,k},
       and the reflection eq:Tk-reflection at the level of moments.  The paper's
       finite-level route to eq:Tk-reflection, through eq:Bn-reflection and
       eq:Pnk-reflection, is verified in verify_reflection_duality.py.
  C3 the balanced terminal collapse D_{n,R}(p) = K p^R (p-p_*)^{n-R} with
       p_* = prod beta / (prod alpha + prod beta), on which prop:no-Markov rests.
       The explicit symbol pair that proposition names is verified in
       verify_no_markov_symbol_pair.py.

Discipline: sympy exact for algebraic identities; mpmath mp.dps=50 for numerics.
Every check is an assert with an explicit tolerance; independent routes.
Exit nonzero on any failure; prints "ALL CHECKS PASSED" only if all pass.
"""

import sympy as sp
import mpmath as mp

mp.mp.dps = 50
TOL = mp.mpf(10) ** (-30)      # tight tolerance for analytic (series/quadrature) routes
TOL_QUAD = mp.mpf(10) ** (-22) # quadrature route
failures = []

def check(name, cond, detail=""):
    status = "ok" if cond else "FAIL"
    print(f"  [{status}] {name}" + (f"  {detail}" if detail else ""))
    if not cond:
        failures.append(name)


# ---------------------------------------------------------------------------
# mpmath power-series helpers (lists of mpc/mpf; index i = coeff of variable^i)
# ---------------------------------------------------------------------------
def z(): return mp.mpf(0)

def ps_trunc(a, N):
    a = list(a[:N + 1])
    while len(a) < N + 1:
        a.append(z())
    return a

def ps_mul(a, b, N):
    a = ps_trunc(a, N); b = ps_trunc(b, N)
    c = [z()] * (N + 1)
    for i in range(N + 1):
        if a[i] == 0:
            continue
        for j in range(N + 1 - i):
            c[i + j] += a[i] * b[j]
    return c

def ps_deriv(a, N):
    a = ps_trunc(a, N + 1)
    return [(i + 1) * a[i + 1] for i in range(N + 1)]

def ps_integrate(a, N):
    a = ps_trunc(a, N)
    res = [z()]
    for i in range(N):
        res.append(a[i] / (i + 1))
    return res

def ps_inv(a, N):
    a = ps_trunc(a, N)
    assert abs(a[0]) > TOL, "ps_inv needs nonzero constant term"
    b = [z()] * (N + 1)
    b[0] = 1 / a[0]
    for n in range(1, N + 1):
        s = z()
        for k in range(1, n + 1):
            s += a[k] * b[n - k]
        b[n] = -s / a[0]
    return b

def ps_log(a, N):
    # log of a series with a[0] == 1
    a = ps_trunc(a, N)
    assert abs(a[0] - 1) < TOL, "ps_log needs constant term 1"
    ap = ps_deriv(a, N)
    inva = ps_inv(a, N)
    return ps_integrate(ps_mul(ap, inva, N), N)

def ps_compose(a, b, N):
    # a(b(t)); requires b[0] == 0
    a = ps_trunc(a, N); b = ps_trunc(b, N)
    assert abs(b[0]) < TOL, "ps_compose needs b[0]==0"
    b = [z()] + b[1:]  # force exact zero constant
    res = [z()] * (N + 1)
    bpow = [mp.mpf(1)] + [z()] * N
    for k in range(N + 1):
        if a[k] != 0:
            for i in range(N + 1):
                res[i] += a[k] * bpow[i]
        bpow = ps_mul(bpow, b, N)
    return res

def ps_reversion(a, N):
    # a[0]==0, a[1]!=0; find b with a(b(w))=w, b[0]=0
    a = ps_trunc(a, N)
    a = [z()] + a[1:]  # force exact zero constant
    assert abs(a[1]) > TOL, "ps_reversion needs a[1]!=0"
    b = [z()] * (N + 1)
    b[1] = 1 / a[1]
    for m in range(2, N + 1):
        comp = ps_compose(a, b, m)
        b[m] = -comp[m] / a[1]
    return b


# ---------------------------------------------------------------------------
# Symbol machinery
# ---------------------------------------------------------------------------
def poly_from_roots_factor(factors):
    """factors: list of (c0,c1) meaning (c0 + c1 t); return ascending coeff list."""
    p = [mp.mpf(1)]
    for (c0, c1) in factors:
        q = [z()] * (len(p) + 1)
        for i, pi in enumerate(p):
            q[i] += pi * c0
            q[i + 1] += pi * c1
        p = q
    return p

def A_coeffs(alphas):        # A(t)=prod(1 - alpha t), gamma=0
    return poly_from_roots_factor([(mp.mpf(1), -a) for a in alphas])

def C_coeffs(betas):         # C(t)=prod(1 + beta t)
    return poly_from_roots_factor([(mp.mpf(1), b) for b in betas])

def poly_eval(coeffs, t):
    s = z()
    for c in reversed(coeffs):
        s = s * t + c
    return s

def f_value(alphas, betas, t):
    return poly_eval(A_coeffs(alphas), t) / poly_eval(C_coeffs(betas), t)

def h_series(alphas, betas, N):
    """Taylor series of h = 1 - f = 1 - A/C at t=0, to order N. h[0]=0."""
    A = ps_trunc(A_coeffs(alphas), N)
    C = ps_trunc(C_coeffs(betas), N)
    f = ps_mul(A, ps_inv(C, N), N)   # f = A / C
    h = [-c for c in f]
    h[0] = z()                        # h(0) = 1 - f(0) = 0 exactly
    return h

def h_zeros(alphas, betas):
    """Nonzero-and-zero roots of h = (C - A)/C, i.e. roots of C - A; sorted by |.|."""
    A = A_coeffs(alphas); C = C_coeffs(betas)
    n = max(len(A), len(C))
    A = A + [z()] * (n - len(A))
    C = C + [z()] * (n - len(C))
    CA = [C[i] - A[i] for i in range(n)]
    while len(CA) > 1 and abs(CA[-1]) < mp.mpf(10) ** (-40):
        CA.pop()
    roots = mp.polyroots(list(reversed(CA)), maxsteps=400, extraprec=300)
    return sorted(roots, key=lambda r: abs(r))


# ---------------------------------------------------------------------------
# Xfrak_k series (Route A): reversion of h at each selected zero of h
# ---------------------------------------------------------------------------
def h_shift_series(alphas, betas, t0, N):
    """Series of h(t0 + s) in s, to order N.  h(t0)~0 for a zero t0; forced to 0."""
    A = A_coeffs(alphas); C = C_coeffs(betas)
    # A(t0+s), C(t0+s) as polynomials in s (finite)
    def shift(coeffs):
        deg = len(coeffs) - 1
        out = [z()] * (deg + 1)
        for i, ci in enumerate(coeffs):          # ci * (t0+s)^i
            # (t0+s)^i = sum_j C(i,j) t0^{i-j} s^j
            tk = mp.mpf(1)
            for j in range(i + 1):
                out[j] += ci * mp.binomial(i, j) * t0 ** (i - j)
            # (loop above already multiplies; tk unused)
        return out
    As = ps_trunc(shift(A), N)
    Cs = ps_trunc(shift(C), N)
    fs = ps_mul(As, ps_inv(Cs, N), N)
    hs = [-c for c in fs]
    hs[0] = z()   # force h(t0)=0
    return hs

def Xfrak_k_series(alphas, betas, k, zeros_sel, N):
    """
    Product of the k modulus-selected inverse branches chi_nu(w), as a series in w.
    zeros_sel: the k selected zeros of h (including 0 for the principal branch).
    Returns Xfrak_k(w) series (index i = coeff of w^i), complex coeffs.
    """
    prod = [mp.mpf(1)] + [z()] * N
    for t0 in zeros_sel:
        if abs(t0) < mp.mpf(10) ** (-25):
            # principal branch: revert h(t) at 0
            hs = h_series(alphas, betas, N)
            chi = ps_reversion(hs, N)            # chi_1(w), chi[0]=0
        else:
            hs = h_shift_series(alphas, betas, t0, N)   # h(t0+s) in s
            s_of_w = ps_reversion(hs, N)          # s(w), s[0]=0
            chi = list(s_of_w)
            chi[0] = t0                            # chi_nu(w) = t0 + s(w)
        prod = ps_mul(prod, chi, N)
    return prod

def M_from_Xfrak(Xf, N):
    """M(w) = w * Xfrak'/Xfrak = 1 + w * (log Phi)', Phi = Xfrak/w.
    Returns moment series m_0..m_N (m_0=1)."""
    Phi = [Xf[i + 1] for i in range(N)]          # Phi(w)=Xfrak/w, shift down
    Phi = ps_trunc(Phi, N)
    a_k = Phi[0]
    Phinorm = [Phi[i] / a_k for i in range(N + 1)]  # Phi/Phi(0), const term 1
    logPhi = ps_log(Phinorm, N)
    dlog = ps_deriv(logPhi, N)                    # (log Phi)'
    # M = 1 + w*dlog  -> M[l] = dlog[l-1] for l>=1, M[0]=1
    M = [z()] * (N + 1)
    M[0] = mp.mpf(1)
    for l in range(1, N + 1):
        M[l] = dlog[l - 1]
    return M, a_k


# ---------------------------------------------------------------------------
# Contour-quadrature moments (Route B): m_l = (1/2pi i) oint_{Gamma_k} dt/(t h^l)
# ---------------------------------------------------------------------------
def contour_moments(alphas, betas, Rcirc, Lmax, Npts=400, center=None):
    """Numerically integrate over circle |t-center|=Rcirc (trapezoidal, spectral)."""
    if center is None:
        center = z()
    A = A_coeffs(alphas); C = C_coeffs(betas)
    def hval(t):
        return 1 - poly_eval(A, t) / poly_eval(C, t)
    ms = [z()] * (Lmax + 1)
    for n in range(Npts):
        phi = 2 * mp.pi * n / Npts
        t = center + Rcirc * mp.expjpi(2 * mp.mpf(n) / Npts)  # exp(i phi)
        hv = hval(t)
        dt_dphi = t if center == 0 else (t - center)  # Rcirc*e^{iphi}
        dt_dphi = Rcirc * mp.expjpi(2 * mp.mpf(n) / Npts)
        # integrand for (1/2pi i) oint F dt = (1/2pi) int F * (Rcirc e^{iphi}) dphi
        base = dt_dphi / t
        hpow = mp.mpf(1)
        for l in range(Lmax + 1):
            ms[l] += base / hpow
            hpow = hpow * hv
    ms = [m / Npts for m in ms]   # (1/2pi) int ... dphi , dphi=2pi/Npts cancels 2pi
    return ms


# ---------------------------------------------------------------------------
# Finite-n exterior determinant D_{n,k}(p)  (Route C, and C3a)
# ---------------------------------------------------------------------------
def D_taylor(alphas, betas, N):
    """d_m = [z^m] D(z), D(z)=prod(1+alpha z)/prod(1-beta z)."""
    num = poly_from_roots_factor([(mp.mpf(1), a) for a in alphas])   # prod(1+alpha z)
    den = poly_from_roots_factor([(mp.mpf(1), -b) for b in betas])   # prod(1-beta z)
    d = ps_mul(ps_trunc(num, N), ps_inv(ps_trunc(den, N), N), N)
    return d

def Dnk_value(dcoeffs, n, k, p):
    """D_{n,k}(p) = det[c_{k+j-i}(p)]_{i,j=0}^{n-1}, c_0=1, c_m=p d_m (m>=1)."""
    def c(m):
        if m < 0:
            return z()
        if m == 0:
            return mp.mpf(1)
        return p * dcoeffs[m]
    Mmat = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            Mmat[i, j] = c(k + j - i)
    return mp.det(Mmat)

def Dnk_poly_coeffs(dcoeffs, n, k):
    """Coefficients (ascending) of the polynomial D_{n,k}(p), via interpolation
    through n+1 numeric evaluations (entries are linear in p, deg <= n)."""
    xs = [mp.mpf(2 * i + 1) / (2 * (n + 1)) for i in range(n + 1)]  # nodes in (0,1)
    vs = [Dnk_value(dcoeffs, n, k, x) for x in xs]
    V = mp.matrix(n + 1, n + 1)
    for i in range(n + 1):
        xp = mp.mpf(1)
        for j in range(n + 1):
            V[i, j] = xp
            xp *= xs[i]
    coeffs = mp.lu_solve(V, mp.matrix(vs))
    return [coeffs[j] for j in range(n + 1)]   # ascending

def interior_roots(dcoeffs, n, k):
    """Real roots of D_{n,k}(p) strictly in (0,1)."""
    asc = Dnk_poly_coeffs(dcoeffs, n, k)
    # strip negligible top coefficients
    while len(asc) > 1 and abs(asc[-1]) < mp.mpf(10) ** (-30):
        asc.pop()
    if len(asc) <= 1:
        return []
    roots = mp.polyroots(list(reversed(asc)), maxsteps=400, extraprec=300)
    out = []
    for r in roots:
        if abs(mp.im(r)) < mp.mpf(10) ** (-15) and mp.mpf('1e-9') < mp.re(r) < 1 - mp.mpf('1e-9'):
            out.append(mp.re(r))
    return out


# ===========================================================================
print("=" * 70)
print("PART 0  --  symbolic algebraic chain underlying C1")
print("=" * 70)

wS, zS = sp.symbols('w z', positive=True)

# (0a) -(d/dz) log X(1/z) |_{z=1/w} = w^2 X'(w)/X(w) for a concrete rational X
Xc = (2 + wS + 3 * wS**2) / (1 + wS)      # arbitrary rational placeholder for Xfrak_k
Xz = Xc.subs(wS, 1 / zS)
lhs = -sp.diff(sp.log(Xz), zS).subs(zS, 1 / wS)
rhs = wS**2 * sp.diff(Xc, wS) / Xc
check("0a: -(d/dz)logX(1/z)|_{z=1/w} = w^2 X'/X",
      sp.simplify(lhs - rhs) == 0)

# (0b) G_nu(1/w) = w M_nu(w) for a discrete measure (masses q_i at points p_i)
q1, q2, p1, p2 = sp.symbols('q1 q2 p1 p2')
G = q1 / (zS - p1) + q2 / (zS - p2)
Mnu = q1 / (1 - wS * p1) + q2 / (1 - wS * p2)
check("0b: G_nu(1/w) = w M_nu(w)",
      sp.simplify(G.subs(zS, 1 / wS) - wS * Mnu) == 0)

# (0c) M_nu(w) = w Xi_nu'(w)/Xi_nu(w), Xi_nu = w exp(-int log(1-wp) dnu)
#     => log Xi = log w + sum q_i * (-log(1-w p_i));  w (log Xi)' = 1 + sum q_i w p_i/(1-w p_i)
logXi = sp.log(wS) - q1 * sp.log(1 - wS * p1) - q2 * sp.log(1 - wS * p2)
M_from_Xi = wS * sp.diff(logXi, wS)
# M_nu(w) with total mass 1: q1+q2=1 for a probability measure; identity holds regardless
check("0c: w Xi'/Xi = M_nu (prob measure q1+q2=1)",
      sp.simplify((M_from_Xi - Mnu).subs(q2, 1 - q1)) == 0)


# ===========================================================================
print("=" * 70)
print("PART 1  --  C1 numeric: rank 1 and rank 3, three independent routes")
print("=" * 70)

# Balanced a=b=5 symbol so rank k=3 is a genuine interior band (k<R=5, a=b => no atoms)
alphas5 = [mp.mpf(x) for x in ['0.3', '0.7', '1.1', '1.9', '2.7']]
betas5  = [mp.mpf(x) for x in ['0.4', '0.9', '1.5', '2.2', '3.1']]

zeros = h_zeros(alphas5, betas5)
mods = [abs(r) for r in zeros]
print("  |zeros of h| :", [f"{float(m):.4f}" for m in mods])

N = 14        # highest moment compared
Nint = N + 4  # internal series order (log/derivative lose the top coefficient)

for k, Rcirc in [(1, mp.mpf('0.3')), (3, mp.mpf('1.5'))]:
    print(f"\n  --- rank k={k} ---")
    # modulus gap check between rank k and k+1
    gap = mods[k] - mods[k - 1]
    check(f"k={k}: strict modulus gap between rank {k} and {k+1}",
          mods[k] - mods[k - 1] > mp.mpf('1e-6'),
          f"|t_{k}|={float(mods[k-1]):.4f} < |t_{k+1}|={float(mods[k]):.4f}")
    sel = zeros[:k]
    # selected cluster closed under conjugation (real cluster)
    conj_ok = True
    for t0 in sel:
        if abs(t0) > mp.mpf('1e-25'):
            if not any(abs(mp.conj(t0) - s) < mp.mpf('1e-20') for s in sel):
                conj_ok = False
    check(f"k={k}: selected cluster closed under conjugation", conj_ok)

    # Route A: Xfrak_k series -> moments
    Xf = Xfrak_k_series(alphas5, betas5, k, sel, Nint)
    # coeffs should be (numerically) real
    max_im = max(abs(mp.im(c)) for c in Xf)
    check(f"k={k}: Xfrak_k has real series coefficients", max_im < mp.mpf('1e-25'),
          f"max|Im|={float(max_im):.1e}")
    Xf_re = [mp.re(c) for c in Xf]
    M_A, a_k = M_from_Xfrak(Xf_re, Nint)
    m_A = [mp.re(M_A[l]) for l in range(Nint + 1)]

    # Route B: contour quadrature moments
    m_B = contour_moments(alphas5, betas5, Rcirc, Nint, Npts=600)
    m_B = [mp.re(x) for x in m_B]

    # compare A vs B
    maxerr_AB = max(abs(m_A[l] - m_B[l]) for l in range(1, N + 1))
    check(f"k={k}: Route A (Xfrak series) == Route B (contour quadrature)",
          maxerr_AB < TOL_QUAD, f"max|dm|={float(maxerr_AB):.1e}")

    # m_0 == 1 (probability), m_1 in (0,1)
    check(f"k={k}: contour m_0 = 1", abs(m_B[0] - 1) < TOL_QUAD,
          f"m_0={mp.nstr(m_B[0],12)}")
    check(f"k={k}: m_1 in (0,1)", 0 < m_A[1] < 1, f"m_1={mp.nstr(m_A[1],12)}")

    # Route D for k=1 only: paper closed form m_l = [t^l] (t/h)^l  (eq:moments).
    # h(t) = t*hhat(t), hhat(0)=d_1 != 0, so t/h = 1/hhat.
    if k == 1:
        ND = 2 * N + 2
        hS = h_series(alphas5, betas5, ND + 1)
        hhat = [hS[i + 1] for i in range(ND + 1)]     # h/t
        t_over_h = ps_inv(hhat, ND)                    # 1/hhat = t/h
        m_D = [mp.mpf(1)]
        for l in range(1, N + 1):
            powl = [mp.mpf(1)] + [z()] * ND
            for _ in range(l):
                powl = ps_mul(powl, t_over_h, ND)
            m_D.append(powl[l])
        maxerr_AD = max(abs(m_A[l] - m_D[l]) for l in range(1, N + 1))
        check("k=1: Route A == Route D (paper closed form [t^l](t/h)^l)",
              maxerr_AD < TOL, f"max|dm|={float(maxerr_AD):.1e}")

    # Route C: finite-n empirical moments trend to m_A
    print(f"    finite-n empirical moments (rank k={k}) vs series limit:")
    dco = D_taylor(alphas5, betas5, 60)
    if k == 1:
        n_list = [10, 20, 30]
    else:
        n_list = [8, 12, 16]
    prev_e1 = None
    for n in n_list:
        rts = interior_roots(dco, n, k)
        if len(rts) == 0:
            print(f"      n={n}: no interior roots found"); continue
        e1 = sum(rts) / len(rts)
        e2 = sum(r**2 for r in rts) / len(rts)
        print(f"      n={n:3d}: #roots={len(rts):3d}  m1~{float(e1):.6f}  m2~{float(e2):.6f}")
        prev_e1 = e1
    check(f"k={k}: finite-n m1 approaches series m1 (|diff|<0.02 at largest n)",
          prev_e1 is not None and abs(prev_e1 - m_A[1]) < mp.mpf('0.02'),
          f"finite-n m1={float(prev_e1):.6f} vs series m1={float(m_A[1]):.6f}")


# ===========================================================================
print("=" * 70)
print("PART 2  --  C2: exterior Xi-transform and reflection")
print("=" * 70)

# C2 core: Xi_{mu_{f,k}}(w) = Xfrak_k(w)/a_k.
# Build Xi from moments m_l of mu_{f,k}:  Xi(w) = w exp( sum_{l>=1} (m_l/l) w^l ).
def xi_from_moments(m, N):
    # exp of series s(w) = sum_{l>=1} (m_l/l) w^l  (s[0]=0), then times w
    s = [z()] * (N + 1)
    for l in range(1, N + 1):
        s[l] = m[l] / l
    # exp
    e = [mp.mpf(1)] + [z()] * N
    for n in range(1, N + 1):
        acc = z()
        for kk in range(1, n + 1):
            acc += kk * s[kk] * e[n - kk]
        e[n] = acc / n
    # Xi = w * e  -> shift up
    Xi = [z()] + e[:N]
    return Xi

for k, Rcirc in [(1, mp.mpf('0.3')), (3, mp.mpf('1.5'))]:
    sel = zeros[:k]
    Xf = Xfrak_k_series(alphas5, betas5, k, sel, Nint)
    Xf_re = [mp.re(c) for c in Xf]
    M_A, a_k = M_from_Xfrak(Xf_re, Nint)
    m_A = [mp.re(M_A[l]) for l in range(Nint + 1)]
    Xi = xi_from_moments(m_A, Nint)
    # Xfrak_k / a_k
    Xf_norm = [c / a_k for c in Xf_re]
    maxerr = max(abs(Xi[l] - Xf_norm[l]) for l in range(N + 1))
    check(f"C2 k={k}: Xi_{{mu_{{f,{k}}}}} == Xfrak_{k}/a_{k}",
          maxerr < mp.mpf('1e-24'), f"max|dcoeff|={float(maxerr):.1e}")
    # Xi normalization Xi'(0)=1
    check(f"C2 k={k}: Xi'(0) = 1", abs(Xi[1] - 1) < TOL, f"Xi[1]={mp.nstr(Xi[1],12)}")

# Reflection eq:Tk-reflection: mu_{f^vee,k} = (p->1-p)_# mu_{f,k}.
# f^vee swaps alphas<->betas.  Compare moments: m_l(mu_{f^vee,k}) =? int (1-p)^l dmu_{f,k}.
print("\n  reflection (dual symbol swaps alpha<->beta):")
alphas_d = betas5      # f^vee
betas_d = alphas5
zeros_d = h_zeros(alphas_d, betas_d)
mods_d = [abs(r) for r in zeros_d]
for k in [1, 3]:
    sel = zeros[:k]
    Xf = Xfrak_k_series(alphas5, betas5, k, sel, Nint)
    m_f = [mp.re(x) for x in M_from_Xfrak([mp.re(c) for c in Xf], Nint)[0]]
    # reflected moments of mu_{f,k}: mrefl_l = int (1-p)^l dmu = sum_j C(l,j)(-1)^j m_j
    mrefl = [z()] * (Nint + 1)
    for l in range(Nint + 1):
        acc = z()
        for j in range(l + 1):
            acc += mp.binomial(l, j) * (-1) ** j * m_f[j]
        mrefl[l] = acc
    # dual measure moments (independent: built from f^vee's own branches)
    sel_d = zeros_d[:k]
    Xf_d = Xfrak_k_series(alphas_d, betas_d, k, sel_d, Nint)
    m_d = [mp.re(x) for x in M_from_Xfrak([mp.re(c) for c in Xf_d], Nint)[0]]
    maxerr = max(abs(m_d[l] - mrefl[l]) for l in range(1, N + 1))
    check(f"C2 refl k={k}: moments(mu_{{f^vee,{k}}}) == reflected moments(mu_{{f,{k}}})",
          maxerr < mp.mpf('1e-22'), f"max|dm|={float(maxerr):.1e}")


# ===========================================================================
print("=" * 70)
print("PART 3  --  C3: balanced terminal collapse (exact sympy)")
print("=" * 70)

# a=b=3, exact rational parameters; verify D_{n,3}(p) = K p^3 (p-p_*)^{n-3}.
ps_p = sp.symbols('p')
al = [sp.Rational(1, 2), sp.Rational(13, 10), sp.Rational(21, 10)]
be = [sp.Rational(7, 10), sp.Rational(17, 10), sp.Rational(29, 10)]

# D(z) = prod(1+al z)/prod(1-be z); d_m exact via series
def d_taylor_exact(al, be, N):
    z_ = sp.symbols('z_')
    num = sp.prod([1 + a * z_ for a in al])
    den = sp.prod([1 - b * z_ for b in be])
    ser = sp.series(num / den, z_, 0, N + 1).removeO()
    return [ser.coeff(z_, m) for m in range(N + 1)]

def Dnk_exact(dco, n, k):
    def c(m):
        if m < 0: return sp.Integer(0)
        if m == 0: return sp.Integer(1)
        return ps_p * dco[m]
    Mmat = sp.Matrix(n, n, lambda i, j: c(k + j - i))
    return sp.expand(Mmat.det())

p_star = sp.prod(be) / (sp.prod(al) + sp.prod(be))
print("  p_* =", p_star, "=", float(p_star))

dco_e = d_taylor_exact(al, be, 30)
for n in [4, 5, 6, 7, 8]:
    Dn3 = Dnk_exact(dco_e, n, 3)
    if Dn3 == 0:
        check(f"C3a n={n}: D_{{n,3}} not identically 0", False); continue
    # factor out p^3 and (p - p_*)^{n-3}; check remainder is a nonzero constant K
    target = ps_p**3 * (ps_p - p_star)**(n - 3)
    ratio = sp.simplify(Dn3 / target)
    is_const = (sp.diff(sp.simplify(ratio), ps_p) == 0) and (sp.simplify(ratio) != 0)
    check(f"C3a n={n}: D_{{n,3}}(p) = K p^3 (p-p_*)^(n-3)", bool(is_const),
          f"K={sp.nsimplify(ratio)}" if is_const else f"ratio={sp.simplify(ratio)}")

# confirm p_* formula independently: it is the unique root in (0,1) of ell(p)=0,
# ell(p) = (1-p) C_R + p A_R, C_R = prod beta, A_R = (-1)^R prod alpha (gamma=0, R=3)
R = 3
C_R = sp.prod(be)
A_R = (-1) ** R * sp.prod(al)
ell = (1 - ps_p) * C_R + ps_p * A_R
root_ell = sp.solve(ell, ps_p)[0]
check("C3a: p_* equals root of ell(p)=(1-p)prod(beta)+p(-1)^R prod(alpha)",
      sp.simplify(root_ell - p_star) == 0, f"root(ell)={root_ell}")


# ===========================================================================
print("=" * 70)
if failures:
    print("FAILURES:", failures)
    raise SystemExit(1)
print("ALL CHECKS PASSED")
