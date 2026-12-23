r"""Paper section 5 (The scalar-to-exterior spectral transform) -- sec:scalar-exterior.

Claims verified:
  B0  dhat_r(mu_f) = d_r / d_1^r                              (eq:dhat-mu, foundational)
  B1  Pi^mu_{n,k}(p) has same p-roots as P^f_{n,k}(p)         (thm:moment-Toeplitz)
  B2  dhat_{n+k-1} uses moments through m_{n+k-2}; T^mu_{n,k}  (the moment count of
      is unchanged by m_{n+k-1}                                thm:moment-Toeplitz)
  B3  ESD(L^mu_f) = roots of P_{n,k} in (0,1),                (prop:functor-logistic)
      L = K(I+K)^{-1}, eigenvalues lambda/(1+lambda)

Definitions (paper):
  D(z)=exp(g z) prod(1+a_i z)/prod(1-b_j z) = sum d_n z^n, d_0=1.
  f(t)=D(-t).  d_1 = g + sum a_i + sum b_j.
  m_ell = [t^ell] (t/(1-f(t)))^ell                            (eq:moments)
  dhat_0=1, dhat_r = ((-1)^{r+1}/r)[w^{r-1}] exp{-r sum_{l>=1} (m_l/l) w^l}
  T_{n,k}      = [d_{k+j-i}]_{i,j=0}^{n-1}       (d_m=0, m<0)
  T^mu_{n,k}   = [dhat_{k+j-i}]_{i,j=0}^{n-1}
  S_n          = nilpotent lower shift; (S_n^k)_{i,j}=1 iff i-j=k
  P^f_{n,k}(p) = p^{-k} det(p T_{n,k} + (1-p) S_n^k)
  Pi^mu_{n,k}  = p^{-k} det(p T^mu_{n,k} + (1-p) S_n^k)
  A_{n,k}=J_n T_{n,k}^{-1} J_n, J_n=diag(1,-1,1,...),  m=n-k
  K_{n,k}=A_{n,k}[rows 0..m-1, cols k..n-1]
"""

import sys
import sympy as sp
from sympy import Rational, factorial, simplify, eye, zeros, Matrix

import mpmath as mp
mp.mp.dps = 50

FAILURES = []

def check(cond, label):
    status = "ok" if cond else "FAIL"
    print(f"  [{status}] {label}")
    if not cond:
        FAILURES.append(label)

# ---------------------------------------------------------------------------
# Exact power-series helpers over sympy rationals.  A series is a python list
# coeff[i] = coefficient of z^i, truncated to length N+1.
# ---------------------------------------------------------------------------
def pmul(a, b, N):
    out = [sp.Integer(0)] * (N + 1)
    for i in range(min(len(a), N + 1)):
        if a[i] == 0:
            continue
        for j in range(min(len(b), N + 1 - i)):
            out[i + j] += a[i] * b[j]
    return out

def ppow(a, e, N):
    out = [sp.Integer(1)] + [sp.Integer(0)] * N
    base = a[:]
    for _ in range(e):
        out = pmul(out, base, N)
    return out

def precip(a, N):
    """1/a as a series; requires a[0] != 0."""
    assert a[0] != 0, "reciprocal needs nonzero constant term"
    inv = [sp.Integer(0)] * (N + 1)
    inv[0] = sp.Rational(1, 1) / a[0]
    for m in range(1, N + 1):
        s = sp.Integer(0)
        for j in range(1, m + 1):
            aj = a[j] if j < len(a) else 0
            s += aj * inv[m - j]
        inv[m] = -s / a[0]
    return inv

def pexp_nozero(c, N):
    """exp(c) where c[0]==0.  Terminates: c^m has lowest degree m."""
    assert c[0] == 0
    acc = [sp.Integer(1)] + [sp.Integer(0)] * N
    term = [sp.Integer(1)] + [sp.Integer(0)] * N
    for m in range(1, N + 1):
        term = pmul(term, c, N)
        term = [t / m for t in term]
        acc = [acc[i] + term[i] for i in range(N + 1)]
    return acc

def expseries(g, N):
    return [sp.nsimplify(g) ** i / factorial(i) for i in range(N + 1)]

def D_series(gamma, alphas, betas, N):
    res = expseries(gamma, N)
    for al in alphas:
        res = pmul(res, [sp.Integer(1), sp.nsimplify(al)] + [sp.Integer(0)] * (N - 1), N)
    for be in betas:
        geo = [sp.nsimplify(be) ** i for i in range(N + 1)]  # 1/(1-be z)
        res = pmul(res, geo, N)
    return res

def moments(d, N):
    """m_ell = [t^ell] (t/(1-f))^ell,  f_n = d_n (-1)^n,  h=1-f."""
    # h(t)=sum_{n>=1} h_n t^n, h_n = d_n (-1)^{n+1}
    # t/h = 1/(sum_{m>=0} h_{m+1} t^m)
    hshift = [d[m + 1] * (-1) ** (m + 2) for m in range(N)]  # h_{m+1}=d_{m+1}(-1)^{m+2}
    g = precip(hshift, N - 1)             # series of t/h, length N
    m = [None] * (N)                      # m[ell] for ell=1..N-1
    for ell in range(1, N):
        gp = ppow(g, ell, N - 1)
        m[ell] = gp[ell]
    return m

def dhat(d1_norm_moments, r):
    """dhat_r from moments m[1..r-1] via eq:dhat-mu."""
    if r == 0:
        return sp.Integer(1)
    N = r - 1
    c = [sp.Integer(0)] * (N + 1)         # c = -r * sum_{l=1}^{r-1} (m_l/l) w^l
    for ell in range(1, r):
        c[ell] = -r * d1_norm_moments[ell] / ell
    E = pexp_nozero(c, N)
    return sp.nsimplify((-1) ** (r + 1)) / r * E[N]

# ---------------------------------------------------------------------------
# Matrix builders
# ---------------------------------------------------------------------------
def d_at(dlist, m):
    if m < 0 or m >= len(dlist):
        return sp.Integer(0)
    return dlist[m]

def T_block(coeffs, n, k):
    """[coeffs_{k+j-i}]_{i,j=0}^{n-1}, coeffs indexable, 0 for neg/out-of-range."""
    M = zeros(n, n)
    for i in range(n):
        for j in range(n):
            M[i, j] = d_at(coeffs, k + j - i)
    return M

def Sk(n, k):
    M = zeros(n, n)
    for i in range(n):
        j = i - k
        if 0 <= j < n:
            M[i, j] = sp.Integer(1)
    return M

def cD(coeffs, n, k, p):
    """det(p T + (1-p) S^k) as sympy poly in p."""
    T = T_block(coeffs, n, k)
    S = Sk(n, k)
    M = p * T + (1 - p) * S
    return sp.expand(M.det())

# ===========================================================================
print("=" * 70)
print("B0: dhat_r(mu_f) = d_r / d_1^r   (symbolic, exact rationals)")
print("=" * 70)

symbols_B0 = [
    ("g=1/2, a=[1], b=[2]",        Rational(1, 2), [Rational(1)],            [Rational(2)]),
    ("g=0, a=[1,3], b=[2]",        Rational(0),    [Rational(1), Rational(3)], [Rational(2)]),
    ("g=1, a=[1/2,2], b=[1,3]",    Rational(1),    [Rational(1, 2), Rational(2)], [Rational(1), Rational(3)]),
    ("g=0, a=[], b=[1,2,4]",       Rational(0),    [],                        [Rational(1), Rational(2), Rational(4)]),
]
Ntop = 8
for name, g, al, be in symbols_B0:
    N = Ntop + 4
    d = D_series(g, al, be, N)
    d1 = d[1]
    m = moments(d, N)
    ok_all = True
    for r in range(1, Ntop):
        lhs = dhat(m, r)
        rhs = d[r] / d1 ** r
        diff = simplify(lhs - rhs)
        if diff != 0:
            ok_all = False
            print(f"    r={r}: dhat={lhs}  d_r/d1^r={rhs}  diff={diff}")
    # sanity: d1 = g + sum a + sum b
    d1_formula = g + sum(al) + sum(be)
    check(simplify(d1 - d1_formula) == 0, f"{name}: d1 = g+sum(a)+sum(b)")
    check(ok_all, f"{name}: dhat_r = d_r/d1^r for r=1..{Ntop-1}")

# ===========================================================================
print("=" * 70)
print("B1: Pi^mu_{n,k}(p) = d1^{-k n} * P^f_{n,k}(p)  (same roots, symbolic)")
print("=" * 70)

p = sp.symbols('p')
symbols_B1 = [
    ("nonrational g=1, a=[1], b=[2]",   Rational(1),  [Rational(1)],              [Rational(2)]),
    ("rational  g=0, a=[1,2], b=[1,2,3] (a=2,b=3: below-hook at k=3)",
                                        Rational(0),  [Rational(1), Rational(2)], [Rational(1), Rational(2), Rational(3)]),
    ("self-dualish g=0, a=[1], b=[1]",  Rational(0),  [Rational(1)],              [Rational(1)]),
]
nk_list = [(1, 1), (2, 1), (3, 1), (4, 1), (3, 3), (4, 3), (5, 3)]
for name, g, al, be in symbols_B1:
    N = 12
    d = D_series(g, al, be, N)
    d1 = d[1]
    m = moments(d, N)
    dh = [dhat(m, r) for r in range(N)]        # dhat_r, r=0..N-1
    # cross-check dh == d_r/d1^r
    assert all(simplify(dh[r] - d[r] / d1 ** r) == 0 for r in range(N)), "B0 precheck failed in B1"
    print(f"  symbol: {name}   d1={d1}")
    for (n, k) in nk_list:
        cd_f   = cD(d,  n, k, p)                # det for true d
        cd_mu  = cD(dh, n, k, p)                # det for dhat
        # claim: cd_mu = d1^{-k n} cd_f  (so P and Pi differ by that constant)
        const = d1 ** (-k * n)
        diff = sp.expand(cd_mu - const * cd_f)
        idn = "identically 0" if cd_f == 0 else "nontrivial"
        # structural zeros at p=0 / p=1 for P^f = cd_f / p^k
        Pf = sp.expand(cd_f / p ** k) if cd_f != 0 else sp.Integer(0)
        z0 = (Pf.subs(p, 0) == 0) if cd_f != 0 else None
        z1 = (Pf.subs(p, 1) == 0) if cd_f != 0 else None
        tag = f"  [struct z@0={z0}, z@1={z1}]" if cd_f != 0 else ""
        check(diff == 0, f"    (n={n},k={k}) Pi^mu = d1^(-kn) P^f  [{idn}]{tag}")

# ===========================================================================
print("=" * 70)
print("B2: moment-count.  dhat_r uses m_1..m_{r-1} only;")
print("    T^mu_{n,k} highest index = n+k-1, hence uses m through m_{n+k-2}.")
print("=" * 70)

# Symbolic moments as free symbols; show dhat_r is free of m_r, m_{r+1}, ...
Rmax = 7
msyms = [None] + [sp.symbols(f'm{ell}') for ell in range(1, Rmax + 1)]
for r in range(1, Rmax):
    dr = dhat(msyms, r)                         # uses msyms[1..r-1]
    used = dr.free_symbols
    should_use = set(msyms[1:r]) if r >= 2 else set()
    should_not = set(msyms[r:Rmax + 1])
    check(used.issubset(should_use),
          f"    dhat_{r} depends only on m_1..m_{r-1}  (found {sorted(str(s) for s in used)})")
    if r >= 2:
        check(msyms[r - 1] in used or r == 1,
              f"    dhat_{r} genuinely uses m_{r-1}")
    check(len(used & should_not) == 0,
          f"    dhat_{r} independent of m_{r},m_{r+1},...")

# Highest index in T^mu_{n,k} is n+k-1; that dhat uses moments through m_{n+k-2}.
for (n, k) in [(4, 1), (5, 3), (6, 3)]:
    top_index = n + k - 1
    dtop = dhat(msyms, top_index)
    used = dtop.free_symbols
    top_moment = max((int(str(s)[1:]) for s in used), default=0)
    check(top_moment == n + k - 2,
          f"    (n={n},k={k}) highest dhat index n+k-1={top_index} "
          f"uses top moment m_{top_moment} (expect m_{n+k-2})")

# Perturbation test: change m_{n+k-1}, T^mu_{n,k} must not change;
# change m_{n+k-2}, it must change.
def Tmu_from_moments(msyms, n, k):
    dh = [dhat(msyms, r) for r in range(n + k)]
    return T_block(dh, n, k)

for (n, k) in [(4, 1), (5, 3)]:
    base = Tmu_from_moments(msyms, n, k)
    # perturb m_{n+k-1}: replace symbol by symbol+1
    pert_hi = base.subs(msyms[n + k - 1], msyms[n + k - 1] + 1)
    check(simplify(base - pert_hi) == zeros(n, n),
          f"    (n={n},k={k}) T^mu unchanged when m_{n+k-1} perturbed")
    pert_lo = base.subs(msyms[n + k - 2], msyms[n + k - 2] + 1)
    check(simplify(base - pert_lo) != zeros(n, n),
          f"    (n={n},k={k}) T^mu CHANGES when m_{n+k-2} perturbed")

# ===========================================================================
print("=" * 70)
print("B3: ESD(L^mu_f) = roots of P_{n,k} in (0,1)   (numeric, mpmath dps=50)")
print("    full pipeline: moments -> dhat -> T^mu -> K^mu -> L^mu -> ESD")
print("=" * 70)

def to_mp(x):
    return mp.mpf(sp.Rational(x)) if x == int(x) else mp.mpf(str(sp.Rational(x)))

def mp_from_sympy(x):
    return mp.mpf(sp.nsimplify(x).evalf(60))

def mp_matrix_from(coeffs_mp, n, k):
    M = mp.zeros(n, n)
    for i in range(n):
        for j in range(n):
            idx = k + j - i
            M[i, j] = coeffs_mp[idx] if 0 <= idx < len(coeffs_mp) else mp.mpf(0)
    return M

def mp_Sk(n, k):
    M = mp.zeros(n, n)
    for i in range(n):
        j = i - k
        if 0 <= j < n:
            M[i, j] = mp.mpf(1)
    return M

def sorted_real(vals, tol=mp.mpf(10) ** (-20)):
    out = []
    for v in vals:
        vc = mp.mpc(v)
        # keep near-real
        out.append(vc.real)
    return sorted(out)

def top_m_by_magnitude(eigs, m):
    """A=-T^{-1}S^k has rank exactly m=n-k; select the m largest-|.| eigenvalues,
    discarding the k spurious near-zero ones from the rank deficiency."""
    return sorted(eigs, key=lambda z: -abs(mp.mpc(z)))[:m]

def poly_roots_exact(d_exact, n, k):
    """Ground truth: exact real roots in (0,1) of P^f_{n,k}=cD/p^k via sympy
    real-root isolation (robust for clustered/tiny roots), evaluated to 50 digits."""
    pp = sp.symbols('p')
    cd = cD(d_exact, n, k, pp)
    if cd == 0:
        return None
    Pf = sp.expand(cd / pp ** k)
    poly = sp.Poly(Pf, pp)
    if poly.degree() < 1:
        return []
    # closed [0,1]: 𝒯_{n,k} is DEFINED to include structural zeros at 0 and 1,
    # so the comparison target is the full zero multiset of P^f in [0,1].
    out = []
    for r in poly.real_roots():          # exact algebraic reals
        if 0 <= r <= 1:                  # exact comparison on CRootOf
            out.append(mp.mpf(sp.Float(r.evalf(60))))
    return sorted(out)

def roots_via_A_prop(Tm, n, k):
    """prop degree-parity: A=-T^{-1}S^k, top n-k eig lam -> p=lam/(1+lam)."""
    m = n - k
    A = -(Tm ** (-1)) * mp_Sk(n, k)
    E, _ = mp.eig(A)
    top = top_m_by_magnitude(E, m)
    return sorted((mp.mpc(lam) / (1 + mp.mpc(lam))).real for lam in top)

def roots_via_pencil(Tm, n, k):
    """det(p T+(1-p)S^k)=det(S^k+p(T-S^k))=0.  Eigenvalues p of -B^{-1}S^k
    (B=T-S^k); the k zero eigenvalues are the p^k factor, the n-k nonzero
    ones are the roots of P^f."""
    m = n - k
    B = Tm - mp_Sk(n, k)
    E, _ = mp.eig(-(B ** (-1)) * mp_Sk(n, k))   # eigenvalues = p directly
    top = top_m_by_magnitude(E, m)              # discard k spurious ~0 (p^k factor)
    return sorted(mp.mpc(lam).real for lam in top)

def K_block(Tm, n, k):
    """K = (J T^{-1} J)[rows 0..m-1, cols k..n-1], m=n-k."""
    m = n - k
    J = mp.zeros(n, n)
    for i in range(n):
        J[i, i] = mp.mpf((-1) ** i)
    A = J * (Tm ** (-1)) * J
    K = mp.zeros(m, m)
    for a in range(m):          # rows 0..m-1
        for b in range(m):      # cols k..n-1
            K[a, b] = A[a, k + b]
    return K

def esd_L_from_K(K):
    m = K.rows
    L = K * ((mp.eye(m) + K) ** (-1))
    E, _ = mp.eig(L)
    return sorted(mp.mpc(v).real for v in E)

def multiset_close(x, y, tol=mp.mpf(10) ** (-12)):
    if len(x) != len(y):
        return False, mp.mpf('inf')
    err = max(abs(a - b) for a, b in zip(sorted(x), sorted(y)))
    return err < tol, err

# Each symbol carries its own in-scope (n,k): k must be a SURVIVING odd rank
# (nonrational -> all odd k survive; rational with R=max(a,b) -> odd k<R survive,
# k=R is the collapse rank and k>R vanishes, both outside the theorem's scope).
B3_cases = [
    ("nonrational g=1, a=[1], b=[2]  (all odd k survive)",
     Rational(1), [Rational(1)], [Rational(2)], [(3, 1), (4, 1), (5, 1), (5, 3), (6, 3)]),
    ("nonrational g=1/2, a=[1,3], b=[1]  (all odd k survive)",
     Rational(1, 2), [Rational(1), Rational(3)], [Rational(1)], [(3, 1), (4, 1), (5, 1), (5, 3), (6, 3)]),
    ("rational g=0, a=[1,2,4], b=[1]  (R=3; k=1 survives)",
     Rational(0), [Rational(1), Rational(2), Rational(4)], [Rational(1)], [(3, 1), (4, 1), (5, 1)]),
    ("rational g=0, a=[1,2,4,5,6], b=[1]  (R=5; odd k=1,3 survive)",
     Rational(0), [Rational(1), Rational(2), Rational(4), Rational(5), Rational(6)], [Rational(1)],
     [(4, 1), (5, 3), (6, 3)]),
]

for name, g, al, be, B3_nk in B3_cases:
    N = 14
    d = D_series(g, al, be, N)
    d1 = d[1]
    msym = moments(d, N)                              # exact moments
    m_mp = [None] + [mp_from_sympy(msym[ell]) for ell in range(1, N)]
    # true d in mpmath (for building P^f)
    d_mp = [mp_from_sympy(d[i]) for i in range(N)]
    print(f"  symbol: {name}")
    for (n, k) in B3_nk:
        # ---- reconstruct dhat numerically from moments (independent of exact route) ----
        dh_mp = [mp.mpf(1)]
        for r in range(1, n + k):
            # [w^{r-1}] exp(-r sum_{l=1}^{r-1} (m_l/l) w^l)
            Nw = r - 1
            c = [mp.mpf(0)] * (Nw + 1)
            for ell in range(1, r):
                c[ell] = -r * m_mp[ell] / ell
            # exp of series with c[0]=0
            acc = [mp.mpf(0)] * (Nw + 1); acc[0] = mp.mpf(1)
            term = [mp.mpf(0)] * (Nw + 1); term[0] = mp.mpf(1)
            for mm in range(1, Nw + 1):
                nt = [mp.mpf(0)] * (Nw + 1)
                for i2 in range(Nw + 1):
                    if term[i2] == 0:
                        continue
                    for j2 in range(1, Nw + 1 - i2):
                        nt[i2 + j2] += term[i2] * c[j2]
                nt = [x / mm for x in nt]
                term = nt
                acc = [acc[i2] + term[i2] for i2 in range(Nw + 1)]
            dh_r = mp.mpf((-1) ** (r + 1)) / r * acc[Nw]
            dh_mp.append(dh_r)
        # numeric check dhat_r == d_r/d1^r
        d1m = d_mp[1]
        dh_err = max(abs(dh_mp[r] - d_mp[r] / d1m ** r) for r in range(n + k))
        # ---- build blocks ----
        Tmu = mp_matrix_from(dh_mp, n, k)
        Tf  = mp_matrix_from(d_mp, n, k)
        # strictness guard: prop is stated on a strict stratum (det T != 0)
        detTf = mp.det(Tf)
        if abs(detTf) < mp.mpf(10) ** (-30):
            print(f"    (n={n},k={k}) SKIP: non-strict stratum, det T = {mp.nstr(detTf,3)}")
            continue
        # ground truth: exact real roots of P^f_{n,k} in (0,1)
        roots_target = poly_roots_exact([d[i] for i in range(N)], n, k)
        # route 1 (paper's prop): K^mu -> L^mu -> ESD
        Kmu = K_block(Tmu, n, k)
        esd = esd_L_from_K(Kmu)
        okm, err = multiset_close(esd, roots_target)
        # route 2 (independent): prop-A eigenvalues of true block
        ra = roots_via_A_prop(Tf, n, k)
        oka, erra = multiset_close(ra, roots_target)
        # route 3 (independent): direct pencil generalized eigenvalues of true block
        rp = roots_via_pencil(Tf, n, k)
        okp, errp = multiset_close(rp, roots_target)
        check(dh_err < mp.mpf(10) ** (-25),
              f"    (n={n},k={k}) numeric dhat_r=d_r/d1^r (err={mp.nstr(dh_err,3)})")
        check(okm,
              f"    (n={n},k={k}) ESD(L^mu) == exact P^f roots "
              f"[{len(esd)} vs {len(roots_target)}, err={mp.nstr(err,3)}]")
        check(oka and okp,
              f"    (n={n},k={k}) A-route & pencil-route == exact roots "
              f"(err={mp.nstr(erra,3)}, {mp.nstr(errp,3)})")

# ===========================================================================
print("=" * 70)
if FAILURES:
    print(f"{len(FAILURES)} CHECK(S) FAILED:")
    for f in FAILURES:
        print("   -", f)
    sys.exit(1)
else:
    print("ALL CHECKS PASSED")
