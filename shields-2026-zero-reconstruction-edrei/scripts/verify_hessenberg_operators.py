#!/usr/bin/env python3
r"""Paper section 5.4 (subsec:functor-Hessenberg).

Adversarial verification of the matrix realization of the rank-one arrays and of the
transfer block it is compared against -- ALGEBRAIC claims E1 and E2.  Exact sympy
arithmetic with rational parameters.

Definitions (paper):
  D(z)=exp(gamma z) prod_i(1+alpha_i z)/prod_j(1-beta_j z),  f(t)=D(-t),  h=1-f, d1=-f'(0).
  F_p = 1/(1-p+p f) = sum B_n(p) t^n.   Q_n = B_n/(p d1^n) monic deg n-1.
  D_{n,k} = det[c_{k+j-i}]_{i,j=0}^{n-1},  c_0=1, c_m=p d_m (m>=1).   P_{n,k}=D_{n,k}/p^k.
  eq:pencil-matrix : [c_{k+j-i}] = p T_{n,k} + (1-p) S_n^k,  T_{n,k}=[d_{k+j-i}], S_n lower shift.
  hhat(x)=h(x/d1)=x+O(x^2), Lambda_f=1/hhat = 1/x + a_0 + a_1 x + ...
  Hessenberg H_f: first row (a_0,a_1,...), ones on 1st subdiagonal, else 0.
  A_{n,k}=J_n T_{n,k}^{-1} J_n, J_n=diag(1,-1,...), K_{n,k}=A_{n,k}[0..m-1, k..n-1], m=n-k.
  Delta_{n,k}=det T_{n,k}.

E1: Q_{m+1}(p) = det(p I_m - H_f^{[m]}).            [thm:Hessenberg, sec 5.4]
E2: D_{n,k}/p^k = Delta_{n,k} det(p I_m + (-1)^k (1-p) K_{n,k});
    odd k: rho = lambda/(1+lambda) with lambda=eig(K)>0;  even k: lambda/(lambda-1) outside [0,1].
    K_{n,k} strictly totally positive on a strict stratum.
                                                    [thm:transfer, sec 2.3, quoted
                                                     from the classification paper]
"""

import sys
import sympy as sp

t, x, p = sp.symbols('t x p')

FAIL = []
def check(name, cond, detail=""):
    status = "ok" if cond else "FAIL"
    print(f"  [{status}] {name}" + (f"  --  {detail}" if detail else ""))
    if not cond:
        FAIL.append(name)


def f_series(gamma, alphas, betas, order):
    """Exact truncated Taylor series of f(t)=D(-t) to given order (rational coeffs)."""
    s = sp.Integer(1)
    if gamma != 0:
        # exp(-gamma t)
        s = sum((-gamma*t)**n / sp.factorial(n) for n in range(order+1))
    for a in alphas:      # numerator (1 - alpha t)
        s = sp.expand(s*(1 - a*t))
    for b in betas:       # denominator (1 + beta t)^{-1}
        inv = sum((-b*t)**n for n in range(order+1))
        s = sp.expand(s*inv)
    s = sp.series(s, t, 0, order+1).removeO()
    return sp.Poly(s, t)


def d_coeffs(fpoly, order):
    return [fpoly.coeff_monomial(t**n) for n in range(order+1)]


def B_polys(dcoef, nmax):
    """B_n(p): coefficients of F_p=1/(1-p+p f)=1/(1 + p*sum_{m>=1} d_m t^m)."""
    # denominator series g(t) = 1 + p*(d1 t + d2 t^2 + ...)
    g = [sp.Integer(1)] + [p*dcoef[m] for m in range(1, nmax+1)]
    B = [sp.Integer(1)]
    for n in range(1, nmax+1):
        # 1 = (sum B) * g  => B_n = -sum_{j=1}^n g_j B_{n-j}
        val = -sum(g[j]*B[n-j] for j in range(1, n+1))
        B.append(sp.expand(val))
    return B


def Q_polys(B, d1, nmax):
    return [sp.Integer(1)] + [sp.expand(B[n]/(p*d1**n)) for n in range(1, nmax+1)]


def lambda_a_coeffs(fpoly, d1, order):
    """a_0,...,a_{order}: x*Lambda_f(x) = x/hhat(x) = 1 + a_0 x + a_1 x^2 + ...."""
    h = 1 - fpoly.as_expr()
    hhat = h.subs(t, x/d1)
    hhat = sp.series(hhat, x, 0, order+3).removeO()
    g = sp.series(x/hhat, x, 0, order+2).removeO()   # = 1 + a_0 x + a_1 x^2 + ...
    gp = sp.Poly(g, x)
    return [gp.coeff_monomial(x**(i+1)) for i in range(order+1)]


def hessenberg_section(a, m):
    """Leading m x m section of H_f: H[i][j]=a_{j-i}, a_{-1}=1, a_{<-1}=0."""
    M = sp.zeros(m, m)
    for i in range(m):
        for j in range(m):
            d = j - i
            if d == -1:
                M[i, j] = sp.Integer(1)
            elif d >= 0:
                M[i, j] = a[d]
    return M


# ---------------------------------------------------------------------------
print("="*78)
print("E1  Toeplitz-Hessenberg realization:  Q_{m+1}(p) = det(p I_m - H_f^{[m]})")
print("="*78)

E1_symbols = [
    ("gamma=1, a=[1/2], b=[1/3]", sp.Integer(1), [sp.Rational(1,2)], [sp.Rational(1,3)]),
    ("gamma=0, a=[1], b=[1,2]",  sp.Integer(0), [sp.Integer(1)],    [sp.Integer(1), sp.Integer(2)]),
    ("gamma=1/2, a=[1,1/3], b=[2/5]", sp.Rational(1,2), [sp.Integer(1), sp.Rational(1,3)], [sp.Rational(2,5)]),
]
MMAX = 5
for label, gamma, alphas, betas in E1_symbols:
    order = MMAX + 2
    fp = f_series(gamma, alphas, betas, order)
    dcoef = d_coeffs(fp, order)
    d1 = -dcoef[1]  # d1 = -f'(0); f = sum d_n t^n so f'(0)=d_1coeff
    # careful: f(t)=sum d_n t^n, d1 here is coefficient d_1 of f. -f'(0) = -d_1.
    d1 = -dcoef[1]
    B = B_polys(dcoef, MMAX+1)
    Q = Q_polys(B, d1, MMAX+1)
    a = lambda_a_coeffs(fp, d1, MMAX+1)
    print(f"\nSymbol: {label}   (d1 = {d1})")
    for m in range(1, MMAX+1):
        H = hessenberg_section(a, m)
        charpoly = sp.expand((p*sp.eye(m) - H).det())
        diff = sp.expand(charpoly - Q[m+1])
        check(f"  m={m}: det(pI-H^[m]) == Q_{m+1}", diff == 0,
              f"deg={sp.Poly(Q[m+1],p).degree()}")

# ---------------------------------------------------------------------------
print("\n"+"="*78)
print("E2  Oscillatory exterior transfer matrix")
print("="*78)
print("NOTE: T_{n,k}=[d_{k+j-i}] uses SYMBOL coefficients d_n of D(z)=sum d_n z^n")
print("      (nonnegative, Polya-frequency), NOT the alternating coeffs of f(t).")

def D_series(gamma, alphas, betas, order):
    """Exact truncated Taylor series of the SYMBOL D(z)=exp(gamma z)prod(1+a z)/prod(1-b z)."""
    s = sp.Integer(1)
    if gamma != 0:
        s = sum((gamma*x)**n / sp.factorial(n) for n in range(order+1))
    for a in alphas:      # numerator (1 + alpha z)
        s = sp.expand(s*(1 + a*x))
    for b in betas:       # denominator (1 - beta z)^{-1}
        inv = sum((b*x)**n for n in range(order+1))
        s = sp.expand(s*inv)
    s = sp.series(s, x, 0, order+1).removeO()
    sp_ = sp.Poly(s, x)
    return [sp_.coeff_monomial(x**n) for n in range(order+1)]

def build_matrices(dsym, n, k):
    """T_{n,k}=[d_{k+j-i}], S_n^k lower shift^k, pencil C=[c_{k+j-i}]=pT+(1-p)S^k.
    dsym are SYMBOL coefficients d_n (nonnegative)."""
    def dd(idx):
        return dsym[idx] if 0 <= idx < len(dsym) else sp.Integer(0)
    T = sp.zeros(n, n); Sk = sp.zeros(n, n); C = sp.zeros(n, n)
    for i in range(n):
        for j in range(n):
            idx = k + j - i
            T[i, j] = dd(idx)
            if i == j + k:
                Sk[i, j] = sp.Integer(1)
            if idx == 0:
                C[i, j] = sp.Integer(1)
            elif idx > 0:
                C[i, j] = p*dd(idx)
    return T, Sk, C

def B_staircase(dphi, n, k):
    """D_{n,k} via the F_p-coefficient form det[B_{n-i+j}]_{i,j=1}^k (dual Jacobi-Trudi),
    B from F_p=1/(1+p sum_{m>=1} phi_m t^m), phi = coeffs of f(t)."""
    B = B_polys(dphi, n + k)
    def BB(idx):
        return B[idx] if 0 <= idx < len(B) else sp.Integer(0)
    M = sp.Matrix(k, k, lambda i, j: BB(n - (i+1) + (j+1)))
    return sp.expand(M.det())

def minor_signs(Mrat, sizes):
    """Classify minors of orders in `sizes` as negative / zero / positive (exact)."""
    import itertools
    m = Mrat.rows
    neg = []; zero = []; pos = 0; tested = 0
    for r in sizes:
        for R in itertools.combinations(range(m), r):
            for Cc in itertools.combinations(range(m), r):
                minor = Mrat[list(R), list(Cc)].det()
                tested += 1
                if minor < 0: neg.append((R, Cc, minor))
                elif minor == 0: zero.append((R, Cc))
                else: pos += 1
    return neg, zero, pos, tested

def is_oscillatory(Mrat):
    """Gantmacher-Krein: TN + nonsingular + positive first off-diagonals => oscillatory,
    and then M^{m-1} is strictly totally positive.  Returns dict of the criteria."""
    m = Mrat.rows
    neg, zero, pos, tested = minor_signs(Mrat, list(range(1, m+1)))
    TN = (len(neg) == 0)
    nonsing = (Mrat.det() != 0)
    offdiag = all(Mrat[i, i+1] > 0 and Mrat[i+1, i] > 0 for i in range(m-1))
    Mpow = Mrat**(m-1)
    negp, zerop, posp, _ = minor_signs(Mpow, list(range(1, m+1)))
    pow_stp = (len(negp) == 0 and len(zerop) == 0)
    return dict(TN=TN, nonsing=nonsing, offdiag=offdiag, pow_stp=pow_stp,
                num_zero_minors=len(zero), tested=tested)

def poly_real_roots(poly_expr, var, dps=40):
    """High-precision real roots via mpmath on the exact (rational) polynomial."""
    import mpmath as mpm
    P = sp.Poly(poly_expr, var)
    coeffs = [mpm.mpf(sp.Rational(c).p)/mpm.mpf(sp.Rational(c).q) for c in P.all_coeffs()]
    with mpm.workdps(dps):
        rts = mpm.polyroots([mpm.mpf(c) for c in coeffs], maxsteps=200, extraprec=200)
    out = []
    for r in rts:
        if abs(mpm.im(r)) < mpm.mpf(10)**(-dps//2):
            out.append(mpm.re(r))
    return sorted(out)

# strict stratum: gamma>0 makes every rank strict for all n
gamma, alphas, betas = sp.Integer(1), [sp.Rational(1,2)], [sp.Rational(1,3)]
order = 16
fp = f_series(gamma, alphas, betas, order)
dphi = d_coeffs(fp, order)                 # coeffs of f(t)  (alternating)
dsym = D_series(gamma, alphas, betas, order)  # coeffs of D(z) (nonnegative)
# sanity: symbol d_n = (-1)^n * phi_n
check("symbol/f-coeff relation d_n=(-1)^n phi_n",
      all(sp.expand(dsym[n] - (-1)**n*dphi[n]) == 0 for n in range(order+1)))
check("symbol coeffs d_n >= 0 (Polya-frequency)", all(dsym[n] >= 0 for n in range(order+1)))

import mpmath as mpm
mpm.mp.dps = 50

E2_cases = [(5,1),(7,1),(6,2),(7,3)]
for (n,k) in E2_cases:
    m = n - k
    T, Sk, C = build_matrices(dsym, n, k)
    Delta = T.det()
    Dnk = sp.expand(C.det())          # = det(pT+(1-p)S^k) by eq:pencil-matrix
    check(f"n={n},k={k}: [c]==pT+(1-p)S^k", sp.expand(C - (p*T + (1-p)*Sk)) == sp.zeros(n,n))
    # cross-check symbol staircase == B_n staircase (dual Jacobi-Trudi)
    check(f"n={n},k={k}: det[c_{{k+j-i}}] == det[B_{{n-i+j}}] (dual JT)",
          sp.expand(Dnk - B_staircase(dphi, n, k)) == 0)
    check(f"n={n},k={k}: Delta_{{n,k}}=det T_{{n,k}} > 0 (strict stratum)", Delta > 0)
    Tinv = T.inv()
    J = sp.diag(*[(-1)**i for i in range(n)])
    A = J*Tinv*J
    K = A[0:m, k:n]                   # rows 0..m-1, cols k..n-1
    # (i) determinant identity  D_{n,k}/p^k == Delta det(pI+(-1)^k(1-p)K)
    lhs = sp.expand(sp.cancel(Dnk/p**k))
    rhs = sp.expand(Delta * (p*sp.eye(m) + (-1)**k*(1-p)*K).det())
    check(f"n={n},k={k}: D_{{n,k}}/p^k == Delta*det(pI+(-1)^k(1-p)K) [exact poly in p]",
          sp.expand(lhs - rhs) == 0)
    check(f"n={n},k={k}: p^k | D_{{n,k}} exactly (deg P_{{n,k}}={m})",
          sp.rem(Dnk, p**k, p) == 0 and sp.Poly(lhs, p).degree() == m)
    # (ii) K oscillatory (proof's actual conclusion).  Paper STATES "strictly totally
    # positive" -- verify that stronger claim too and flag it when it fails.
    osc = is_oscillatory(K)
    check(f"n={n},k={k}: K oscillatory (TN + nonsingular + positive off-diagonals)",
          osc['TN'] and osc['nonsing'] and osc['offdiag'],
          f"TN={osc['TN']} nonsing={osc['nonsing']} offdiag={osc['offdiag']}")
    check(f"n={n},k={k}: K^(m-1) strictly totally positive (oscillatory power)",
          osc['pow_stp'])
    neg, zero, pos, tested = minor_signs(K, list(range(1, m+1)))
    K_stp = (len(neg) == 0 and len(zero) == 0)
    tag = "OK (matches literal statement)" if K_stp else \
          f"OVERCLAIM: K has {len(zero)} ZERO minors -> only oscillatory, not STP"
    print(f"       [note] n={n},k={k}: K itself strictly-TP? {K_stp}  "
          f"({tested} minors: {pos} pos / {len(zero)} zero / {len(neg)} neg) -- {tag}")
    # (iii) eigenvalues of K -> parameter zeros; match roots of P_{n,k}
    charK = sp.expand(K.charpoly(sp.Symbol('lam')).as_expr())
    eigs = poly_real_roots(charK, sp.Symbol('lam'), dps=40)
    proots = poly_real_roots(lhs, p, dps=40)
    if k % 2 == 1:
        posl = [l for l in eigs if l > 0]
        check(f"n={n},k={k} (odd): all eig(K) > 0", len(posl) == m,
              f"eigs={[float(e) for e in eigs]}")
        mapped = sorted([l/(1+l) for l in eigs])
        check(f"n={n},k={k} (odd): logistic map lambda/(1+lambda) in (0,1)",
              all(0 < mv < 1 for mv in mapped))
    else:
        mapped = sorted([l/(l-1) for l in eigs])
        check(f"n={n},k={k} (even): Mobius map lambda/(lambda-1) outside [0,1]",
              all(not (0 <= mv <= 1) for mv in mapped),
              f"vals={[float(v) for v in mapped]}")
        check(f"n={n},k={k} (even): D_{{n,k}}(p)>0 on (0,1)",
              all(sp.Poly(Dnk, p).eval(sp.Rational(qq,10)) > 0 for qq in range(1,10)))
    mapped = sorted(mapped)
    matched = (len(mapped) == len(proots)) and all(
        abs(mapped[i] - proots[i]) < mpm.mpf(10)**(-25) for i in range(len(mapped)))
    check(f"n={n},k={k}: mapped eig(K) == roots of P_{{n,k}} (25-digit)", matched,
          f"eig->p={[round(float(v),7) for v in mapped]}")

# ---------------------------------------------------------------------------
print("\n"+"="*78)
if FAIL:
    print(f"FAILURES ({len(FAIL)}): " + "; ".join(FAIL))
    sys.exit(1)
else:
    print("ALL CHECKS PASSED")
