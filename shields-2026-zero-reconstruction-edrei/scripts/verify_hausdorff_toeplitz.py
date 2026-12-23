r"""Paper section 4.3 (Hausdorff--Toeplitz characterization) -- subsec:scalar-Hausdorff,
and the low-order obstructions of subsec:scalar-loworder.

  dhat_0 = 1
  dhat_r(mu) = ((-1)^{r+1}/r) [w^{r-1}] exp(-r sum_{ell>=1} m_ell/ell w^ell)
  Dhat_mu(z) = sum_r dhat_r z^r = 1 - eta_mu(-z)
  for mu_f:  dhat_r = d_r / d_1^r
  Schur:  S_lambda(mu) = det[ dhat_{lambda_i - i + j} ]_{i,j=1}^r,  dhat_j=0 (j<0)

Low-order obstructions:
  S_(3)   = dhat_3 = (3 m1^2 - m2)/2
  S_(1^3) = (2 - 4 m1 + 3 m1^2 - m2)/2
  two factorization identities; rectangle bounds.
"""
import sympy as sp
from sympy import Rational as Rat, Integer, symbols, series, simplify, Poly, Matrix

from verify_pstools import (
    trunc, ps_add, ps_sub, ps_scal, ps_mul, ps_pow_int, ps_deriv,
    ps_inv, ps_log, ps_exp, ps_compose, ps_reversion,
)

Z = Integer(0)
ONE = Integer(1)
t, w, u, z = symbols('t w u z')
FAIL = []


def check(name, cond):
    print(f"  [{'ok' if cond else 'FAIL'}] {name}")
    if not cond:
        FAIL.append(name)
    assert cond, name


# ---------------------------------------------------------------------------
def dhat_from_moments(mlist, R):
    """dhat[0..R] from the exp formula (mlist[ell-1]=m_ell)."""
    d = [ONE]
    for r in range(1, R + 1):
        Nn = r - 1
        arg = [Z] * (Nn + 1)
        for ell in range(1, Nn + 1):
            arg[ell] = -r * mlist[ell - 1] / ell
        E = ps_exp(arg, Nn)
        d.append((-1)**(r + 1) * E[Nn] / r)
    return d


def schur_det(dget, lam):
    """S_lambda = det[dhat_{lam_i - i + j}], i,j=1..r, r=len(lam)."""
    r = len(lam)
    M = sp.zeros(r, r)
    for i in range(1, r + 1):
        for j in range(1, r + 1):
            idx = lam[i - 1] - i + j
            M[i - 1, j - 1] = dget(idx)
    return M.det()


def dget_from_list(dlist):
    def g(k):
        if k < 0:
            return Z
        if k == 0:
            return ONE
        return dlist[k] if k < len(dlist) else Z
    return g


# symbol builders
def f_coeffs_from_params(gamma, alphas, betas, N):
    e = sp.exp(-gamma * t)
    for a in alphas:
        e *= (1 - a * t)
    for b in betas:
        e /= (1 + b * t)
    s = series(e, t, 0, N + 1).removeO()
    P = Poly(s, t)
    return [P.coeff_monomial(t**n) for n in range(N + 1)]


def moments_of_symbol(fc, N, L):
    h = [Z] + [-fc[n] for n in range(1, N + 1)]
    hbar = [h[i + 1] if i + 1 <= N else Z for i in range(N + 1)]
    toh = ps_inv(hbar, N)
    return [ps_pow_int(toh, ell, N)[ell] for ell in range(1, L + 1)], h


SYMBOLS = {
    'poly':   (Rat(0), [Rat(1), Rat(1, 2)], []),
    'rat':    (Rat(0), [Rat(1)], [Rat(1), Rat(1, 2)]),
    'gamma':  (Rat(1), [Rat(1, 2)], [Rat(1, 3)]),
    'repeat': (Rat(1, 5), [Rat(1, 2), Rat(1, 2)], [Rat(1, 3)]),
}


def run_A5():
    print("\n=== A5: Hausdorff-Toeplitz reconstruction ===")
    N = 12
    R = 6
    for name, (g, al, be) in SYMBOLS.items():
        print(f"-- symbol '{name}'")
        fc = f_coeffs_from_params(g, al, be, N)
        d1 = (-1)**1 * fc[1]            # d_n = (-1)^n [t^n] f  -> d_1 = -[t^1]f
        # d_r = (-1)^r [t^r] f
        dr = [(-1)**r * fc[r] for r in range(N + 1)]
        mlist, h = moments_of_symbol(fc, N, N)
        dhat = dhat_from_moments(mlist, R)
        # dhat_r = d_r/d_1^r
        for r in range(0, R + 1):
            check(f"[{name}] dhat_{r} = d_{r}/d1^{r}",
                  simplify(dhat[r] - dr[r] / d1**r) == 0)
        # Dhat_mu(z) = 1 - eta_mu(-z)
        ex = [Z] * (N + 1)
        for ell in range(1, N + 1):
            ex[ell] = mlist[ell - 1] / ell
        Xi = ps_mul([Z, ONE] + [Z] * (N - 1), ps_exp(ex, N), N)
        eta = ps_reversion(Xi, N)
        eta_negz = [eta[i] * (-1)**i for i in range(N + 1)]   # eta(-z)
        Dhat = ps_sub([ONE] + [Z] * N, eta_negz, N)           # 1 - eta(-z)
        for r in range(0, R + 1):
            check(f"[{name}] Dhat[{r}] = dhat_{r}", simplify(Dhat[r] - dhat[r]) == 0)

        # genuine Edrei -> all sampled Schur determinants >= 0
        dget = dget_from_list(dhat)
        partitions = [[3], [2, 1], [1, 1, 1], [2, 2], [3, 1], [2, 1, 1], [4], [3, 2]]
        for lam in partitions:
            val = simplify(schur_det(dget, lam))
            check(f"[{name}] S_{lam} >= 0", sp.nsimplify(val) >= 0)


def run_A5_jacobitrudi():
    print("\n=== A5: Jacobi-Trudi determinant == Toeplitz minor (identity) ===")
    # generic dhat symbols
    D = symbols('D0:10')  # D0..D9 as generic hat-d's, D0=1 enforced
    def dget(k):
        if k < 0:
            return Z
        if k == 0:
            return ONE
        return D[k]
    # bi-infinite Toeplitz T[b,c] = dhat_{c-b}; minor rows b_i=i-lam_i, cols c_j=j
    for lam in [[3], [2, 1], [1, 1, 1], [2, 2], [3, 1]]:
        r = len(lam)
        # straight Schur via Jacobi-Trudi
        S = schur_det(dget, lam)
        # Toeplitz minor: rows b_i = i - lam_i (i=1..r), cols c_j = j
        M = sp.zeros(r, r)
        for i in range(1, r + 1):
            for j in range(1, r + 1):
                M[i - 1, j - 1] = dget(j - (i - lam[i - 1]))
        minor = M.det()
        check(f"JacobiTrudi S_{lam} == Toeplitz minor", simplify(S - minor) == 0)

    # one skew Schur = nonneg-integer combo of straight Schur (LR), e.g. s_{(2,1)/(1)}=s_(2)+s_(1,1)
    # verify via Toeplitz minor with shifted rows/cols
    # s_{lambda/mu} minor: rows b_i = i - lam_i, cols c_j = j - mu_j
    def skew_minor(lam, mu):
        r = len(lam)
        mu = mu + [0] * (r - len(mu))
        M = sp.zeros(r, r)
        for i in range(1, r + 1):
            for j in range(1, r + 1):
                M[i - 1, j - 1] = dget((j - mu[j - 1]) - (i - lam[i - 1]))
        return M.det()
    skew = simplify(skew_minor([2, 1], [1]))
    straight = simplify(schur_det(dget, [2]) + schur_det(dget, [1, 1]))
    check("s_{(2,1)/(1)} == s_(2)+s_(1,1)  (nonneg straight-Schur expansion)",
          simplify(skew - straight) == 0)


def run_A6():
    print("\n=== A6: low-order obstructions ===")
    a, b, c = symbols('a b c')   # a=m1, b=m2, c=m3
    m1, m2, m3 = a, b, c
    mlist = [m1, m2, m3]
    dhat = dhat_from_moments(mlist, 3)
    check("dhat_1 = 1", simplify(dhat[1] - 1) == 0)
    check("dhat_2 = m1", simplify(dhat[2] - m1) == 0)
    check("S_(3) = dhat_3 = (3 m1^2 - m2)/2",
          simplify(dhat[3] - (3 * m1**2 - m2) / 2) == 0)

    dget = dget_from_list(dhat)
    S3 = schur_det(dget, [3])
    S111 = schur_det(dget, [1, 1, 1])
    check("S_(3) determinant == (3 m1^2 - m2)/2", simplify(S3 - (3 * m1**2 - m2) / 2) == 0)
    check("S_(1^3) determinant == (2 - 4 m1 + 3 m1^2 - m2)/2",
          simplify(S111 - (2 - 4 * m1 + 3 * m1**2 - m2) / 2) == 0)

    # ---- the two factorization identities (a=m1,b=m2): ALGEBRAICALLY EXACT ----
    id1_l = (2 * a * b - a**3 - b**2) / (1 - a) - (a**2 - a + b)
    id1_r = (a - b) * (1 + b - 2 * a) / (1 - a)
    check("identity 1 (exact): [..] - (a^2-a+b) = (a-b)(1+b-2a)/(1-a)",
          simplify(id1_l - id1_r) == 0)
    id2_l = (2 * a * b - a**3 - b**2) / (1 - a) - (a * b + b - a**2)
    id2_r = (a**2 - b) * (1 + b - 2 * a) / (1 - a)
    check("identity 2 (exact): [..] - (ab+b-a^2) = (a^2-b)(1+b-2a)/(1-a)",
          simplify(id2_l - id2_r) == 0)
    # reversed identity 2 (the sign-correct form for genuine measures)
    id2rev_l = (a * b + b - a**2) - (2 * a * b - a**3 - b**2) / (1 - a)
    id2rev_r = (b - a**2) * (1 + b - 2 * a) / (1 - a)
    check("identity 2 reversed (exact): (ab+b-a^2) - [..] = (b-a^2)(1+b-2a)/(1-a)",
          simplify(id2rev_l - id2rev_r) == 0)

    # ---- genuine Edrei measures: which moment inequalities actually hold ----
    print("  -- moment inequalities for genuine Edrei symbols")
    N = 10
    for name, (g, al, be) in SYMBOLS.items():
        fc = f_coeffs_from_params(g, al, be, N)
        d1 = -fc[1]
        fcn = [fc[i] / d1**i for i in range(N + 1)]   # normalize d1=1
        ml, _ = moments_of_symbol(fcn, N, 3)
        M1, M2, M3 = ml
        # TRUE moment-problem facts
        check(f"[{name}] 0<=m1<=1", 0 <= M1 <= 1)
        check(f"[{name}] variance m2>=m1^2 (TRUE)", sp.nsimplify(M2 - M1**2) >= 0)
        check(f"[{name}] Hausdorff m2<=m1 (TRUE)", sp.nsimplify(M1 - M2) >= 0)
        check(f"[{name}] Hausdorff m2>=2m1-1 (TRUE)", sp.nsimplify(M2 - (2 * M1 - 1)) >= 0)
        check(f"[{name}] Cauchy-Schwarz m3>=m2^2/m1 (TRUE)", sp.nsimplify(M3 - M2**2 / M1) >= 0)
        # genuine first-Schur obstructions (eq:first-Schur-obstruction) hold
        check(f"[{name}] S_(3): 3m1^2-m2 >= 0 (TRUE)", sp.nsimplify(3 * M1**2 - M2) >= 0)
        check(f"[{name}] S_(1^3): 2-4m1+3m1^2-m2 >= 0 (TRUE)",
              sp.nsimplify(2 - 4 * M1 + 3 * M1**2 - M2) >= 0)
        # ---- DISCREPANCY: paper's stated bounds are VIOLATED unless degenerate ----
        # paper writes "b <= a^2" but variance forces b >= a^2, strict for non-Moebius
        if name != 'mobius':
            check(f"[{name}] DISCREPANCY: paper 'm2<=m1^2' is FALSE (m2-m1^2={float(M2-M1**2):.4f}>0)",
                  sp.nsimplify(M2 - M1**2) > 0)
            check(f"[{name}] DISCREPANCY: paper 'm3<=m2^2/m1' is FALSE (m3-m2^2/m1={float(M3-M2**2/M1):.4f}>0)",
                  sp.nsimplify(M3 - M2**2 / M1) > 0)
            # identity-2 RHS as PRINTED is strictly negative -> its '>=0' annotation is wrong
            val = id2_r.subs({a: M1, b: M2})
            check(f"[{name}] DISCREPANCY: identity-2 RHS (a^2-b)(1+b-2a)/(1-a)={float(val):.4f} < 0 "
                  f"(paper claims >=0)", sp.nsimplify(val) < 0)
            # the reversed form is >=0 (the sign-correct statement)
            valr = id2rev_r.subs({a: M1, b: M2})
            check(f"[{name}] reversed identity-2 RHS = {float(valr):.4f} >= 0 (correct form)",
                  sp.nsimplify(valr) >= 0)

    # NON-Edrei probability measure violating the obstruction:
    # mu = (1-e) delta_0 + e delta_1 -> m1=e, m2=e -> 3e^2 - e < 0 for small e
    e = Rat(1, 5)
    M1, M2 = e, e   # m1=m2=e since 0^2=0,1^2=1
    check("non-Edrei (1-e)d0+e d1: valid Hausdorff moments (m1^2<=m2<=m1, m2>=2m1-1)",
          0 <= M1 <= 1 and M1**2 <= M2 <= M1 and M2 >= 2 * M1 - 1)
    check("non-Edrei: 3 m1^2 - m2 < 0 (obstruction fails -> not in image)",
          sp.nsimplify(3 * M1**2 - M2) < 0)
    # its Schur S_(3) is negative
    dhatb = dhat_from_moments([M1, M2, M2**2], 3)  # m3 arbitrary consistent-ish
    check("non-Edrei: S_(3) = dhat_3 < 0", sp.nsimplify(dhatb[3]) < 0)


if __name__ == '__main__':
    run_A5()
    run_A5_jacobitrudi()
    run_A6()
    if FAIL:
        print("\n*** FAILURES:", FAIL)
        raise SystemExit(1)
    print("\nALL CHECKS PASSED")
