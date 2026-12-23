r"""Paper section 3 (The scalar spectral image: moments and reconstruction) -- sec:scalar.

The exact power sums of subsec:scalar-powers, the moments and M-transform of
subsec:scalar-weak, the variance/Moebius defect cor:variance-defect, and the
explicit reconstruction of subsec:scalar-reconstruction.

Definitions (paper normalizations):
  D(z)=exp(gamma z) prod(1+a_i z)/prod(1-b_j z) = sum d_n z^n, d_0=1
  f(t)=D(-t)=exp(-gamma t) prod(1-a_i t)/prod(1+b_j t)
  d_1 = -f'(0) = gamma + sum a_i + sum b_j
  h(t)=1-f(t)=d_1 t + O(t^2);  chi = compositional inverse of h, h(chi(w))=w
  F_p(t)=1/(1-p+p f(t)) = 1/(1 - p h(t)) = sum B_n(p) t^n
  Q_n(p)=B_n(p)/(p d_1^n) monic degree n-1, roots rho_{n,j}
  m_ell = ell-th moment of limiting measure mu_f

All exact rational arithmetic.  Every check is an assert.
"""
import sympy as sp
from sympy import Rational as Rat, Integer, symbols, series, simplify, residue

from verify_pstools import (
    trunc, ps_add, ps_sub, ps_scal, ps_mul, ps_pow_int, ps_deriv, ps_integrate,
    ps_inv, ps_log, ps_exp, ps_compose, ps_reversion, power_sums_from_monic,
)

Z = Integer(0)
ONE = Integer(1)
t, w, u = symbols('t w u')

FAIL = []


def check(name, cond):
    if cond:
        print(f"  [ok] {name}")
    else:
        print(f"  [FAIL] {name}")
        FAIL.append(name)
    assert cond, name


# ---------------------------------------------------------------------------
# Symbol definitions: closed-form f(t) and a coefficient list.
# ---------------------------------------------------------------------------
def f_closed(sym):
    if sym == 'poly':          # pure numerator polynomial, gamma=0
        return (1 - t) * (1 - t / 2)
    if sym == 'rat':           # two-sided rational, NOT Moebius (a=1,b=2)
        return (1 - t) / ((1 + t) * (1 + t / 2))
    if sym == 'gamma':         # gamma>0 transcendental
        return sp.exp(-t) * (1 - t / 2) / (1 + t / 3)
    if sym == 'mobius':        # Moebius family (1-a t)/(1+b t)
        return (1 - t / 2) / (1 + t / 3)
    raise ValueError(sym)


def f_coeffs(sym, N):
    """[t^n] f for n=0..N, exact."""
    fexpr = f_closed(sym)
    s = series(fexpr, t, 0, N + 1).removeO()
    poly = sp.Poly(s, t)
    return [poly.coeff_monomial(t**n) for n in range(N + 1)]


def h_from_f(fc, N):
    h = [Z] * (N + 1)
    for n in range(1, N + 1):
        h[n] = -fc[n]
    return h


def shift_down(a, N):
    """a/t when a[0]==0 (or drop constant)."""
    return [a[i + 1] if i + 1 <= N else Z for i in range(N + 1)]


# ---------------------------------------------------------------------------
# A1 : moments via two independent routes + exact finite power sums + M-transform
# ---------------------------------------------------------------------------
def moments_routeA_toolkit(h, N, L):
    """m_ell = [t^ell] (t/h)^ell  via toolkit."""
    hbar = shift_down(h, N)            # h/t, constant term = d_1
    toh = ps_inv(hbar, N)              # t/h
    out = []
    for ell in range(1, L + 1):
        p = ps_pow_int(toh, ell, N)
        out.append(p[ell])
    return out


def moments_routeB_chi(chi, d1, N, L):
    """m_ell = ell [w^ell] log(d1 chi/w) via toolkit reversion+log."""
    chibar = shift_down(chi, N)        # chi/w, constant term = 1/d1
    d1chibar = ps_scal(d1, chibar, N)  # constant term 1
    lg = ps_log(d1chibar, N)
    return [ell * lg[ell] for ell in range(1, L + 1)]


def moments_routeC_residue(fexpr, L):
    """m_ell = Res_{t=0} dt/(t (1-f)^ell) via sympy (independent)."""
    out = []
    for ell in range(1, L + 1):
        out.append(sp.nsimplify(residue(1 / (t * (1 - fexpr)**ell), t, 0)))
    return out


def moments_routeD_sympy(fexpr, L):
    """m_ell = [t^ell] (t/(1-f))^ell via sympy closed form (independent)."""
    out = []
    for ell in range(1, L + 1):
        g = (t / (1 - fexpr))**ell
        s = series(g, t, 0, ell + 1).removeO()
        out.append(sp.nsimplify(sp.Poly(s, t).coeff_monomial(t**ell)))
    return out


def gamma_corrections(chi, N, L):
    """gamma_ell = -ell [w^ell] log(w chi'/chi);  w chi'/chi = M_f."""
    chibar = shift_down(chi, N)        # chi/w
    chibar_p = ps_deriv(chibar, N)
    Mf = ps_add([ONE] + [Z] * N,
                ps_mul([Z, ONE] + [Z] * (N - 1),
                       ps_mul(chibar_p, ps_inv(chibar, N), N), N), N)
    lg = ps_log(Mf, N)
    gam = [-ell * lg[ell] for ell in range(1, L + 1)]
    return gam, Mf


def B_n_poly(h, n):
    """B_n(p) as list over powers of p (index k = coeff of p^k), k=0..n."""
    Bk = [Z] * (n + 1)
    hk = [ONE] + [Z] * n   # h^0
    for k in range(0, n + 1):
        Bk[k] = hk[n] if n < len(hk) else Z
        hk = ps_mul(hk, h, n)
    return Bk  # B_n(p) = sum_k Bk[k] p^k ; Bk[0]=0 for n>=1


def Q_n_coeffs(h, d1, n):
    """Q_n(p)=B_n/(p d1^n) as list c[0..n-1], monic (c[n-1]=1)."""
    Bk = B_n_poly(h, n)
    assert Bk[0] == 0, "B_n must be divisible by p"
    c = [Bk[k + 1] / d1**n for k in range(n)]  # coeff of p^k in Q_n
    return c


def run_A1():
    print("\n=== A1: moments, power sums, M-transform ===")
    N = 14
    L = 7
    for sym in ['poly', 'rat', 'gamma', 'mobius']:
        print(f"-- symbol '{sym}'")
        fexpr = f_closed(sym)
        fc = f_coeffs(sym, N)
        assert fc[0] == 1
        h = h_from_f(fc, N)
        d1 = h[1]
        chi = ps_reversion(h, N)
        # chi(w) = w/d1 + O(w^2)
        check(f"[{sym}] chi'(0)=1/d1", chi[1] == ONE / d1)
        # verify chi is inverse of h
        comp = ps_compose(h, chi, N)
        check(f"[{sym}] h(chi(w))=w", comp[:3] == [Z, ONE, Z] and all(comp[i] == 0 for i in range(2, N + 1)))

        mA = moments_routeA_toolkit(h, N, L)
        mB = moments_routeB_chi(chi, d1, N, L)
        mC = moments_routeC_residue(fexpr, L)
        mD = moments_routeD_sympy(fexpr, L)
        for ell in range(1, L + 1):
            a, b, c, d = mA[ell - 1], mB[ell - 1], mC[ell - 1], mD[ell - 1]
            check(f"[{sym}] m_{ell}: routeA==routeB", simplify(a - b) == 0)
            check(f"[{sym}] m_{ell}: routeA==routeC(residue)", simplify(a - c) == 0)
            check(f"[{sym}] m_{ell}: routeA==routeD(sympy)", simplify(a - d) == 0)

        # M-transform: M_f(w) = sum_{ell>=0} m_ell w^ell (m_0=1) = w chi'/chi
        gam, Mf = gamma_corrections(chi, N, L)
        check(f"[{sym}] M_f[0]=1 (m_0)", Mf[0] == 1)
        for ell in range(1, L + 1):
            check(f"[{sym}] M_f[{ell}]=m_{ell}", simplify(Mf[ell] - mA[ell - 1]) == 0)

        # exact finite power sums: sum_j rho^ell = n m_ell + gamma_ell for ell<=n
        for n in [3, 5, 8, 11]:
            c = Q_n_coeffs(h, d1, n)
            check(f"[{sym}] Q_{n} monic", c[n - 1] == 1)
            check(f"[{sym}] Q_{n}(0)=(-1)^(n+1) d_n/d1^n",
                  simplify(c[0] - (-1)**(n + 1) * ((-1)**n * fc[n]) / d1**n) == 0)
            Lp = min(n, L)
            psums = power_sums_from_monic(c + [ONE], n - 1, Lp)  # degree n-1 monic
            for ell in range(1, Lp + 1):
                lhs = psums[ell - 1]
                rhs = n * mA[ell - 1] + gam[ell - 1]
                check(f"[{sym}] sum rho_{{{n},j}}^{ell} = {n} m_{ell}+gamma_{ell}",
                      simplify(lhs - rhs) == 0)

        # adversarial: identity should generally FAIL for ell = n+1 (hypothesis ell<=n load-bearing)
        n = 4
        c = Q_n_coeffs(h, d1, n)
        psums = power_sums_from_monic(c + [ONE], n - 1, n + 1)
        lhs = psums[n]          # ell=n+1
        rhs = n * mA[n] + gam[n]
        broke = simplify(lhs - rhs) != 0
        print(f"    [info] ell=n+1={n+1}: identity holds? {'no (as expected)' if broke else 'YES (unexpected)'}")


# ---------------------------------------------------------------------------
# A2 : variance and Moebius defect
# ---------------------------------------------------------------------------
def run_A2():
    print("\n=== A2: variance = 2(d2^2 - d1 d3)/d1^4 ===")
    # symbolic in generic d_1,d_2,d_3 via moments m1,m2 in terms of d's
    # m1 = d2/d1^2 ; m2 = ? -- compute from residue form m_k=[t^k](t/h)^k with
    # h_n = (-1)^{n+1} d_n.  Work with generic d1,d2,d3.
    d1s, d2s, d3s = symbols('d1 d2 d3', positive=True)
    Nn = 3
    # h = d1 t - d2 t^2 + d3 t^3 (h_n = (-1)^{n+1} d_n)
    h = [Z, d1s, -d2s, d3s]
    hbar = [d1s, -d2s, d3s, Z]        # h/t
    toh = ps_inv(hbar, Nn)
    m1 = ps_pow_int(toh, 1, Nn)[1]
    m2 = ps_pow_int(toh, 2, Nn)[2]
    var = sp.simplify(m2 - m1**2)
    target = sp.simplify(2 * (d2s**2 - d1s * d3s) / d1s**4)
    check("Var = 2(d2^2-d1 d3)/d1^4  (symbolic in d1,d2,d3)",
          sp.simplify(var - target) == 0)
    check("m1 = d2/d1^2", sp.simplify(m1 - d2s / d1s**2) == 0)

    # Moebius: D=(1+a z)/(1-b z) -> f=(1-a t)/(1+b t); check Var=0
    a, b = symbols('a b', positive=True)
    fmob = (1 - a * t) / (1 + b * t)
    s = series(fmob, t, 0, 4).removeO()
    poly = sp.Poly(s, t)
    fcm = [poly.coeff_monomial(t**n) for n in range(4)]
    hm = [Z] + [-fcm[n] for n in range(1, 4)]
    hbarm = [hm[i + 1] for i in range(3)] + [Z]
    tohm = ps_inv(hbarm, 3)
    m1m = ps_pow_int(tohm, 1, 3)[1]
    m2m = ps_pow_int(tohm, 2, 3)[2]
    check("Moebius: Var(mu_f)=0 exactly", sp.simplify(m2m - m1m**2) == 0)

    # numeric Moebius instance also zero
    fmob2 = (1 - t / 2) / (1 + t / 3)
    s2 = series(fmob2, t, 0, 4).removeO()
    p2 = sp.Poly(s2, t)
    fc2 = [p2.coeff_monomial(t**n) for n in range(4)]
    d1n, d2n, d3n = fc2[1] * (-1), fc2[2], fc2[3] * (-1)
    # d_n = (-1)^n [t^n] f
    d1n = (-1)**1 * fc2[1]; d2n = (-1)**2 * fc2[2]; d3n = (-1)**3 * fc2[3]
    check("Moebius numeric: d2^2 - d1 d3 = 0", sp.simplify(d2n**2 - d1n * d3n) == 0)


# ---------------------------------------------------------------------------
# A3 : explicit reconstruction  Xi_{mu_f}=d1 chi ,  1-Xi^{-1}(u)=f(u/d1)
# ---------------------------------------------------------------------------
def Xi_from_moments(mlist, N):
    """Xi_mu(w)=w exp(sum_{ell>=1} m_ell/ell w^ell)."""
    ex_arg = [Z] * (N + 1)
    for ell in range(1, N + 1):
        if ell - 1 < len(mlist):
            ex_arg[ell] = mlist[ell - 1] / ell
    E = ps_exp(ex_arg, N)
    return ps_mul([Z, ONE] + [Z] * (N - 1), E, N)   # w * E


def run_A3():
    print("\n=== A3: reconstruction Xi=d1 chi ; 1-Xi^{-1}=f(u/d1) ===")
    N = 12
    Lm = N
    for sym in ['poly', 'rat', 'gamma']:
        print(f"-- symbol '{sym}'")
        fc = f_coeffs(sym, N)
        h = h_from_f(fc, N)
        d1 = h[1]
        chi = ps_reversion(h, N)
        mlist = moments_routeA_toolkit(h, N, Lm)
        Xi = Xi_from_moments(mlist, N)
        d1chi = ps_scal(d1, chi, N)
        check(f"[{sym}] Xi_{{mu_f}} = d1 chi (series)",
              all(simplify(Xi[i] - d1chi[i]) == 0 for i in range(N + 1)))
        # eta = Xi^{-1}; 1 - eta(u) should equal f(u/d1)
        eta = ps_reversion(Xi, N)
        fhat = ps_sub([ONE] + [Z] * N, eta, N)   # 1 - eta
        # f(u/d1): substitute t->u/d1 in fc
        f_scaled = [fc[i] / d1**i for i in range(N + 1)]
        check(f"[{sym}] 1 - Xi^{{-1}}(u) = f(u/d1) (series)",
              all(simplify(fhat[i] - f_scaled[i]) == 0 for i in range(N + 1)))


if __name__ == '__main__':
    run_A1()
    run_A2()
    run_A3()
    if FAIL:
        print("\n*** FAILURES:", FAIL)
        raise SystemExit(1)
    print("\nALL CHECKS PASSED")
