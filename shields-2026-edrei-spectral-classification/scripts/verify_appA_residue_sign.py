r"""Paper appendix A (Uniform meromorphic Andréief and residue estimates) -- app:uniform-asymptotics.

Independent checks of four load-bearing anchors.

(1) residue-amplitude sign in eq:root-subset / eq:Asubset / eq:app-A-H
(2) Hankel determinant behind lem:app-higher-confluence-amplitude
(3) edge constant C_{1,+} against the exact Chebyshev unfolding
(4) the shift beta_{1,+} : closed form, tested on Chebyshev (predict 0)

All exact where possible (sympy Rational); mpmath only for root finding.
"""
import sympy as sp
import mpmath as mp

mp.mp.dps = 60
t, p, z, x, eps, lam = sp.symbols('t p z x epsilon lambda', positive=True)

print("=" * 72)
print("(1) RESIDUE AMPLITUDE SIGN")
print("=" * 72)

def staircase(A, C, k, nmax, pval):
    """D_{n,k}(pval) computed directly from the coefficient series."""
    Hp = sp.expand((1 - p) * C + p * A)
    Fp = sp.together(C / Hp).subs(p, pval)
    ser = sp.series(Fp, t, 0, nmax + k + 2).removeO()
    B = [sp.nsimplify(sp.expand(ser).coeff(t, m)) for m in range(nmax + k + 2)]
    out = {}
    for n in range(k, nmax + 1):
        M = sp.Matrix(k, k, lambda i, j: B[n - (i + 1) + (j + 1)])
        out[n] = sp.nsimplify(M.det())
    return out

def rat(q):
    """exact sympy Rational -> full-precision mpf (no float64 detour)."""
    q = sp.Rational(q)
    return mp.mpf(int(q.p)) / mp.mpf(int(q.q))

def root_subset(A, C, k, n, pval, sign_exp):
    """eq:root-subset with prefactor (-1)**sign_exp(k)."""
    Hp = sp.expand(((1 - p) * C + p * A).subs(p, pval))
    poly = sp.Poly(Hp, t)
    zeros = mp.polyroots([rat(cc) for cc in poly.all_coeffs()],
                         maxsteps=400, extraprec=400)
    f = sp.together(A / C)
    fp = sp.lambdify(t, sp.diff(f, t), 'mpmath')
    N = len(zeros)
    import itertools
    tot = mp.mpc(0)
    pv = rat(pval)
    for S in itertools.combinations(range(N), k):
        zs = [zeros[i] for i in S]
        vd = mp.mpc(1)
        for a in range(k):
            for b in range(a + 1, k):
                vd *= (zs[b] - zs[a])
        amp = mp.mpc((-1) ** sign_exp(k)) * vd ** 2
        for zz in zs:
            amp *= zz ** (-k) / (pv * fp(zz))
        R = mp.mpc(1)
        for zz in zs:
            R *= zz
        tot += amp * R ** (-n)
    return tot

A1 = sp.expand((1 - t) * (1 - 2 * t))
C1 = sp.expand(1 + 3 * t)
pval = sp.Rational(2, 5)
old = lambda k: k * (k - 1) // 2
new = lambda k: k * (k + 1) // 2

for k in (1, 2):
    exact = staircase(A1, C1, k, 7, pval)
    for n in (k + 1, k + 3, 6):
        if n not in exact:
            continue
        e = rat(exact[n])
        vo = root_subset(A1, C1, k, n, pval, old)
        vn = root_subset(A1, C1, k, n, pval, new)
        print(f"  k={k} n={n}: exact={mp.nstr(e,12)}  "
              f"(-1)^[k(k-1)/2]={mp.nstr(vo.real,12)}  "
              f"(-1)^[k(k+1)/2]={mp.nstr(vn.real,12)}")
        assert abs(vn - e) < mp.mpf('1e-30') * max(1, abs(e)), \
            f"NEW prefactor failed at k={k}, n={n}"
        if k % 2 == 1:
            assert abs(vo + e) < mp.mpf('1e-30') * max(1, abs(e)), \
                f"OLD prefactor is not exactly -exact at k={k}, n={n}"
print("  => (-1)^{k(k+1)/2} reproduces D_{n,k} exactly; the paper's")
print("     (-1)^{k(k-1)/2} is off by (-1)^k.  ASSERTED.")

print()
print("=" * 72)
print("(2) HANKEL DETERMINANT det[Q(i+j+c)] FOR deg Q = m-1")
print("=" * 72)
c = sp.symbols('c')
for m in range(1, 6):
    co = sp.symbols(f'a0:{m}')          # Q(u) = co[m-1] u^{m-1} + ... + co[0]
    Q = sum(co[i] * sp.Symbol('u') ** i for i in range(m))
    u = sp.Symbol('u')
    M = sp.Matrix(m, m, lambda i, j: Q.subs(u, i + j + c))
    d = sp.factor(sp.expand(M.det()))
    lead = co[m - 1]
    ratio = sp.simplify(d / lead ** m)
    print(f"  m={m}: det = {d}")
    print(f"         det/lead^m = {ratio}")
    assert ratio.free_symbols == set(), "det/lead^m is not a constant"
print("  => det is (nonzero constant) * lead^m, independent of c (hence of n).")
print("     The constant is NOT always +-1: record it or say 'a nonzero")
print("     constant depending only on m'.")

print()
print("=" * 72)
print("(3)+(4) CHEBYSHEV UNFOLDING: EDGE CONSTANT AND SHIFT")
print("=" * 72)
# crossed-factor unfolding, alpha = beta = 1
al, be = 1, 1
f = ((1 - al * t) * (1 - eps * be * t)) / ((1 + be * t) * (1 + eps * al * t))
tau = 1 / sp.sqrt(eps)
h = 2 * sp.sqrt(eps * al * be) / ((al + be) * (1 + eps))
mm = (be + eps * al) / ((al + be) * (1 + eps))
pplus = sp.simplify(mm + h)

f1 = sp.simplify(sp.diff(f, t).subs(t, tau))
print("  f'(tau)                    =", sp.simplify(f1))
assert sp.simplify(f1) == 0

f2 = sp.simplify(sp.diff(f, t, 2).subs(t, tau))
f3 = sp.simplify(sp.diff(f, t, 3).subs(t, tau))

# paper's edge constant, eq:Cpm, without the pi^2/2
Cpaper = sp.simplify(pplus ** 2 * f2 * tau ** 2)
print("  p_+^2 f''(tau) tau^2       =", sp.simplify(Cpaper))
print("  h_eps                      =", sp.simplify(h))
print("  difference                 =", sp.simplify(Cpaper - h))
assert sp.simplify(Cpaper - h) == 0
print("  => C_{1,+} = pi^2 h_eps/2, matching eq:root-upper with C_{1,+} = pi^2 h/2 and beta_{1,+} = 0.  CONFIRMED.")

# candidate closed form for the shift at k = 1 (empty inner cluster)
beta_pred = sp.simplify(1 + tau * f3 / (3 * f2))
print("  1 + tau f'''(tau)/(3f''(tau)) =", sp.simplify(beta_pred))
assert sp.simplify(beta_pred) == 0
print("  => predicted beta_{1,+} = 0, and the exact Chebyshev roots")
print("     p_+-rho_{n,j} = h(1-cos(j pi/n)) = (pi^2 h/2) j^2/n^2 + O(n^-4)")
print("     force beta_{1,+} = 0.  CONFIRMED on the exact family.")
print()
print("ALL CHECKS PASSED")
