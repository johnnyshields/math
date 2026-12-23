r"""Paper section 5 (The scalar-to-exterior spectral transform) -- sec:scalar-exterior.

Independent cross-derivation of B0 and B1, sharing no code with
verify_functor.py.

  B0: uses sympy series-reversion (sp.series ... .reversion) for chi=h^{-1},
      then the residue identity dhat_r = (-1)^{r+1}/r [w^{r-1}] (w/(d1 chi))^r,
      compared to d_r/d1^r.  This tests eq:dhat-mu independently of the
      exp{-r sum m_l/l w^l} route used in the main script.

  B1: forms T^mu explicitly as the diagonal conjugation d1^{-k} Lam T Lam^{-1}
      (Lam=diag(d1^i)) and checks (a) it equals [d_{k+j-i}/d1^{k+j-i}] entrywise,
      (b) det(p T^mu+(1-p)S^k) = d1^{-kn} det(p T+(1-p)S^k).
"""
import sympy as sp
import sys
z, t, w, p = sp.symbols('z t w p')
fails = 0

def D_series(g, al, be, N):
    D = sp.exp(g * z)
    for a in al:
        D *= (1 + a * z)
    for b in be:
        D /= (1 - b * z)
    ds = sp.series(D, z, 0, N + 1).removeO()
    return [sp.nsimplify(ds.coeff(z, i)) for i in range(N + 1)]

def B0(g, al, be, N=9):
    d = D_series(g, al, be, N)
    d1 = d[1]
    f = sp.series(sum(d[i] * (-t) ** i for i in range(N + 1)), t, 0, N + 1).removeO()
    h = sp.series(1 - f, t, 0, N + 1).removeO()          # h(t)=d1 t - d2 t^2 + ...
    # Reversion chi=h^{-1} manually (triangular, fast): chi=sum c_i w^i, c_1=1/d1.
    c = [sp.Integer(0)] * (N + 1)
    c[1] = sp.Rational(1) / d1
    hc = [h.coeff(t, i) for i in range(N + 1)]            # h_i
    for r in range(2, N + 1):
        # [w^r] h(chi(w)) = 0.  h(chi)=sum_m h_m chi^m.  Coefficient of w^r
        # depends on c_1..c_r with c_r appearing linearly via h_1 c_r.
        chi_known = sum(c[i] * w ** i for i in range(1, r))  # c_r unknown
        expr = sum(hc[m] * (chi_known + sp.Symbol('cr') * w ** r) ** m
                   for m in range(1, N + 1))
        expr = sp.expand(expr)
        target = expr.coeff(w, r)
        cr = sp.solve(sp.Eq(target, 0), sp.Symbol('cr'))[0]
        c[r] = sp.nsimplify(cr)
    chi = sum(c[i] * w ** i for i in range(1, N + 1))
    ok = True
    for r in range(1, 6):
        expr = sp.series((w / (d1 * chi)) ** r, w, 0, r).removeO()
        dhat = sp.nsimplify((-1) ** (r + 1)) / r * sp.expand(expr).coeff(w, r - 1)
        if sp.simplify(dhat - d[r] / d1 ** r) != 0:
            ok = False
            print(f"    r={r}: FAIL dhat={dhat} vs {d[r]/d1**r}")
    return ok, d1

def B1(g, al, be, n, k, N=12):
    d = D_series(g, al, be, N)
    d1 = d[1]
    dat = lambda m: d[m] if 0 <= m < len(d) else sp.Integer(0)
    T = sp.Matrix(n, n, lambda i, j: dat(k + j - i))
    Lam = sp.diag(*[d1 ** i for i in range(n)])
    Tmu = sp.simplify(d1 ** (-k) * Lam * T * Lam.inv())
    entry_ok = all(sp.simplify(Tmu[i, j] - dat(k + j - i) / d1 ** (k + j - i)) == 0
                   for i in range(n) for j in range(n))
    S = sp.Matrix(n, n, lambda i, j: sp.Integer(1) if i - j == k else sp.Integer(0))
    detf = sp.expand((p * T + (1 - p) * S).det())
    detmu = sp.expand((p * Tmu + (1 - p) * S).det())
    ident = sp.expand(detmu - d1 ** (-k * n) * detf) == 0
    return entry_ok, ident

print("B0 independent (series reversion of chi + residue identity):")
for g, al, be in [(sp.Rational(1, 2), [sp.Integer(1)], [sp.Integer(2)]),
                  (sp.Integer(0), [sp.Integer(1), sp.Integer(3)], [sp.Integer(2)]),
                  (sp.Integer(1), [sp.Rational(1, 2), sp.Integer(2)], [sp.Integer(1), sp.Integer(3)])]:
    ok, d1 = B0(g, al, be)
    print(f"  g={g}, a={al}, b={be}: dhat_r == d_r/d1^r for r=1..5 -> {ok}  (d1={d1})")
    fails += (0 if ok else 1)

print("B1 independent (explicit diagonal conjugation T^mu = d1^-k Lam T Lam^-1):")
for (n, k) in [(3, 1), (4, 3), (5, 3), (6, 3)]:
    eok, iok = B1(sp.Integer(1), [sp.Integer(1)], [sp.Integer(2)], n, k)
    print(f"  g=1,a=[1],b=[2] (n={n},k={k}): T^mu=[d/d1^*] entrywise={eok}, "
          f"Pi=d1^(-kn)*P^f={iok}")
    fails += (0 if (eok and iok) else 1)

print("ALL CHECKS PASSED" if fails == 0 else f"{fails} FAILED")
sys.exit(0 if fails == 0 else 1)
