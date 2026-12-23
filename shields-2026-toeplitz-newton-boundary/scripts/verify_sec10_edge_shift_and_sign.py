r"""Paper section 4 (Möbius collapse and universal point-to-band opening) -- sec:mobius-opening.

Two checks on the edge shift and its sign.
(1) beta_{1,+} = 1 + tau f'''(tau)/(3 f''(tau)) must vanish on the crossed Mobius
    (Chebyshev) family, where thm:chebyshev-unfolding gives p_+-rho_{n,j}
    = eta(1-cos(j pi/n)) = C j^2/n^2 + O(n^-4) exactly, i.e. beta = 0.
    Also C_{1,+} = (pi^2/2) p_+^2 f''(tau) tau^2 must equal pi^2 eta/2.
(2) Root-subset amplitude sign: (-1)^{k(k-1)/2} (paper) vs (-1)^{k(k+1)/2}, at k=1,3.
(3) Even-rank staircase positivity on a hook-truncated rational stratum.
"""
import sympy as sp

al, be, ep, t, p = sp.symbols('alpha beta epsilon t p', positive=True)

print("="*72); print("(1) Chebyshev / crossed-Mobius family")
f = (1-al*t)*(1-ep*be*t)/((1+be*t)*(1+ep*al*t))
tau = 1/sp.sqrt(ep*al*be)
f2 = sp.diff(f,t,2); f3 = sp.diff(f,t,3)
f2t = sp.simplify(f2.subs(t,tau)); f3t = sp.simplify(f3.subs(t,tau))
beta1 = sp.simplify(1 + tau*f3t/(3*f2t))
print("  beta_{1,+} = 1 + tau f'''/(3f'') =", sp.simplify(sp.radsimp(beta1)))
assert sp.simplify(beta1) == 0, "beta_{1,+} != 0 on the Chebyshev family"
print("  OK: beta_{1,+} = 0, matching p_+-rho = eta(1-cos(j pi/n)) = C j^2/n^2+O(n^-4).")

m_e = (be+ep*al)/((al+be)*(1+ep)); eta_e = 2*sp.sqrt(ep*al*be)/((al+be)*(1+ep))
pplus = m_e + eta_e
# p_+ must equal 1/(1-f(tau))
print("  1/(1-f(tau)) - (m+eta) =", sp.simplify(1/(1-f.subs(t,tau)) - pplus))
assert sp.simplify(1/(1-f.subs(t,tau)) - pplus) == 0
Cconst = sp.simplify(sp.pi**2/2 * pplus**2 * f2t * tau**2)
print("  C_{1,+} =", sp.simplify(Cconst), "   pi^2 eta/2 =", sp.simplify(sp.pi**2*eta_e/2))
assert sp.simplify(Cconst - sp.pi**2*eta_e/2) == 0
print("  OK: C_{1,+} = pi^2 eta_eps/2, matching cor:Cheb-sinc.")

print("="*72); print("(2) residue-amplitude sign, k=1 and k=3")
def subset_test(Apoly, k, N, nval, pval):
    C = sp.Integer(1)
    H = sp.expand((1-p)*C + p*Apoly)
    ff = Apoly/C
    Bser = sp.series(1/H, t, 0, nval+k+2).removeO()
    B = [sp.simplify(Bser.coeff(t, i)) for i in range(nval+k+2)]
    D = sp.Matrix(k, k, lambda i, j: B[nval-(i+1)+(j+1)]).det()
    D = sp.simplify(D.subs(p, pval))
    roots = sp.Poly(H.subs(p, pval), t).all_roots()
    assert len(roots) == N
    out = {}
    for name, sig in (("(-1)^{k(k-1)/2}", (-1)**(k*(k-1)//2)),
                      ("(-1)^{k(k+1)/2}", (-1)**(k*(k+1)//2))):
        tot = 0
        for S in sp.utilities.iterables.subsets(list(range(N)), k):
            z = [roots[i] for i in S]
            van = sp.prod([(z[b]-z[a])**2 for a in range(k) for b in range(a+1,k)]) if k>1 else 1
            amp = sig*van*sp.prod([z[a]**(-k)/(pval*sp.diff(ff,t).subs(t,z[a])) for a in range(k)])
            tot += amp*sp.prod(z)**(-nval)
        out[name] = sp.nsimplify(sp.N(sp.simplify(tot), 30), rational=False)
    return sp.N(D,30), out

for k, Apoly, N in ((1, (1-t), 1), (1, sp.expand((1-t)*(1-2*t)), 2),
                    (3, sp.expand((1-t)*(1-2*t)*(1-3*t)), 3)):
    pv = sp.Rational(1,3); nv = k+3
    D, out = subset_test(Apoly, k, N, nv, pv)
    print(f"  k={k}, a={N}, n={nv}, p=1/3:  exact D_(n,k) = {D}")
    for nm, v in out.items():
        ok = abs(complex(v) - complex(D)) < 1e-18
        print(f"     {nm:>18} -> {v}   {'MATCH' if ok else 'MISMATCH'}")

print("="*72); print("(3) even-rank positivity on a hook-truncated rational stratum (a=1,b=3)")
A1 = (1 - t)
C1 = sp.expand((1+t)*(1+2*t)*(1+3*t))
H = sp.expand((1-p)*C1 + p*A1)
d = sp.series(sp.expand(C1.subs(t,-t)/A1.subs(t,-t)) if False else 1, t, 0, 1)  # placeholder
# coefficients d_n of D(z) = (1+alpha z)/prod(1-beta_j z), alpha=1, beta=1,2,3
z = sp.symbols('z')
Dz = (1+z)/((1-z)*(1-2*z)*(1-3*z))
dser = sp.series(Dz, z, 0, 14).removeO()
dc = [sp.simplify(dser.coeff(z,i)) for i in range(14)]
def Delta(n,k):
    return sp.Matrix(n,n, lambda i,j: dc[k+j-i] if 0 <= k+j-i < len(dc) else 0).det()
for n in (2,3,4,5):
    print(f"   Delta_({n},2) = {Delta(n,2)}   (thm:hook predicts 0 for n>b=3)")
# D_{n,2}(p) on (0,1)
Fser = sp.series(C1/H, t, 0, 10).removeO()
Bc = [sp.simplify(sp.expand(Fser.coeff(t,i))) for i in range(10)]
for n in (4,5,6):
    D2 = sp.factor(sp.simplify(sp.Matrix(2,2, lambda i,j: Bc[n-(i+1)+(j+1)]).det()))
    vals = [sp.N(D2.subs(p, sp.Rational(r,20)),20) for r in range(1,20)]
    mn = min(vals)
    print(f"   D_({n},2)(p) min over p=1/20..19/20: {mn}   {'POSITIVE' if mn>0 else 'NOT POSITIVE'}")
    assert mn > 0
print("   OK: even rank 2 <= R=3 is strictly positive on (0,1) even though Delta_(n,2)=0 for n>3.")
print("="*72); print("ALL CHECKS PASSED")
