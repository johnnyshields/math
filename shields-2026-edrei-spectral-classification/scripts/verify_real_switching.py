r"""Paper section 7 (Meromorphic exterior asymptotics) -- sec:exterior-asymptotics.

lem:real-switching and thm:riesz.

Checks the fact that removes the finite-sheet extension hypothesis:

    Sigma_k = { z : |t_k(z)| = |t_{k+1}(z)| }  is contained in R,

where t_1(z), t_2(z), ... are the solutions of h(t) = 1 - f(t) = 1/z ordered by
modulus.  The paper's proof is two lines from lem:pick-rigidity (every nonzero
critical point of f is real) and lem:circular-rigidity (equal modulus plus
equal f-value forces equality or conjugation).  This script checks the
conclusion numerically on two nonrational symbols, including the extreme case
gamma > 0 with a = b = 0, where a selected sheet escapes at BOTH structural
endpoints at every rank -- the configuration the dropped hypothesis guarded.

It also checks the Stieltjes identity the new proof of prop:app-L1 runs on,

    int dmu_{n,k}(p)/(z-p) = (1/(n-k)) ( D'_{n,k}/D_{n,k} - k/z ),

which is what makes the normalizing constant L_{n,k} cancel, so that no
information at z in {0, 1, infinity} enters the identification of the limit.

Every printed quantity is asserted.
"""
import mpmath as mp

mp.mp.dps = 40

FAIL = []


def check(name, cond, detail=""):
    print(f"    {'ok  ' if cond else 'FAIL'}  {name}{('  ' + detail) if detail else ''}")
    if not cond:
        FAIL.append(name)


# ---------------------------------------------------------------------------
# A.  f(t) = e^{-t}:  gamma = 1, a = b = 0.  Sheets in closed form:
#     h(t) = 1 - e^{-t} = 1/z  =>  t_m(z) = Log(z/(z-1)) - 2*pi*i*m, m in Z.
# ---------------------------------------------------------------------------
print("=" * 74)
print("A.  f(t) = e^{-t}   (gamma=1, a=b=0: escape at both endpoints, every rank)")
print("=" * 74)


def sheets_exp(z, M=16):
    L = mp.log(z/(z - 1))
    return sorted((L - 2j*mp.pi*m for m in range(-M, M + 1)), key=abs)


ties_off, ties_on, pts = 0, 0, 0
for xi in range(-8, 25):
    for yi in range(-16, 17):
        z = mp.mpc(mp.mpf(xi)/8, mp.mpf(yi)/8)
        if abs(z) < mp.mpf('1e-9') or abs(z - 1) < mp.mpf('1e-9'):
            continue
        pts += 1
        s = sheets_exp(z)
        if any(abs(abs(s[i]) - abs(s[i + 1])) < mp.mpf('1e-25') for i in range(8)):
            if abs(mp.im(z)) < mp.mpf('1e-30'):
                ties_on += 1
            else:
                ties_off += 1
print(f"  grid points scanned: {pts}")
check("no equal-modulus tie off the real axis", ties_off == 0,
      f"(ties off R = {ties_off})")
check("ties do occur on the real axis", ties_on > 0, f"(ties on R = {ties_on})")

# Closed form: a tie needs Im Log(z/(z-1)) in pi*Z, i.e. z/(z-1) real, i.e. z real.
for z in (mp.mpc(2, 1), mp.mpc('0.3', '0.4'), mp.mpc(-1, '0.2'), mp.mpc('0.5', 2)):
    u = z/(z - 1)
    check(f"z/(z-1) non-real at z={mp.nstr(z,4)}",
          abs(mp.im(u)) > mp.mpf('1e-20'), f"Im = {mp.nstr(mp.im(u),4)}")

# ---------------------------------------------------------------------------
# B.  one-sided nonrational:  A(t) = prod_j (1 - t/j^2), C(t) = 1 + t
#     a = infinity, b = 1.  For k > b the selected cluster loses a sheet as
#     z -> 0, which is the configuration the hypothesis covered.
# ---------------------------------------------------------------------------
print()
print("=" * 74)
print("B.  A(t)=prod(1-t/j^2), C(t)=1+t   (a=inf, b=1)")
print("=" * 74)


def h_onesided(t, J=400):
    pr = mp.mpf(1)
    for j in range(1, J + 1):
        pr *= (1 - t/mp.mpf(j)**2)
    return 1 - pr/(1 + t)


def smallest_roots(z, want=6, R=60):
    w = 1/z
    out = []
    for re0 in (mp.mpf(k)/2 for k in range(-40, 121)):
        for im0 in (mp.mpf(0), mp.mpf('0.5'), mp.mpf('-0.5'), mp.mpf(2), mp.mpf(-2)):
            try:
                r = mp.findroot(lambda t: h_onesided(t) - w, mp.mpc(re0, im0),
                                tol=mp.mpf('1e-30'))
            except Exception:
                continue
            if abs(r) > R:
                continue
            if all(abs(r - o) > mp.mpf('1e-12') for o in out):
                out.append(r)
    return sorted(out, key=abs)[:want]


for z in (mp.mpc('0.3', '0.25'), mp.mpc('0.6', '-0.4'), mp.mpc('0.15', '0.5')):
    mods = [abs(r) for r in smallest_roots(z)]
    gaps = [mods[i + 1] - mods[i] for i in range(len(mods) - 1)]
    check(f"distinct moduli at z={mp.nstr(z,5)}", min(gaps) > mp.mpf('1e-10'),
          f"min gap = {mp.nstr(min(gaps),5)}")

# ---------------------------------------------------------------------------
# C.  the Stieltjes identity that makes L_{n,k} cancel.
#     For monic P with zeros rho_j:  P'/P = sum 1/(z-rho_j) = (n-k) S_mu(z).
#     And P = D/(z^k L) gives P'/P = D'/D - k/z, since L is constant in z.
# ---------------------------------------------------------------------------
print()
print("=" * 74)
print("C.  int dmu_{n,k}/(z-p) = (1/(n-k)) ( D'/D - k/z )   [L_{n,k} cancels]")
print("=" * 74)
import sympy as sp

p_, t_ = sp.symbols('p t')
f_rat = sp.simplify((1 - 2*t_)*(1 - t_/3)/((1 + 3*t_/4)*(1 + t_/5)))


def Dnk_poly(n, k):
    ser = sp.series(1/(1 - p_ + p_*f_rat), t_, 0, n + k + 3).removeO()

    def B(m):
        return sp.Integer(0) if m < 0 else sp.expand(ser.coeff(t_, m))
    return sp.expand(sp.Matrix(k, k, lambda i, j: B(n - (i + 1) + (j + 1))).det())


zt = sp.Rational(2) + sp.I
for k in (1, 3):
    for n in (k + 2, k + 3):
        Dexpr = Dnk_poly(n, k)
        Dp = sp.Poly(Dexpr, p_)
        if Dp.degree() < 1:
            continue
        Pk = sp.Poly(sp.simplify(sp.expand(Dexpr/p_**k)), p_)
        m = Pk.degree()
        if m < 1:
            continue
        roots = sp.nroots(Pk, n=30)
        lhs = sum(1/(zt - r) for r in roots)/m
        rhs = (sp.diff(Dexpr, p_)/Dexpr - k/p_).subs(p_, zt)/m
        rel = abs(complex(sp.N(lhs - rhs, 30)))/abs(complex(sp.N(rhs, 30)))
        check(f"k={k}, n={n}: identity at z=2+i", rel < 1e-18,
              f"rel dev = {rel:.2e}, deg = {m}")

print()
print("=" * 74)
if FAIL:
    print(f"FAILED: {FAIL}")
    raise SystemExit(1)
print("ALL ASSERTIONS PASSED")
print("=" * 74)
