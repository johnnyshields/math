r"""Paper section 5.7 (Duality and intrinsic nonlinearity) -- prop:no-Markov.

The explicit pair of symbols the proof of prop:no-Markov names, at k = 3:

  D_1(z) = ((1+z)/(1-z))^k              alpha = (1,1,1), beta = (1,1,1)  -> p_* = 1/2
  D_2(z) = (1+z)^k/((1-2z)(1-z)^{k-1})  alpha = (1,1,1), beta = (2,1,1)  -> p_* = 2/3

Both are rational with a = b = 3 = k (the balanced terminal stratum), so
eq:balanced-collapse applies to each at rank k=3 and gives the point masses
delta_{p_*(D_i)} that drive the contradiction.  The proof needs the terminal
points to differ and the two rank-one measures to be mutually absolutely
continuous on a set of positive measure; this script verifies both.

The rank-one measures mu_{D_i} are approximated by the empirical measure of the
zeros of P_{n,1} = B_n(p)/p at large n (thm:power-sums), and the overlap of
their supports is measured.  Densities are checked to be strictly positive on a
common closed subinterval by counting zeros in subintervals of J.
"""

import mpmath as mp

mp.mp.dps = 60

FAILURES = []


def check(name, cond, detail=""):
    status = "ok  " if cond else "FAIL"
    print(f"  [{status}] {name}" + (f"   {detail}" if detail else ""))
    if not cond:
        FAILURES.append(name)


def h_taylor(alphas, betas, N):
    """Taylor coefficients of h(t) = 1 - f(t), f(t) = prod(1-a t)/prod(1+b t)."""
    num = [mp.mpf(1)] + [mp.mpf(0)] * N
    for a in alphas:
        new = [mp.mpf(0)] * (N + 1)
        for i, ci in enumerate(num):
            if ci == 0:
                continue
            new[i] += ci
            if i + 1 <= N:
                new[i + 1] -= ci * a
        num = new
    # 1/prod(1+b t) by repeated geometric convolution
    den = [mp.mpf(1)] + [mp.mpf(0)] * N
    for b in betas:
        geo = [(-b) ** i for i in range(N + 1)]
        new = [mp.mpf(0)] * (N + 1)
        for i, ci in enumerate(den):
            if ci == 0:
                continue
            for j in range(N + 1 - i):
                new[i + j] += ci * geo[j]
        den = new
    f = [mp.mpf(0)] * (N + 1)
    for i, ci in enumerate(num):
        if ci == 0:
            continue
        for j in range(N + 1 - i):
            f[i + j] += ci * den[j]
    h = [-c for c in f]
    h[0] += 1
    return h


def B_poly(alphas, betas, n):
    """Coefficients of B_n(p) in p: B_n(p) = sum_{l=1}^{n} p^l [t^n] h(t)^l."""
    h = h_taylor(alphas, betas, n)
    # powers of h up to n, truncated at degree n
    coeffs = [mp.mpf(0)] * (n + 1)  # index l -> [t^n] h^l
    cur = [mp.mpf(0)] * (n + 1)
    cur[0] = mp.mpf(1)  # h^0
    for ell in range(1, n + 1):
        new = [mp.mpf(0)] * (n + 1)
        for i, ci in enumerate(cur):
            if ci == 0:
                continue
            for j in range(n + 1 - i):
                if h[j] != 0:
                    new[i + j] += ci * h[j]
        cur = new
        coeffs[ell] = cur[n]
    return coeffs  # coeffs[l] is the coefficient of p^l


def rank_one_zeros(alphas, betas, n):
    """Zeros of P_{n,1}(p) = B_n(p)/p, i.e. of sum_{l>=1} c_l p^{l-1}."""
    c = B_poly(alphas, betas, n)
    poly = [c[ell] for ell in range(1, n + 1)]  # p^0 .. p^{n-1}
    poly = poly[::-1]  # mpmath wants highest first
    while poly and poly[0] == 0:
        poly.pop(0)
    roots = mp.polyroots(poly, maxsteps=200, extraprec=400)
    out = []
    for r in roots:
        rr = mp.mpf(r.real) if hasattr(r, "real") else mp.mpf(r)
        if abs(mp.im(r)) < mp.mpf("1e-25"):
            out.append(rr)
    return sorted(out)


def p_star(alphas, betas):
    A = mp.mpf(1)
    for a in alphas:
        A *= a
    B = mp.mpf(1)
    for b in betas:
        B *= b
    return B / (A + B)


SYMBOLS = {
    "D_1: alpha=(1,1,1), beta=(1,1,1)": ([1, 1, 1], [1, 1, 1]),
    "D_2: alpha=(1,1,1), beta=(2,1,1)": ([1, 1, 1], [2, 1, 1]),
}

N = 60
print("Stratum check: both symbols are rational with a = b = 3 = k")
supports = {}
for label, (al, be) in SYMBOLS.items():
    a, b = len(al), len(be)
    check(f"{label}: a=b=3", a == 3 and b == 3, f"a={a}, b={b}")
    ps = p_star(al, be)
    zeros = rank_one_zeros(al, be, N)
    supports[label] = (zeros, ps)
    print(
        f"       p_* = {mp.nstr(ps, 8)};  {len(zeros)} real zeros of P_{{{N},1}}"
        f" in [{mp.nstr(min(zeros),6)}, {mp.nstr(max(zeros),6)}]"
    )

(l1, l2) = list(SYMBOLS)
z1, ps1 = supports[l1]
z2, ps2 = supports[l2]

print()
print("Requirement 1: the terminal points differ")
check("p_*(D_1) != p_*(D_2)", ps1 != ps2, f"{mp.nstr(ps1,8)} vs {mp.nstr(ps2,8)}")

print()
print("Requirement 2: rank-one measures have positive density on a common interval")
lo = max(min(z1), min(z2))
hi = min(max(z1), max(z2))
check("empirical supports overlap", lo < hi, f"J ~ [{mp.nstr(lo,6)}, {mp.nstr(hi,6)}]")

# Shrink to a safe closed subinterval and require zeros of BOTH families in
# every subinterval of a partition -- evidence of strictly positive density.
pad = (hi - lo) / 10
Jlo, Jhi = lo + pad, hi - pad
M = 8
edges = [Jlo + (Jhi - Jlo) * mp.mpf(i) / M for i in range(M + 1)]
ok_both = True
counts = []
for i in range(M):
    a_, b_ = edges[i], edges[i + 1]
    n1 = sum(1 for z in z1 if a_ <= z <= b_)
    n2 = sum(1 for z in z2 if a_ <= z <= b_)
    counts.append((n1, n2))
    ok_both &= n1 > 0 and n2 > 0
check(
    f"both families put zeros in every one of {M} subintervals of J'",
    ok_both,
    f"J' ~ [{mp.nstr(Jlo,6)}, {mp.nstr(Jhi,6)}], counts (D_1,D_2)={counts}",
)

# The measures must be non-atomic on J' (a.c.), as cor:atomic-compactification
# predicts at rank one below the terminal rank: no zero repeats.
for label, (zz, _) in supports.items():
    inJ = [z for z in zz if Jlo <= z <= Jhi]
    gaps = [inJ[i + 1] - inJ[i] for i in range(len(inJ) - 1)]
    check(
        f"{label}: zeros in J' are simple and spread (no point mass)",
        len(gaps) > 0 and min(gaps) > mp.mpf("1e-12"),
        f"{len(inJ)} zeros, min gap {mp.nstr(min(gaps),4) if gaps else 'n/a'}",
    )

print()
print("Requirement 3: eq:balanced-collapse gives delta_{p_*} at rank k=3")
# At the balanced terminal rank k=a=b=3, P_{n,3} must be a constant multiple of
# (p - p_*)^{n-3}.  Verified via the staircase determinant D_{n,3}(p)/p^3.
import sympy as sp

psym = sp.symbols("p")


def D_nk_sym(alphas, betas, n, k):
    z = sp.symbols("z")
    D = sp.prod([1 + sp.Integer(a) * z for a in alphas]) / sp.prod(
        [1 - sp.Integer(b) * z for b in betas]
    )
    ser = sp.series(D, z, 0, n + k + 2).removeO()
    d = [sp.nsimplify(ser.coeff(z, i)) for i in range(n + k + 2)]
    M = sp.zeros(n, n)
    for i in range(n):
        for j in range(n):
            idx = k + j - i
            if idx < 0:
                M[i, j] = 0
            elif idx == 0:
                M[i, j] = 1
            else:
                M[i, j] = psym * d[idx]
    return sp.expand(M.det())


for label, (al, be) in SYMBOLS.items():
    ps = sp.Rational(
        sp.prod([sp.Integer(b) for b in be]),
        sp.prod([sp.Integer(a) for a in al]) + sp.prod([sp.Integer(b) for b in be]),
    )
    ok = True
    for n in (4, 5, 6):
        P = sp.expand(sp.cancel(D_nk_sym(al, be, n, 3) / psym**3))
        roots = sp.roots(sp.Poly(P, psym))
        ok &= roots == {ps: n - 3}
    check(f"{label}: P_(n,3) = const*(p-p_*)^(n-3), p_*={ps}", ok)

print()
print("Requirement 4: D_1 normalizes to the fractional Cayley germ at a = k")
# The proof reads the density of mu_1 off eq:app-fractional-density, which needs
# \what D_1(z) = D_1(z/d_1(D_1)) to be eq:app-fractional-Cayley at a = k.
zsym = sp.symbols("z")
K = 3
al1, be1 = next(v for k_, v in SYMBOLS.items() if k_.startswith("D_1"))
D1 = sp.prod([1 + sp.Integer(a) * zsym for a in al1]) / sp.prod(
    [1 - sp.Integer(b) * zsym for b in be1]
)
d1_D1 = sp.diff(D1, zsym).subs(zsym, 0)          # d_1 = gamma + sum alpha + sum beta
check("d_1(D_1) = 2k", sp.simplify(d1_D1 - 2 * K) == 0, f"d_1={d1_D1}")
germ = ((1 + zsym / (2 * K)) / (1 - zsym / (2 * K))) ** K   # eq:app-fractional-Cayley at a=k
check(
    "\\what D_1(z) = D_1(z/d_1) is eq:app-fractional-Cayley at a = k",
    sp.simplify(D1.subs(zsym, zsym / d1_D1) - germ) == 0,
)

print()
if FAILURES:
    print(f"FAILURES ({len(FAILURES)}): " + "; ".join(FAILURES))
    raise SystemExit(1)
print("Explicit no-Markov pair verified: both requirements hold for k=3.")
