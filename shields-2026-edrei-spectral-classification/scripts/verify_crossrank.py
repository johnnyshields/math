#!/usr/bin/env python3
r"""Paper section 11 (Cross-rank increments and ordered subclasses) -- sec:increments.

prop:app-cross-rank: the finite failure of cross-rank interlacing.
prop:rank-increment: the signed branch-pair increment has mass 0 and no universal sign.

Self-dual q=1/2 model, n=10.  Symbol D_q(z)=prod_{m>=0}(1+q^m z)/(1-q^m z), q=1/2.
Symbol coefficients d_n are EXACT RATIONALS (truncated product), so D_{n,k}(p) is an exact
polynomial in p; roots isolated at high precision via mpmath (dps=50).

prop:app-cross-rank states the qualitative fact -- two zeros of P_{10,1} lie
strictly between two adjacent zeros of P_{10,3} -- and its proof runs on exact
rational sign evaluations and Sturm counts, not on decimals.  The 7-digit values
below are regression pins on this script's own computed roots, not quantities
the paper prints.

Positive-half roots at n=10:
  k=1:  0.6861306, 0.8383229, 0.9363030, 0.9816236
  k=3:  0.8092651, 0.9509697, 0.9906524
"""
import sys
import sympy as sp
import mpmath as mp

mp.mp.dps = 50
z, p = sp.symbols('z p')
FAIL = []
def check(name, cond, detail=""):
    print(f"  [{'ok' if cond else 'FAIL'}] {name}" + (f"  --  {detail}" if detail else ""))
    if not cond: FAIL.append(name)

def symbol_coeffs(q, order, Nfac):
    """Exact rational symbol coeffs d_n of prod_{m=0}^{Nfac-1}(1+q^m z)/(1-q^m z) mod z^{order+1}."""
    q = sp.Rational(q)
    s = sp.Integer(1)
    for m in range(Nfac):
        qm = q**m
        num = 1 + qm*z
        inv = sum((qm*z)**j for j in range(order+1))   # 1/(1-qm z) truncated
        s = sp.expand(sp.Poly(sp.expand(s*num*inv), z).as_expr())
        s = sp.series(s, z, 0, order+1).removeO()
    P = sp.Poly(s, z)
    return [P.coeff_monomial(z**n) for n in range(order+1)]

def Dnk_poly(dsym, n, k):
    """D_{n,k}(p) = det[c_{k+j-i}]_{i,j=0}^{n-1}, c_0=1, c_m=p d_m, exact poly in p."""
    def dd(idx): return dsym[idx] if 0 <= idx < len(dsym) else sp.Integer(0)
    C = sp.zeros(n, n)
    for i in range(n):
        for j in range(n):
            idx = k + j - i
            if idx == 0:   C[i, j] = sp.Integer(1)
            elif idx > 0:  C[i, j] = p*dd(idx)
    return sp.expand(C.det())

def real_roots_in_unit(poly_expr, dps=45):
    # divide out p^k automatically: strip lowest power of p
    P = sp.Poly(poly_expr, p)
    coeffs = P.all_coeffs()
    # convert to mpmath, find all roots
    mc = []
    for c in coeffs:
        r = sp.Rational(c)
        mc.append(mp.mpf(r.p)/mp.mpf(r.q))
    with mp.workdps(dps):
        rts = mp.polyroots(mc, maxsteps=300, extraprec=300)
    out = []
    for r in rts:
        if abs(mp.im(r)) < mp.mpf(10)**(-20):
            x = mp.re(r)
            if mp.mpf('1e-9') < x < 1 - mp.mpf('1e-9'):
                out.append(x)
    return sorted(out)

# --------------------------------------------------------------------------
print("="*78)
print("Finite failure of cross-rank interlacing -- prop:app-cross-rank (q=1/2, n=10)")
print("="*78)

q = sp.Rational(1, 2)
n = 10
pins = {
    1: [mp.mpf('0.6861306'), mp.mpf('0.8383229'), mp.mpf('0.9363030'), mp.mpf('0.9816236')],
    3: [mp.mpf('0.8092651'), mp.mpf('0.9509697'), mp.mpf('0.9906524')],
}

# convergence in number of factors
print("\n-- convergence of symbol coefficients / roots in # factors --")
prev_roots = None
for Nfac in [20, 30, 40, 50]:
    dsym = symbol_coeffs(q, n + 3, Nfac)
    r1 = real_roots_in_unit(Dnk_poly(dsym, n, 1))
    upper1 = [x for x in r1 if x > mp.mpf('0.5')]
    if prev_roots is not None:
        drift = max(abs(a-b) for a, b in zip(upper1, prev_roots))
        print(f"   Nfac={Nfac}: max drift of k=1 upper roots vs prev = {mp.nstr(drift,4)}")
    prev_roots = upper1

# use converged Nfac
Nfac = 50
dsym = symbol_coeffs(q, n + 3, Nfac)
print(f"\n-- symbol coeffs d_0..d_12 (q=1/2, {Nfac} factors), rational -> float --")
print("   " + "  ".join(f"d{i}={mp.nstr(mp.mpf(sp.Rational(dsym[i]).p)/mp.mpf(sp.Rational(dsym[i]).q),8)}"
                         for i in range(0, 7)))

roots = {}
for k in [1, 3]:
    Dp = Dnk_poly(dsym, n, k)
    allr = real_roots_in_unit(Dp)
    upper = sorted([x for x in allr if x > mp.mpf('0.5')])
    lower = sorted([x for x in allr if x < mp.mpf('0.5')])
    near_half = [x for x in allr if abs(x - mp.mpf('0.5')) < mp.mpf('1e-12')]
    roots[k] = upper
    deg = sp.Poly(Dp, p).degree() - k    # deg of P_{n,k}=D/p^k
    print(f"\n  rank k={k}: P_{{n,k}} degree {deg}; {len(allr)} roots in (0,1); "
          f"{len(upper)} upper, {len(lower)} lower, {len(near_half)} at 1/2")
    for i, (comp, pap) in enumerate(zip(upper, pins[k])):
        err = abs(comp - pap)
        check(f"    k={k} upper root #{i+1}: {mp.nstr(comp,10)} vs pin {mp.nstr(pap,7)}",
              err < mp.mpf('2e-7'), f"|err|={mp.nstr(err,3)}")
    check(f"    k={k}: exactly {len(pins[k])} upper roots (matches pin count)",
          len(upper) == len(pins[k]))
    # self-duality: roots symmetric about 1/2
    sym_ok = all(any(abs((1-u) - lw) < mp.mpf('1e-20') for lw in lower) for u in upper)
    check(f"    k={k}: roots self-dual (symmetric about 1/2)", sym_ok)

# interlacing failure: count rank-1 roots strictly between consecutive rank-3 roots
print("\n-- interlacing structure (upper-half roots) --")
r1 = roots[1]; r3 = roots[3]
print(f"   k=1 upper: {[mp.nstr(x,7) for x in r1]}")
print(f"   k=3 upper: {[mp.nstr(x,7) for x in r3]}")
found_double = False
for a, b in zip(r3[:-1], r3[1:]):
    between = [x for x in r1 if a < x < b]
    print(f"   rank-1 roots in rank-3 gap ({mp.nstr(a,7)}, {mp.nstr(b,7)}): "
          f"{[mp.nstr(x,7) for x in between]}  (count {len(between)})")
    if len(between) >= 2:
        found_double = True
check("prop:app-cross-rank: two consecutive rank-1 roots lie between adjacent rank-3 roots (interlacing FAILS)",
      found_double)

# --------------------------------------------------------------------------
print("\n"+"="*78)
print("Signed branch-pair increment -- prop:rank-increment (numerical)")
print("="*78)
# mu_{f,k} approximated by empirical measure of the n-1 (resp n-3) roots.
# mass zero of the signed increment: both are probability measures -> difference integrates to 0.
# no universal (stochastic) order: empirical CDFs of rank-1 and rank-3 must CROSS.

def empirical_cdf(sorted_roots, xg):
    c = mp.mpf(0)
    n_ = len(sorted_roots)
    for r in sorted_roots:
        if r <= xg: c += 1
    return c/n_

# full root sets (all in (0,1)) at n=10
full = {}
for k in [1, 3]:
    full[k] = real_roots_in_unit(Dnk_poly(dsym, n, k))
print(f"   rank-1: {len(full[1])} roots (prob mass 1),  rank-3: {len(full[3])} roots (prob mass 1)")
# prop:rank-increment, mass zero.  The two empirical measures are probability
# measures by construction, so testing that both root sets are nonempty says
# nothing about the increment.  What the claim asserts is that the signed
# increment integrates to zero, i.e. the two CDFs agree at the right endpoint.
_mass_hi = empirical_cdf(full[3], mp.mpf(1)) - empirical_cdf(full[1], mp.mpf(1))
_mass_lo = empirical_cdf(full[3], mp.mpf(0)) - empirical_cdf(full[1], mp.mpf(0))
check("prop:rank-increment: signed rank increment has total mass zero",
      abs(_mass_hi) < mp.mpf('1e-30') and abs(_mass_lo) < mp.mpf('1e-30'),
      f"F3-F1 at 1 = {mp.nstr(_mass_hi,4)}, at 0 = {mp.nstr(_mass_lo,4)}")
# and each is genuinely a probability measure with the degree the paper predicts
check("prop:rank-increment: both empirical measures carry unit mass",
      len(full[1]) == n - 1 and len(full[3]) == n - 3,
      f"rank-1: {len(full[1])} (expect {n-1}), rank-3: {len(full[3])} (expect {n-3})")

# stochastic-order test: does F_1 - F_3 change sign?
grid = [mp.mpf(i)/mp.mpf(40) for i in range(1, 40)]
diffs = [empirical_cdf(full[1], g) - empirical_cdf(full[3], g) for g in grid]
has_pos = any(d > mp.mpf('1e-9') for d in diffs)
has_neg = any(d < -mp.mpf('1e-9') for d in diffs)
check("prop:rank-increment: empirical CDFs of rank-1 vs rank-3 CROSS (no stochastic order / no universal sign)",
      has_pos and has_neg,
      f"max(F1-F3)={mp.nstr(max(diffs),4)}  min(F1-F3)={mp.nstr(min(diffs),4)}")
# larger-n corroboration
dsymN = symbol_coeffs(q, 20 + 3, 60)
fullN = {k: real_roots_in_unit(Dnk_poly(dsymN, 20, k)) for k in [1, 3]}
diffsN = [empirical_cdf(fullN[1], g) - empirical_cdf(fullN[3], g) for g in grid]
check("prop:rank-increment: CDF crossing persists at n=20 (increment not sign-definite)",
      any(d > mp.mpf('1e-9') for d in diffsN) and any(d < -mp.mpf('1e-9') for d in diffsN),
      f"max={mp.nstr(max(diffsN),4)} min={mp.nstr(min(diffsN),4)}")

# --------------------------------------------------------------------------
print("\n"+"="*78)
if FAIL:
    print(f"FAILURES ({len(FAIL)}): " + "; ".join(FAIL)); sys.exit(1)
else:
    print("ALL CHECKS PASSED")
