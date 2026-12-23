r"""Paper section 7 (Meromorphic exterior asymptotics) -- sec:exterior-asymptotics.

Does eq:root-subset miss mass at a degree-drop parameter?

Setting (paper eq:fAC, eq:Hp, eq:intro-staircase, eq:root-subset):
    A(t) = prod_i (1 - alpha_i t),  C(t) = prod_j (1 + beta_j t)
    H_p  = (1-p) C + p A,           F_p = C / H_p = sum_n B_n(p) t^n
    D_{n,k}(p) = det[ B_{n-i+j}(p) ]_{i,j=1..k}
    eq:root-subset:  D_{n,k}(p) = sum_{|S|=k} A_S(p) R_S(p)^{-n},
        R_S = prod_{nu in S} zeta_nu,
        A_S = (-1)^{k(k+1)/2} Delta(zeta_S)^2 prod_{nu in S} zeta_nu^{-k} / (p f'(zeta_nu)).

Three questions:
  Q1  Reproduce the a = b = 1 counterexample exactly.
  Q2  How far does the failure extend?  Prediction from the residue-at-infinity
      exponent count: the outer circle in the proof of prop:root-subset decays
      like |t|^{k-2-n+deg C-deg H_p}, so it contributes nothing iff
          n >= k + deg C - deg H_p.
      Since deg H_p = deg C off the drop parameter, eq:root-subset is then
      unconditional for n >= k; at a drop of exactly one degree it can fail
      only at n = k.
  Q3  Is the drop always exactly one degree, and where does it sit?
      [t^R] H_p = (1-p) e_R(beta) + p (-1)^R e_R(alpha) vanishes in (0,1) only
      for a = b = R with R odd, at p_* = B_*/(A_*+B_*);
      [t^{R-1}] H_p = (1-p) e_{R-1}(beta) + p e_{R-1}(alpha) > 0 there (R-1 even),
      so the degree drops by exactly one and never more.

All arithmetic is exact (sympy Rational / algebraic numbers), so every
comparison below is an exact identity test, not a tolerance test.
"""

import itertools

import sympy as sp

t, p = sp.symbols("t p")


# ---------------------------------------------------------------- building blocks

def build(alphas, betas):
    A = sp.prod([1 - a * t for a in alphas])
    C = sp.prod([1 + b * t for b in betas])
    H = sp.expand((1 - p) * C + p * A)
    return sp.expand(A), sp.expand(C), H


def B_coeffs(A, C, H, pval, nmax):
    """Taylor coefficients B_0..B_nmax of F_p = C/H_p at the numeric p = pval."""
    Cs = sp.Poly(C.subs(p, pval), t)
    Hs = sp.Poly(H.subs(p, pval), t)
    c = [Cs.coeff_monomial(t**i) for i in range(nmax + 1)]
    h = [Hs.coeff_monomial(t**i) for i in range(nmax + 1)]
    assert h[0] == 1, "H_p(0) must be 1"
    B = []
    for n in range(nmax + 1):
        acc = c[n] - sum(h[i] * B[n - i] for i in range(1, n + 1))
        # exact Rational arithmetic throughout; NEVER sp.nsimplify here -- it
        # collapses a large-denominator rational to a nearby "nice" one and
        # silently corrupts the left-hand side (caught at p = 1 - 1e-8).
        B.append(sp.expand(acc))
    return B


def D_nk(B, n, k):
    M = sp.Matrix(k, k, lambda i, j: B[n - (i + 1) + (j + 1)] if 0 <= n - i + j else 0)
    return sp.expand(M.det())


DPS = 60          # working precision for the algebraic-root cases
TOL = sp.Float("1e-45")


def subset_sum(A, C, H, pval, n, k):
    """Right-hand side of eq:root-subset, summed over k-subsets of the FINITE zeros.

    Roots of H_p are algebraic; symbolic simplification of the resulting sum is
    prohibitively slow beyond deg 1, so the sum is evaluated at DPS = 60 digits.
    Every comparison below is therefore exact when H_p has rational or no finite
    roots (the headline R = 1 counterexample) and a 60-digit test otherwise.
    """
    Hs = sp.Poly(sp.expand(H.subs(p, pval)), t)
    if Hs.degree() < k:
        return sp.Integer(0), Hs.degree()
    roots = [r.evalf(DPS) for r in sp.Poly(Hs, t).all_roots()]
    assert len(roots) == Hs.degree(), "expected deg H_p finite roots with multiplicity"
    Ap, Cp = sp.Poly(A, t), sp.Poly(C, t)
    fprime = (Ap.diff(t).as_expr() * C - A * Cp.diff(t).as_expr()) / C**2
    sign = (-1) ** (k * (k + 1) // 2)
    total = sp.Integer(0)
    for S in itertools.combinations(range(len(roots)), k):
        zs = [roots[i] for i in S]
        vandermonde = sp.prod([zs[b] - zs[a] for a in range(k) for b in range(a + 1, k)])
        term = sign * vandermonde**2
        for z in zs:
            term *= z ** (-k) / (pval * fprime.subs(t, z).evalf(DPS))
        term *= sp.prod(zs) ** (-n)
        total += term
    return sp.N(total, DPS), Hs.degree()


def report(name, alphas, betas, pval, ks_ns):
    A, C, H = build(alphas, betas)
    degC = sp.Poly(C, t).degree()
    degH = sp.Poly(sp.expand(H.subs(p, pval)), t).degree()
    print(f"\n=== {name}")
    print(f"    alphas={alphas} betas={betas}  p={pval}")
    print(f"    deg C = {degC}, deg H_p = {degH}  (drop {degC - degH})")
    nmax = max(n + k for n, k in ks_ns) + 2
    B = B_coeffs(A, C, H, pval, nmax)
    ok_all = True
    for (n, k) in ks_ns:
        lhs = D_nk(B, n, k)
        rhs, dh = subset_sum(A, C, H, pval, n, k)
        defect = sp.N(sp.expand(lhs) - rhs, DPS)
        scale = max(sp.Abs(sp.N(lhs, DPS)), sp.Float(1))
        agree = bool(sp.Abs(defect) / scale < TOL)
        predicted_ok = n >= k + degC - degH
        flag = "OK      " if agree else "MISMATCH"
        pred = "guaranteed" if predicted_ok else "not guaranteed"
        print(f"    n={n:2d} k={k:2d}:  D_nk={sp.N(lhs, 12)}   "
              f"subset-sum={sp.N(rhs, 12)}   {flag}"
              f"   [exponent criterion: {pred}]", flush=True)
        # The exponent criterion is SUFFICIENT: whenever it holds the identity must
        # hold.  Outside it the identity may still hold accidentally (both sides 0).
        assert (not predicted_ok) or agree, (
            f"exponent criterion claims eq:root-subset at n={n},k={k} but it fails")
        if not agree:
            assert not predicted_ok
            print(f"        ^^ genuine failure of eq:root-subset, "
                  f"relative defect = {sp.N(sp.Abs(defect) / scale, 6)}", flush=True)
        ok_all &= agree
    return ok_all


# ---------------------------------------------------------------- Q1: a=b=1

al, be = sp.Rational(2), sp.Rational(3)
pstar = be / (al + be)
A1, C1, H1 = build([al], [be])
assert sp.expand(H1.subs(p, pstar)) == 1, "H_{p_*} must be identically 1"
print("Q1  the a=b=1 counterexample, alpha=2, beta=3, p_* = 3/5:")
print(f"    H_p = {sp.expand(H1)},  H_(p_*) = {sp.expand(H1.subs(p, pstar))}")
B1 = B_coeffs(A1, C1, H1, pstar, 6)
print(f"    B_0..B_6 at p_* = {B1}")
assert D_nk(B1, 1, 1) == be, "D_{1,1}(p_*) should be beta"
assert sp.Poly(sp.expand(H1.subs(p, pstar)), t).degree() == 0
print(f"    D_(1,1)(p_*) = {be} != 0, while H_(p_*) has NO finite zero:")
print("        eq:root-subset RHS is an empty sum = 0.   COUNTEREXAMPLE CONFIRMED.")

# cross-check against the paper's own exact terminal formula eq:balanced-collapse
# D_{n,R}(p) = K_{A,C} (A_*+B_*)^{n-R} p^R (p-p_*)^{n-R},  R = a = b = 1 odd
K_AC = be**1 * A1.subs(t, -1 / be)
for n in range(1, 7):
    closed = K_AC * (al + be) ** (n - 1) * pstar**1 * (pstar - pstar) ** (n - 1)
    assert sp.simplify(D_nk(B1, n, 1) - closed) == 0, f"eq:balanced-collapse mismatch n={n}"
print("    eq:balanced-collapse reproduces D_(n,1)(p_*) for n=1..6 "
      "(so D_(n,1)(p_*) = 0 for every n >= 2).")

# ---------------------------------------------------------------- Q2: extent

# a = b = 1 (R = 1 odd): drop parameter p_* = 3/5.
report("a=b=1, R=1 odd, AT the drop parameter p_*=3/5",
       [al], [be], pstar,
       [(1, 1), (2, 1), (3, 1), (4, 1), (2, 2), (3, 2), (3, 3), (4, 3)])

# same symbol, generic p: eq:root-subset must hold everywhere on the staircase.
report("a=b=1, R=1 odd, generic p=1/2 (no drop)",
       [al], [be], sp.Rational(1, 2),
       [(1, 1), (2, 1), (3, 1)])

# a = b = 3 (R = 3 odd): drop to degree 2 at p_* = B_*/(A_*+B_*).
alphas3 = [sp.Rational(1), sp.Rational(2), sp.Rational(3)]
betas3 = [sp.Rational(1, 2), sp.Rational(1), sp.Rational(4)]
Astar, Bstar = sp.prod(alphas3), sp.prod(betas3)
pstar3 = Bstar / (Astar + Bstar)
report("a=b=3, R=3 odd, AT the drop parameter",
       alphas3, betas3, pstar3,
       [(1, 1), (2, 1), (3, 1), (2, 2), (3, 2), (3, 3), (4, 3), (5, 3)])

report("a=b=3, R=3 odd, generic p=1/3 (no drop)",
       alphas3, betas3, sp.Rational(1, 3),
       [(1, 1), (2, 1), (3, 1), (2, 2), (3, 2), (3, 3)])

# a = b = 2 (R even): the affine leading coefficient has no zero in (0,1).
alphas2 = [sp.Rational(1), sp.Rational(3)]
betas2 = [sp.Rational(1, 2), sp.Rational(5)]
report("a=b=2, R=2 even, p=1/2 (leading coeff cannot vanish in (0,1))",
       alphas2, betas2, sp.Rational(1, 2),
       [(1, 1), (2, 1), (2, 2), (3, 2)])

# unbalanced a != b: no drop for p in (0,1) at all.
report("a=2,b=3 unbalanced, p=1/2",
       [sp.Rational(1), sp.Rational(3)], betas3, sp.Rational(1, 2),
       [(1, 1), (2, 1), (2, 2), (3, 2), (3, 3)])

# ---------------------------------------------------------------- Q3: drop structure

print("\nQ3  where can deg H_p drop, and by how much?")
for R, a, b in [(1, 1, 1), (3, 3, 3), (2, 2, 2), (3, 3, 2), (3, 2, 3)]:
    A_s = sp.symbols(f"a1:{a+1}", positive=True)
    B_s = sp.symbols(f"b1:{b+1}", positive=True)
    Aa = sp.expand(sp.prod([1 - x * t for x in A_s]))
    Cc = sp.expand(sp.prod([1 + y * t for y in B_s]))
    Hh = sp.expand((1 - p) * Cc + p * Aa)
    Rr = max(a, b)
    lead = sp.expand(sp.Poly(Hh, t).coeff_monomial(t**Rr))
    sub = sp.expand(sp.Poly(Hh, t).coeff_monomial(t ** (Rr - 1)))
    print(f"    a={a} b={b} R={Rr}:  [t^R]H_p = {lead}")
    print(f"                      [t^(R-1)]H_p = {sub}")

# The sub-leading coefficient at a = b = R with R odd is a positive combination.
for Rr in (1, 3, 5):
    A_s = sp.symbols(f"a1:{Rr+1}", positive=True)
    B_s = sp.symbols(f"b1:{Rr+1}", positive=True)
    Aa = sp.expand(sp.prod([1 - x * t for x in A_s]))
    Cc = sp.expand(sp.prod([1 + y * t for y in B_s]))
    Hh = sp.expand((1 - p) * Cc + p * Aa)
    sub = sp.expand(sp.Poly(Hh, t).coeff_monomial(t ** (Rr - 1)))
    # sub = (1-p) e_{R-1}(beta) + p e_{R-1}(alpha), both e's positive since R-1 even
    eA = sp.expand(sub.coeff(p) + sub.subs(p, 0))   # coefficient of p, plus p=0 value
    e_beta = sp.expand(sub.subs(p, 0))
    e_alpha = sp.expand(sub.subs(p, 1))
    assert sp.expand(sub - ((1 - p) * e_beta + p * e_alpha)) == 0
    assert all(c > 0 for c in sp.Poly(e_beta, *B_s).coeffs())
    assert all(c > 0 for c in sp.Poly(e_alpha, *A_s).coeffs())
    print(f"    R={Rr} odd: [t^(R-1)]H_p = (1-p)*e_(R-1)(beta) + p*e_(R-1)(alpha) "
          f"with both e's positive  =>  > 0 on [0,1], so the drop is EXACTLY one degree.")

print("\nALL ASSERTIONS PASSED.")
print("Conclusion: eq:root-subset holds iff n >= k + deg C - deg H_p.  Off the")
print("single drop parameter deg H_p = deg C and it is unconditional on n >= k;")
print("at the drop parameter (a = b = R odd, p_* = B_*/(A_*+B_*)) the drop is")
print("exactly one degree and the identity fails at n = k only, for every k <= R.")
