r"""Paper appendix B -- prop:app-terminal-factorization, and §10 thm:terminal-rank.

An elementary route to eq:terminal-general that avoids the rectangular
Berele-Regev factorization: the staircase determinant eq:dualJT-main at the
terminal rank R = max(a,b) is an R x R Casorati window of the coefficient
sequence (B_m) of F_p = C/H_p, and that sequence obeys the order-R linear
recurrence carried by the coefficients of H_p,

    sum_{u=0}^{R} h_u B_{m-u} = C_m = 0     for every m > b,   h_u = [t^u] H_p,

exactly (not asymptotically) beyond the degree of C.  For any sequence obeying
such a recurrence with h_0 = 1 the Casoratian W_n = det[B_{n-i+j}]_{i,j=1}^{R}
satisfies a one-step scaling law W_{n+1} = sigma_R h_R W_n.

Part 1 measures sigma_R.  Over the polynomial ring Q[h_1,...,h_R,B_0,...,B_{2R}]
with the recurrence imposed and NOTHING else assumed, the quotient W_{n+1}/W_n is
computed for R = 1,2,3,4 and compared against the two candidate signs (-1)^R and
(-1)^{R-1}.

Part 2 checks that the resulting closed form is the paper's: with the initial
value W_b = K_{A,C} p^b of eq:terminal-resultant, the scaling law reproduces
eq:terminal-general on explicit rational symbols of every shape (a>b, b>a, a=b
with R odd and R even).  D_{n,R} is rebuilt from the generating definition, so
the comparison is against the object eq:dualJT-main defines.

Part 3 checks the three consequences of thm:terminal-rank, the odd-R collapse
eq:balanced-collapse, and the even-R positivity of the affine factor on [0,1].

sympy exact rationals throughout.
"""
import sympy as sp

p = sp.symbols('p')
t = sp.symbols('t')

FAIL = []


def report(name, ok, detail=""):
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f"   {detail}" if detail else ""))
    if not ok:
        FAIL.append(name)


# ----------------------------------------------------------------------------
# Part 1.  The Casoratian scaling law with indeterminate recurrence data.
# ----------------------------------------------------------------------------

def casoratian(Bm, R, n):
    """W_n = det[B_{n-i+j}]_{i,j=1}^{R}, one-based i,j as in eq:dualJT-main."""
    return sp.Matrix(R, R, lambda i, j: Bm(n - (i + 1) + (j + 1))).det()


def measure_sign(R):
    """Free B_0..B_{2R}, free h_1..h_R, recurrence imposed for m > N = R.

    Returns (ratio, W_n) with ratio = W_{n+1}/W_n as a rational function; the
    recurrence is used only through the extension of the sequence past index R.
    """
    h = [sp.Integer(1)] + list(sp.symbols(f'h1:{R + 1}'))     # h_0 = 1
    B = list(sp.symbols(f'B0:{2 * R + 1}'))                   # free through B_{2R}

    # Extend by the recurrence.  With N = R the free block B_0..B_R is
    # unconstrained and every later term is determined.
    seq = list(B[:R + 1])
    while len(seq) < 4 * R + 4:
        m = len(seq)
        seq.append(sp.expand(-sum(h[u] * seq[m - u] for u in range(1, R + 1))))

    def Bm(m):
        return seq[m] if 0 <= m < len(seq) else sp.Integer(0)

    n = R                       # smallest index with the whole window available
    Wn = sp.expand(casoratian(Bm, R, n))
    Wn1 = sp.expand(casoratian(Bm, R, n + 1))
    ratio = sp.simplify(sp.cancel(Wn1 / Wn))
    return ratio, Wn, h[R]


print("=" * 74)
print("Part 1.  Casoratian scaling law  W_{n+1} = sigma_R h_R W_n")
print("=" * 74)
print("  Free B's, free h_1..h_R, h_0 = 1, recurrence imposed for m > R only.")
print()

signs = {}
for R in range(1, 5):
    ratio, Wn, hR = measure_sign(R)
    print(f"  R = {R}:  W_(n+1)/W_n = {ratio}")
    for cand, label in ((sp.Integer(-1) ** R, "(-1)^R"),
                        (sp.Integer(-1) ** (R - 1), "(-1)^(R-1)")):
        if sp.simplify(ratio - cand * hR) == 0:
            signs[R] = label
            break
    else:
        signs[R] = "NEITHER"
    report(f"R = {R}: ratio equals {signs[R]} * h_R", signs[R] != "NEITHER",
           f"measured {ratio}")

print()
print(f"  measured signs: {signs}")
report("sign is (-1)^R for every tested R, i.e. the paper's sign",
       all(v == "(-1)^R" for v in signs.values()))
report("sign is NOT (-1)^(R-1) for any R >= 2",
       all(signs[R] != "(-1)^(R-1)" for R in (2, 3, 4)))


# Additional check: the law must hold at every n past the recurrence threshold,
# not only at the first one.
print()
print("  Persistence past the first index:")
for R in (2, 3):
    h = [sp.Integer(1)] + list(sp.symbols(f'h1:{R + 1}'))
    B = list(sp.symbols(f'B0:{R + 1}'))
    seq = list(B)
    while len(seq) < 6 * R + 6:
        m = len(seq)
        seq.append(sp.expand(-sum(h[u] * seq[m - u] for u in range(1, R + 1))))
    Bm = lambda m: seq[m] if 0 <= m < len(seq) else sp.Integer(0)
    ok = True
    for n in range(R, R + 5):
        lhs = sp.expand(casoratian(Bm, R, n + 1))
        rhs = sp.expand((-1) ** R * h[R] * casoratian(Bm, R, n))
        ok = ok and sp.simplify(lhs - rhs) == 0
    report(f"R = {R}: W_(n+1) = (-1)^R h_R W_n for n = R..R+4", ok)


# The truncated window.  The paper's D_{n,R} at n < R reads B_m = 0 for m < 0;
# the scaling law is asserted from n = b, where the window still pokes below 0
# when b < R.  Check the law survives that truncation, with the recurrence
# threshold N = b.
print()
print("  Truncated window (B_m = 0 for m < 0, threshold N = b < R):")
for R, b in ((3, 1), (3, 2), (4, 1), (4, 2)):
    h = [sp.Integer(1)] + list(sp.symbols(f'h1:{R + 1}'))
    free = list(sp.symbols(f'B0:{b + 1}'))
    seq = list(free)
    while len(seq) < 6 * R + 6:
        m = len(seq)
        seq.append(sp.expand(-sum(h[u] * seq[m - u] for u in range(1, R + 1))
                             if m >= R else
                             -sum(h[u] * seq[m - u] for u in range(1, m + 1))))
    Bm = lambda m: seq[m] if 0 <= m < len(seq) else sp.Integer(0)
    ok = True
    for n in range(b, b + 5):
        lhs = sp.expand(casoratian(Bm, R, n + 1))
        rhs = sp.expand((-1) ** R * h[R] * casoratian(Bm, R, n))
        ok = ok and sp.simplify(lhs - rhs) == 0
    report(f"R = {R}, b = {b}: law holds from n = b onward", ok)


# ----------------------------------------------------------------------------
# Part 2.  eq:terminal-general on explicit rational symbols.
# ----------------------------------------------------------------------------

def pencil_data(alphas, betas, order):
    """A, C, H_p, ell(p), and B_0..B_order with F_p = C/H_p."""
    a, b = len(alphas), len(betas)
    R = max(a, b)
    A = sp.prod([1 - ai * t for ai in alphas]) if alphas else sp.Integer(1)
    C = sp.prod([1 + bj * t for bj in betas]) if betas else sp.Integer(1)
    Hp = sp.expand((1 - p) * C + p * A)
    Cpoly, Hpoly = sp.Poly(sp.expand(C), t), sp.Poly(Hp, t)
    cc = [Cpoly.coeff_monomial(t ** i) for i in range(order + 1)]
    hh = [Hpoly.coeff_monomial(t ** i) for i in range(order + 1)]
    B = [sp.Integer(0)] * (order + 1)
    for m in range(order + 1):
        s = cc[m] - sum(hh[i] * B[m - i] for i in range(1, m + 1))
        B[m] = sp.expand(s / hh[0])                  # hh[0] = H_p(0) = 1
    ell = Hpoly.coeff_monomial(t ** R)
    return dict(a=a, b=b, R=R, A=A, C=C, Hp=Hp, ell=sp.expand(ell), B=B,
                hh=hh, cc=cc)


def K_AC(alphas, betas):
    """eq:terminal-resultant:  K = prod_j beta_j^R A(-1/beta_j)."""
    a, b = len(alphas), len(betas)
    R = max(a, b)
    A = sp.prod([1 - ai * t for ai in alphas]) if alphas else sp.Integer(1)
    K = sp.Integer(1)
    for bj in betas:
        K *= bj ** R * A.subs(t, -1 / bj)
    return sp.nsimplify(sp.expand(K))


def D_nk(dat, n, k):
    B = dat['B']
    Bm = lambda m: B[m] if 0 <= m < len(B) else sp.Integer(0)
    return sp.expand(sp.Matrix(k, k, lambda i, j: Bm(n - (i + 1) + (j + 1))).det())


CASES = [
    ("a>b  (2,1)", [sp.Rational(2), sp.Rational(3)], [sp.Rational(5, 2)]),
    ("b>a  (1,2)", [sp.Rational(3, 2)], [sp.Rational(2), sp.Rational(7, 3)]),
    ("a=b  (2,2) R even", [sp.Rational(2), sp.Rational(5, 3)],
     [sp.Rational(3), sp.Rational(1, 2)]),
    ("a=b  (3,3) R odd", [sp.Rational(2), sp.Rational(3), sp.Rational(1, 2)],
     [sp.Rational(5, 2), sp.Rational(1, 3), sp.Rational(4)]),
    ("a>b  (3,1)", [sp.Rational(2), sp.Rational(3), sp.Rational(5)],
     [sp.Rational(1, 2)]),
    ("b>a  (1,3)", [sp.Rational(4, 3)],
     [sp.Rational(2), sp.Rational(3), sp.Rational(1, 5)]),
    ("a=b  (1,1) R odd", [sp.Rational(3)], [sp.Rational(2)]),
    ("b=0  (2,0)", [sp.Rational(2), sp.Rational(3)], []),
]

print()
print("=" * 74)
print("Part 2.  eq:terminal-general  D_{n,R}(p) = K_{A,C} p^b ((-1)^R ell(p))^{n-b}")
print("=" * 74)

for name, alphas, betas in CASES:
    dat = pencil_data(alphas, betas, order=16)
    a, b, R, ell = dat['a'], dat['b'], dat['R'], dat['ell']
    K = K_AC(alphas, betas)
    ok_all, ok_scal = True, True
    for n in range(R, R + 5):
        lhs = D_nk(dat, n, R)
        rhs = sp.expand(K * p ** b * ((-1) ** R * ell) ** (n - b))
        ok_all = ok_all and sp.simplify(sp.expand(lhs - rhs)) == 0
    # the scaling law itself, from n = b upward (n = b window may dip below 0)
    for n in range(b, b + 6):
        lhs = D_nk(dat, n + 1, R)
        rhs = sp.expand((-1) ** R * ell * D_nk(dat, n, R))
        ok_scal = ok_scal and sp.simplify(sp.expand(lhs - rhs)) == 0
    report(f"{name}: eq:terminal-general exact for n = R..R+4", ok_all,
           f"K = {K}, ell = {sp.factor(ell)}")
    report(f"{name}: D_(n+1,R) = (-1)^R ell D_(n,R) for n = b..b+5", ok_scal)
    report(f"{name}: initial value D_(b,R) = K p^b",
           sp.simplify(sp.expand(D_nk(dat, b, R) - K * p ** b)) == 0)
    report(f"{name}: K > 0", sp.simplify(K) > 0)


# ----------------------------------------------------------------------------
# Part 3.  The three consequences, the odd-R collapse, the even-R positivity.
# ----------------------------------------------------------------------------

print()
print("=" * 74)
print("Part 3.  thm:terminal-rank (1)(2)(3), eq:balanced-collapse, positivity")
print("=" * 74)

for name, alphas, betas in CASES:
    dat = pencil_data(alphas, betas, order=16)
    a, b, R, ell = dat['a'], dat['b'], dat['R'], dat['ell']
    K = K_AC(alphas, betas)
    Astar = sp.prod(alphas) if alphas else sp.Integer(1)
    Bstar = sp.prod(betas) if betas else sp.Integer(1)

    # [t^a] A = (-1)^a A_* and [t^b] C = B_*
    Acoef = sp.Poly(sp.expand(dat['A']), t).coeff_monomial(t ** a)
    Ccoef = sp.Poly(sp.expand(dat['C']), t).coeff_monomial(t ** b)
    report(f"{name}: [t^a]A = (-1)^a A_*",
           sp.simplify(Acoef - (-1) ** a * Astar) == 0)
    report(f"{name}: [t^b]C = B_*", sp.simplify(Ccoef - Bstar) == 0)

    n = R + 4
    lhs = D_nk(dat, n, R)
    if a > b:
        rhs = sp.expand(K * Astar ** (n - b) * p ** n)
        report(f"{name}: case (1)  D_(n,a) = K A_*^(n-b) p^n",
               sp.simplify(sp.expand(lhs - rhs)) == 0)
    elif b > a:
        rhs = sp.expand((-1) ** (b * (n - b)) * K * Bstar ** (n - b)
                        * p ** b * (1 - p) ** (n - b))
        report(f"{name}: case (2)  D_(n,b) = (-1)^(b(n-b)) K B_*^(n-b) p^b (1-p)^(n-b)",
               sp.simplify(sp.expand(lhs - rhs)) == 0)
    else:
        rhs = sp.expand(K * p ** R * (p * Astar + (-1) ** R * (1 - p) * Bstar) ** (n - R))
        report(f"{name}: case (3)  eq:balanced-terminal-full",
               sp.simplify(sp.expand(lhs - rhs)) == 0)
        if R % 2 == 1:
            pstar = Bstar / (Astar + Bstar)
            rhs2 = sp.expand(K * (Astar + Bstar) ** (n - R) * p ** R
                             * (p - pstar) ** (n - R))
            report(f"{name}: eq:balanced-collapse, p_* = {pstar}",
                   sp.simplify(sp.expand(lhs - rhs2)) == 0)
            report(f"{name}: p_* in (0,1)", sp.Integer(0) < pstar < sp.Integer(1))
        else:
            g = p * Astar + (1 - p) * Bstar
            zero = sp.solve(sp.Eq(g, 0), p)
            claimed = Bstar / (Bstar - Astar) if Astar != Bstar else None
            ok = (claimed is None and zero == []) or \
                 (claimed is not None and len(zero) == 1
                  and sp.simplify(zero[0] - claimed) == 0)
            report(f"{name}: even-R affine zero at B_*/(B_*-A_*)", ok,
                   f"zero = {zero}, claimed = {claimed}")
            # positivity on [0,1]
            pos = all(sp.simplify(g.subs(p, sp.Rational(q, 20))) > 0
                      for q in range(0, 21))
            report(f"{name}: affine factor > 0 on [0,1] (21-point grid)", pos)
            report(f"{name}: min over [0,1] = min(A_*,B_*) > 0",
                   sp.Min(Astar, Bstar) > 0)

# The general positivity claim, symbolically: for A_*, B_* > 0 and 0 <= q <= 1,
# q A_* + (1-q) B_* >= min(A_*, B_*) > 0.
As, Bs, q = sp.symbols('A_star B_star q', positive=True)
expr = q * As + (1 - q) * Bs - sp.Min(As, Bs)
ok = sp.simplify(sp.expand(expr.subs(sp.Min(As, Bs), As)) - (q * As + (1 - q) * Bs - As)) == 0
report("convexity identity q A + (1-q) B - A = (1-q)(B-A)",
       sp.simplify(sp.expand(q * As + (1 - q) * Bs - As) - sp.expand((1 - q) * (Bs - As))) == 0)
report("convexity identity q A + (1-q) B - B = q(A-B)",
       sp.simplify(sp.expand(q * As + (1 - q) * Bs - Bs) - sp.expand(q * (As - Bs))) == 0)


# ----------------------------------------------------------------------------
# Part 4.  The recurrence itself: sum_{u=0}^{R} h_u B_{m-u} = 0 for m > b.
# ----------------------------------------------------------------------------

print()
print("=" * 74)
print("Part 4.  The exact order-R recurrence  sum_u h_u B_{m-u} = C_m, zero for m > b")
print("=" * 74)

for name, alphas, betas in CASES:
    dat = pencil_data(alphas, betas, order=16)
    b, R, hh, B = dat['b'], dat['R'], dat['hh'], dat['B']
    Bm = lambda m: B[m] if 0 <= m < len(B) else sp.Integer(0)
    ok = all(sp.simplify(sp.expand(sum(hh[u] * Bm(m - u) for u in range(R + 1)))) == 0
             for m in range(b + 1, 15))
    report(f"{name}: recurrence vanishes for b < m < 15", ok)
    report(f"{name}: h_0 = 1", sp.simplify(hh[0] - 1) == 0)
    report(f"{name}: h_R = ell(p)", sp.simplify(hh[R] - dat['ell']) == 0)
    report(f"{name}: deg C = b, C_m = 0 for m > b",
           all(sp.simplify(dat['cc'][m]) == 0 for m in range(b + 1, 15)))

print()
print("=" * 74)
if FAIL:
    print(f"FAILURES ({len(FAIL)}):")
    for f in FAIL:
        print("   ", f)
    raise SystemExit(1)
print("ALL CHECKS PASS")
print("=" * 74)
