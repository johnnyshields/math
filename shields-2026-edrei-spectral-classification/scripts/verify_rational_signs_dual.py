r"""Paper section 10 (eq:rational-factor) and appendix B (prop:app-order-one) --
the two RESIDUAL ENDPOINT SIGNS on the denominator-dominant stratum a < b, and
the duality constant that carries them, checked independently of the Lean.

Item (6) of verify_rational_factor_lean_targets.py checks the two signs on
b <= a.  This checks the same two statements on a < b, plus the two inputs the
Lean transport uses:

(A) eq:D-duality in cleared form, with the constant of lem:scalar-duality:
        (1-p)^k cD_{n,k}[d](p) = (-1)^{k(n+1)} p^k cD_{n,k}[d^v](1-p),
    where d^v is the alphabet-swapped (dual) symbol.

(B) On a < b:  delta0(n,k,a,b) = 0  and  delta1 + m_{n,k} = n - k.

(C) The two signs themselves, in the form IsRationalStaircase asks for:
        0 < (-1)^(delta1 + m) * Dhat(0)      and    0 < (-1)^delta1 * Dhat(1).

(D) deg cD_{n,k} = n -- the analytic input hdeg of
    RationalOrders.residualDeg_eq_natDegree (prop:app-residual-degree, the
    exponential-perturbation argument), and deg Dhat = m.

sympy exact rationals throughout; the eq:delta0 ceilings are integer arithmetic
over Z, negative numerators kept.
"""
import sympy as sp

p = sp.symbols('p')
t = sp.symbols('t')


def ceil_div(x, r):
    """Exact ceil(x/r) for integers, r > 0 -- over Z, negative x kept."""
    return -((-x) // r)


def dseq(alphas, betas, order):
    """d_m = [t^m] prod(1+alpha_i t) / prod(1-beta_j t) = superHom(b,a,m,beta,alpha)."""
    num = sp.expand(sp.prod([1 + a * t for a in alphas])) if alphas else sp.Integer(1)
    den = sp.expand(sp.prod([1 - b * t for b in betas])) if betas else sp.Integer(1)
    ser = sp.series(num / den, t, 0, order + 1).removeO()
    ser = sp.expand(ser)
    return [sp.nsimplify(sp.expand(ser).coeff(t, m)) for m in range(order + 1)]


def symbol_window(d, k, n):
    return sp.Matrix(n, n, lambda i, j: d[k + i - j] if k + i - j >= 0 else sp.Integer(0))


def shift_pow(k, n):
    return sp.Matrix(n, n, lambda i, j: sp.Integer(1) if j == i + k else sp.Integer(0))


def cD(alphas, betas, n, k):
    """cD_{n,k}(p) = det(p T + (1-p) S^k), the eq:candD determinant transposed."""
    d = dseq(alphas, betas, n + k + 2)
    M = p * symbol_window(d, k, n) + (1 - p) * shift_pow(k, n)
    return sp.expand(M.det())


def ord_at(poly, at):
    poly = sp.expand(poly)
    if at == 1:
        u = sp.symbols('u')
        poly = sp.expand(poly.subs(p, 1 - u))
        q = sp.Poly(poly, u)
    else:
        q = sp.Poly(poly, p)
    if q.is_zero:
        return None
    return min(m for (m,), c in q.terms())


def delta0(n, k, a, b):
    if b < a and b < k:
        return sum(ceil_div(n - a - j + 1, a - b) for j in range(1, k - b + 1))
    return 0


def delta1(n, k, a, b):
    if a < b and a < k:
        return sum(ceil_div(n - b - j + 1, b - a) for j in range(1, k - a + 1))
    return 0


# Denominator-dominant cases: a = len(alphas) < b = len(betas), k odd, k < b.
CASES = [
    ([], [sp.Rational(1), sp.Rational(3)], 3, 1),
    ([], [sp.Rational(1), sp.Rational(3)], 4, 1),
    ([], [sp.Rational(1), sp.Rational(3)], 5, 1),
    ([sp.Rational(2)], [sp.Rational(1), sp.Rational(3), sp.Rational(4)], 4, 1),
    ([sp.Rational(2)], [sp.Rational(1), sp.Rational(3), sp.Rational(4)], 5, 1),
    ([sp.Rational(2)], [sp.Rational(1), sp.Rational(3), sp.Rational(4)], 6, 1),
    ([sp.Rational(2), sp.Rational(5)],
     [sp.Rational(1), sp.Rational(3), sp.Rational(4), sp.Rational(7, 2)], 5, 1),
    ([sp.Rational(2), sp.Rational(5)],
     [sp.Rational(1), sp.Rational(3), sp.Rational(4), sp.Rational(7, 2)], 6, 3),
    ([sp.Rational(2), sp.Rational(5)],
     [sp.Rational(1), sp.Rational(3), sp.Rational(4), sp.Rational(7, 2)], 7, 3),
    ([sp.Rational(2)],
     [sp.Rational(1), sp.Rational(3), sp.Rational(4), sp.Rational(7, 2)], 5, 3),
    ([sp.Rational(2)],
     [sp.Rational(1), sp.Rational(3), sp.Rational(4), sp.Rational(7, 2)], 6, 3),
    ([], [sp.Rational(1), sp.Rational(3), sp.Rational(4)], 4, 1),
    ([], [sp.Rational(1), sp.Rational(3), sp.Rational(4)], 5, 1),
]

print("(A) eq:D-duality cleared:  (1-p)^k cD[d](p) = (-1)^{k(n+1)} p^k cD[d^v](1-p)")
for alphas, betas, n, k in CASES:
    a, b = len(alphas), len(betas)
    lhs = sp.expand((1 - p) ** k * cD(alphas, betas, n, k))
    # the dual symbol swaps the two alphabets
    rhs = sp.expand((-1) ** (k * (n + 1)) * p ** k
                    * sp.expand(cD(betas, alphas, n, k).subs(p, 1 - p)))
    assert sp.expand(lhs - rhs) == 0, ("D-duality", alphas, betas, n, k)
print(f"  {len(CASES)} cases  OK")
print("  (A) PASS")

print("(B) on a < b:  delta0 = 0  and  delta1 + m = n - k")
for a in range(0, 5):
    for b in range(a + 1, 6):
        for k in range(0, b):
            for n in range(k, 14):
                d0, d1 = delta0(n, k, a, b), delta1(n, k, a, b)
                m = n - k - d0 - d1
                assert d0 == 0, ("delta0", n, k, a, b, d0)
                assert d1 >= 0, ("delta1 >= 0", n, k, a, b, d1)
                assert m >= 0, ("m >= 0", n, k, a, b, m)
                assert d1 + m == n - k, ("delta1 + m", n, k, a, b)
print("  (B) PASS")

print("(C) residual endpoint signs on a < b, odd k < b")
print(f"  {'a':>2}{'b':>3}{'n':>3}{'k':>3} | {'d1':>3}{'m':>3} | "
      f"{'Dhat(0)':>12}{'Dhat(1)':>12} | {'s0':>3}{'s1':>3}")
for alphas, betas, n, k in CASES:
    a, b = len(alphas), len(betas)
    assert a < b and k % 2 == 1 and k < b
    poly = sp.expand(cD(alphas, betas, n, k))
    e0, e1 = k + delta0(n, k, a, b), delta1(n, k, a, b)
    assert ord_at(poly, 0) == e0, ("ord0", alphas, betas, n, k)
    assert ord_at(poly, 1) == e1, ("ord1", alphas, betas, n, k)
    Q = sp.expand(sp.cancel(sp.expand(poly / (p ** e0 * (1 - p) ** e1))))
    m = n - k - delta0(n, k, a, b) - delta1(n, k, a, b)
    q0, q1 = sp.nsimplify(Q.subs(p, 0)), sp.nsimplify(Q.subs(p, 1))
    s0 = sp.nsimplify((-1) ** (e1 + m) * q0)
    s1 = sp.nsimplify((-1) ** e1 * q1)
    print(f"  {a:>2}{b:>3}{n:>3}{k:>3} | {e1:>3}{m:>3} | "
          f"{str(q0):>12}{str(q1):>12} | {str(sp.sign(s0)):>3}{str(sp.sign(s1)):>3}")
    assert s0 > 0, ("sign_zero on a<b", alphas, betas, n, k, s0)
    assert s1 > 0, ("sign_one  on a<b", alphas, betas, n, k, s1)
print("  (C) PASS")

print("(D) deg cD_{n,k} = n  and  deg Dhat = m,  both strata")
DEG_CASES = CASES + [
    ([sp.Rational(2), sp.Rational(3)], [], 4, 1),
    ([sp.Rational(2), sp.Rational(3)], [], 5, 2),
    ([sp.Rational(2), sp.Rational(3), sp.Rational(5)], [sp.Rational(1)], 6, 3),
    ([sp.Rational(2), sp.Rational(3)], [sp.Rational(1), sp.Rational(5)], 5, 1),
    ([sp.Rational(2), sp.Rational(3)], [sp.Rational(1), sp.Rational(5)], 4, 2),
]
for alphas, betas, n, k in DEG_CASES:
    a, b = len(alphas), len(betas)
    poly = sp.expand(cD(alphas, betas, n, k))
    assert sp.Poly(poly, p).degree() == n, ("deg cD", alphas, betas, n, k,
                                            sp.Poly(poly, p).degree(), n)
    e0, e1 = k + delta0(n, k, a, b), delta1(n, k, a, b)
    Q = sp.expand(sp.cancel(sp.expand(poly / (p ** e0 * (1 - p) ** e1))))
    m = n - k - delta0(n, k, a, b) - delta1(n, k, a, b)
    assert sp.Poly(Q, p).degree() == m, ("deg Dhat", alphas, betas, n, k)
print(f"  {len(DEG_CASES)} cases  OK")
print("  (D) PASS")

print("(E) leading coefficient of cD_{n,k} at odd k is the total Laplace amplitude")
# eq:app-Laplace: cD = sum_C (-1)^{k|C|} Delta_C p^{n-|C|}(1-p)^{|C|}, and
# [p^n] p^i (1-p)^{n-i} = (-1)^{n-i}, so
#     [p^n] cD = sum_C (-1)^{(k+1)|C|} Delta_C,
# which for ODD k is sum_C Delta_C -- nonnegative term by term, hence positive
# as soon as cD is not identically zero.  This replaces the exponential
# perturbation of prop:app-residual-degree as the route to deg cD_{n,k} = n.


def all_amplitudes(alphas, betas, n, k):
    """Delta_C for every C subset {0,...,n-k-1}, as a list."""
    import itertools
    d = dseq(alphas, betas, n + k + 2)
    W = sp.Matrix(n, n, lambda i, j: d[k + j - i] if k + j - i >= 0 else sp.Integer(0))
    out = []
    for r in range(n - k + 1):
        for C in itertools.combinations(range(n - k), r):
            Cs = set(C)
            I = [x for x in range(n) if (x - k) not in Cs]
            J = [x for x in range(n) if x not in Cs]
            out.append((len(Cs), sp.expand(W[I, J].det())))
    return out


ODD_CASES = [c for c in DEG_CASES if c[3] % 2 == 1]
for alphas, betas, n, k in ODD_CASES:
    poly = sp.expand(cD(alphas, betas, n, k))
    lead = sp.nsimplify(sp.Poly(poly, p).coeff_monomial(p ** n))
    amps = all_amplitudes(alphas, betas, n, k)
    total = sp.nsimplify(sum(D for _, D in amps))
    for _, D in amps:
        assert D >= 0, ("amp_nonneg", alphas, betas, n, k, D)
    assert sp.simplify(lead - total) == 0, ("lead = sum amp", alphas, betas, n, k, lead, total)
    assert lead > 0, ("lead > 0", alphas, betas, n, k, lead)
print(f"  {len(ODD_CASES)} odd-k cases  OK")
print("  (E) PASS")

print("ALL PASS")
