r"""Paper section 10 (thm:rational-orders, eq:rational-factor) and appendix B
(prop:app-endpoint-orders, prop:app-order-one) -- the exact statements the Lean
module EdreiClass/RationalFactor.lean proves, checked independently.

Five claims, each an assert:

(1) eq:app-Laplace read in BOTH variables.  Expanding
    cD_{n,k}(p) = det(p T_{n,k} + (1-p) S_n^k)
    over pairs of index sets gives a sum of terms
    p^{|I_C|} (1-p)^{|C|} (-1)^{k|C|} Delta_C,
    so ord_{p=0} cD = min{|I_C| : Delta_C > 0} and, in u = 1-p,
    ord_{p=1} cD = min{|C| : Delta_C > 0}.  Both are checked against the
    valuation of the exact polynomial.

(2) eq:app-order-small-k: for k <= b, ord_{p=0} cD_{n,k} = k, i.e. the minimal
    admissible row set is {0,...,k-1}.

(3) For b < a and k <= a, ord_{p=1} cD_{n,k} = 0 -- the row set [n] itself is
    admissible, so the constant term Delta_{n,k} = cD_{n,k}(1) is nonzero.
    This is delta1 = 0 on that stratum.

(4) The alphabet dual of eq:app-super-branching.  With
    d_m = superHom(b,a,m,beta,alpha) = sum_{p+q=m} h_p(beta) e_q(alpha)
    the generating function is D(t) = prod(1+alpha_i t)/prod(1-beta_j t), and
    the dual sequence d^v_m = superHom(a,b,m,alpha,beta) satisfies
        (sum_m d_m t^m) (sum_m (-1)^m d^v_m t^m) = 1.
    This is the series identity that makes the p=1 exponent on the a < b
    stratum the p=0 exponent of the dual symbol.

(5) The delta transposition delta1(n,k,a,b) = delta0(n,k,b,a) as integers,
    with the eq:delta0 ceilings taken over Z (negative numerators kept).

sympy exact rationals throughout; the ceilings are integer arithmetic.
"""
import itertools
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


def super_hom(bs, als, m):
    """sum_{p+q=m} h_p(beta) e_q(alpha), computed from the generating functions."""
    return dseq(als, bs, m)[m]


def symbol_window(d, k, n):
    """T^T = [d_{k+i-j}]_{i,j<n}, the eq:app-q-pencil first factor (transposed)."""
    return sp.Matrix(n, n, lambda i, j: d[k + i - j] if k + i - j >= 0 else sp.Integer(0))


def shift_pow(k, n):
    """(S_n^k)^T, entry 1 exactly at j = i + k."""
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


def minor(M, rows, cols):
    return M[list(rows), list(cols)].det()


def laplace_admissible(alphas, betas, n, k):
    """The sets C subset {0,...,n-k-1} with Delta_C > 0, returned as
    (|C|, |I_C|) pairs.  I_C = [n] \\ (C+k), J_C = [n] \\ C, and
    Delta_C = det[d_{k+j-i}]_{i in I_C, j in J_C}."""
    d = dseq(alphas, betas, n + k + 2)
    out = []
    for r in range(n - k + 1):
        for C in itertools.combinations(range(n - k), r):
            Cs = set(C)
            I = [x for x in range(n) if x - k not in Cs or x < k]
            I = [x for x in range(n) if (x - k) not in Cs]
            J = [x for x in range(n) if x not in Cs]
            assert len(I) == len(J)
            D = sp.expand(minor(sp.Matrix(n, n,
                lambda i, j: d[k + j - i] if k + j - i >= 0 else sp.Integer(0)), I, J))
            if D > 0:
                out.append((len(Cs), len(I)))
    return out


def delta0(n, k, a, b):
    if b < a and b < k:
        return sum(ceil_div(n - a - j + 1, a - b) for j in range(1, k - b + 1))
    return 0


def delta1(n, k, a, b):
    if a < b and a < k:
        return sum(ceil_div(n - b - j + 1, b - a) for j in range(1, k - a + 1))
    return 0


# ---------------------------------------------------------------- (1) and (2), (3)
CASES = [
    # (alphas, betas, n, k)
    ([sp.Rational(2), sp.Rational(3)], [], 4, 1),
    ([sp.Rational(2), sp.Rational(3)], [], 5, 2),
    ([sp.Rational(2), sp.Rational(3), sp.Rational(5)], [sp.Rational(1)], 5, 2),
    ([sp.Rational(2), sp.Rational(3), sp.Rational(5)], [sp.Rational(1)], 6, 3),
    ([sp.Rational(2)], [sp.Rational(1), sp.Rational(3)], 4, 1),
    ([sp.Rational(2)], [sp.Rational(1), sp.Rational(3)], 5, 2),
    ([sp.Rational(2)], [sp.Rational(1), sp.Rational(3), sp.Rational(4)], 5, 2),
    ([sp.Rational(2), sp.Rational(3)], [sp.Rational(1), sp.Rational(5)], 4, 2),
    ([sp.Rational(2), sp.Rational(3)], [sp.Rational(1), sp.Rational(5)], 5, 1),
]

print("(1) Laplace read in both variables; (2) k<=b; (3) b<a gives ord_1 = 0")
print(f"{'a':>2}{'b':>3}{'n':>3}{'k':>3} | {'ord0':>5}{'minI':>6} | {'ord1':>5}{'minC':>6} |"
      f" {'k+d0':>5}{'d1':>4}")
for alphas, betas, n, k in CASES:
    a, b = len(alphas), len(betas)
    poly = cD(alphas, betas, n, k)
    o0, o1 = ord_at(poly, 0), ord_at(poly, 1)
    adm = laplace_admissible(alphas, betas, n, k)
    minI = min(x[1] for x in adm)
    minC = min(x[0] for x in adm)
    e0, e1 = k + delta0(n, k, a, b), delta1(n, k, a, b)
    print(f"{a:>2}{b:>3}{n:>3}{k:>3} | {o0:>5}{minI:>6} | {o1:>5}{minC:>6} | {e0:>5}{e1:>4}")
    assert o0 == minI, (alphas, betas, n, k, o0, minI)
    assert o1 == minC, (alphas, betas, n, k, o1, minC)
    assert o0 == e0, (alphas, betas, n, k, o0, e0)
    assert o1 == e1, (alphas, betas, n, k, o1, e1)
    if k <= b:
        assert o0 == k, ("(2) k<=b", alphas, betas, n, k, o0)
    if b < a and k <= a:
        assert o1 == 0, ("(3) b<a, k<=a", alphas, betas, n, k, o1)
print("  (1),(2),(3) PASS")

# ---------------------------------------------------------------- (4) alphabet duality
print("(4) superHom duality: D(t) * Dv(-t) = 1")
for als, bs in [([2, 3], []), ([2], [1, 3]), ([2, 3], [1, 5]),
                ([sp.Rational(1, 2), 3, 5], [sp.Rational(7, 3)]), ([], [1, 2])]:
    als = [sp.nsimplify(x) for x in als]
    bs = [sp.nsimplify(x) for x in bs]
    M = 8
    dprim = [super_hom(bs, als, m) for m in range(M + 1)]
    ddual = [super_hom(als, bs, m) for m in range(M + 1)]
    for m in range(M + 1):
        conv = sp.expand(sum(dprim[i] * (-1) ** (m - i) * ddual[m - i] for i in range(m + 1)))
        assert sp.simplify(conv - (1 if m == 0 else 0)) == 0, (als, bs, m, conv)
    print(f"  a={len(als)} b={len(bs)}: convolution = delta_{{m,0}} up to m={M}  OK")
print("  (4) PASS")

# ---------------------------------------------------------------- (5) delta transposition
print("(5) delta1(n,k,a,b) = delta0(n,k,b,a) over Z")
for a in range(0, 5):
    for b in range(0, 5):
        for k in range(0, 6):
            for n in range(k, 12):
                assert delta1(n, k, a, b) == delta0(n, k, b, a), (n, k, a, b)
assert delta0(1, 1, 2, 0) == ceil_div(-1, 2) == 0, "negative numerator convention"
assert ceil_div(-1, 2) == 0 and ceil_div(-2, 2) == -1, "ceil over Z"
print("  (5) PASS")

# ---------------------------------------------------------------- (6) residual signs
# The Lean module proves, for b <= a and odd k <= a:
#     0 < (-1)^(delta1 + m_{n,k}) * Dhat(0)   and   0 < (-1)^delta1 * Dhat(1),
# which on that stratum (delta1 = 0) read  0 < (-1)^m Dhat(0)  and  0 < Dhat(1).
print("(6) residual endpoint signs on b <= a, odd k")
SIGN_CASES = [
    ([sp.Rational(2), sp.Rational(3)], [], 4, 1),
    ([sp.Rational(2), sp.Rational(3)], [], 6, 1),
    ([sp.Rational(2), sp.Rational(3), sp.Rational(5)], [sp.Rational(1)], 6, 3),
    ([sp.Rational(2), sp.Rational(3), sp.Rational(5)], [sp.Rational(1)], 7, 1),
    ([sp.Rational(2), sp.Rational(3)], [sp.Rational(1), sp.Rational(5)], 5, 1),
    ([sp.Rational(2), sp.Rational(3)], [sp.Rational(1), sp.Rational(5)], 6, 1),
]
for alphas, betas, n, k in SIGN_CASES:
    a, b = len(alphas), len(betas)
    assert b <= a and k % 2 == 1 and k <= a
    poly = sp.expand(cD(alphas, betas, n, k))
    e0, e1 = k + delta0(n, k, a, b), delta1(n, k, a, b)
    assert e1 == 0
    Q = sp.cancel(sp.expand(poly / (p ** e0 * (1 - p) ** e1)))
    Q = sp.expand(Q)
    m = n - k - delta0(n, k, a, b) - delta1(n, k, a, b)
    q0, q1 = sp.nsimplify(Q.subs(p, 0)), sp.nsimplify(Q.subs(p, 1))
    s0 = sp.nsimplify((-1) ** (e1 + m) * q0)
    s1 = sp.nsimplify((-1) ** e1 * q1)
    print(f"  a={a} b={b} n={n} k={k}: m={m} Dhat(0)={q0} Dhat(1)={q1}"
          f"  (-1)^m Dhat(0)={s0}  Dhat(1)={s1}")
    assert sp.Poly(Q, p).degree() == m, (alphas, betas, n, k, sp.Poly(Q, p).degree(), m)
    assert s0 > 0, ("sign_zero", alphas, betas, n, k, s0)
    assert s1 > 0, ("sign_one", alphas, betas, n, k, s1)
print("  (6) PASS")

print("ALL PASS")
