r"""Paper appendix B (Rational endpoint-order combinatorics) -- app:rational-combinatorics.

prop:app-endpoint-orders: the order of vanishing of cD_{n,k} at the structural
endpoints.  At p = 0 the claim is ord = k + delta0(n,k), checked in both forms
the appendix displays --- the raw form eq:app-order-raw

    b + sum_{j=1}^{k-b} ceil( (n-b-j+1) / (a-b) )

and the delta form eq:app-order-delta / eq:delta0

    k + sum_{j=1}^{k-b} ceil( (n-a-j+1) / (a-b) )

together with the k <= b case eq:app-order-small-k and the b = 0 specialization
cor:app-pure-polynomial.  At p = 1 the mirror claim prop:app-order-one /
eq:app-order-one is checked in the coordinate u = 1-p.

cD_{n,k} is rebuilt from its generating definition rather than transcribed:
F_p = C/H_p with H_p = (1-p)C + pA is divided out as an exact power series in t,
and the k x k dual Jacobi-Trudi determinant eq:dualJT-main is formed from it.
The valuation is then read off the exact polynomial in p.

sympy exact rationals throughout; the ceilings are integer arithmetic, since the
ceiling sum is itself the statement under test and must not route through float.
"""
import sympy as sp

p = sp.symbols('p')


def ceil_div(x, r):
    """Exact ceil(x/r) for integers, r > 0 -- no float division."""
    return -((-x) // r)

def build_Bseries(alphas, betas, order):
    """Return list B[0..order], coefficients of F_p(t)=1/(1-p+p f(t)),
    f = A/C, A=prod(1-alpha t), C=prod(1+beta t). Exact in p (rational alphas,betas)."""
    t = sp.symbols('t')
    A = sp.prod([1 - a*t for a in alphas]) if alphas else sp.Integer(1)
    C = sp.prod([1 + b*t for b in betas]) if betas else sp.Integer(1)
    A = sp.expand(A); C = sp.expand(C)
    # denominator series of F_p: H = 1 - p + p*f = 1-p + p*A/C  ;  F_p = C/H_p, H_p=(1-p)C+pA
    Hp = sp.expand((1-p)*C + p*A)
    # F_p = C / Hp ; do series division in t up to 'order'
    # represent C and Hp as poly coeff lists in t
    Cpoly = sp.Poly(C, t)
    Hpoly = sp.Poly(Hp, t)
    cc = [Cpoly.coeff_monomial(t**i) for i in range(order+1)]
    hh = [Hpoly.coeff_monomial(t**i) for i in range(order+1)]
    # H(0) = (1-p)+p = 1
    B = [sp.Integer(0)]*(order+1)
    for m in range(order+1):
        s = cc[m]
        for i in range(1, m+1):
            s -= hh[i]*B[m-i]
        B[m] = sp.simplify(s / hh[0])
    return [sp.expand(b) for b in B]

def staircase(alphas, betas, n, k):
    order = n + k
    B = build_Bseries(alphas, betas, order)
    def Bm(m):
        return B[m] if 0 <= m <= order else sp.Integer(0)
    M = sp.Matrix(k, k, lambda i, j: Bm(n - (i+1) + (j+1)))  # i,j from 1..k
    return sp.expand(M.det())

def ord_at_0(poly):
    poly = sp.Poly(sp.expand(poly), p)
    if poly.is_zero:
        return None
    return min(m for (m,), c in poly.terms())

def ord_at_1(poly):
    u = sp.symbols('u')
    q = sp.expand(poly.subs(p, 1-u))
    q = sp.Poly(q, u)
    if q.is_zero:
        return None
    return min(m for (m,), c in q.terms())

# ---------- delta0 per eq:delta0 ----------
def delta0(n,k,a,b):
    if a>b and k>b:
        return sum(ceil_div(n-a-j+1, a-b) for j in range(1,k-b+1))
    return 0

def delta1(n,k,a,b):
    if b>a and k>a:
        return sum(ceil_div(n-b-j+1, b-a) for j in range(1,k-a+1))
    return 0

print("="*70)
print("PART (a): endpoint orders  a>b   (ord_{p=0} D_{n,k} = k + delta0)")
print("="*70)
# choose a>b: a=3,b=1 alphas=[2,5,7], betas=[3]; a=2,b=0; a=4,b=2
configs = [
    ([sp.Rational(2),sp.Rational(5),sp.Rational(7)], [sp.Rational(3)], 3,1),
    ([sp.Rational(2),sp.Rational(3)], [], 2, 0),        # b=0
    ([sp.Rational(2),sp.Rational(5),sp.Rational(11),sp.Rational(13)],[sp.Rational(3),sp.Rational(7)],4,2),
]
tested0 = 0
for alphas,betas,a,b in configs:
    for n in range(max(a,b)+1, max(a,b)+6):
        for k in range(1, a+1):
            D = staircase(alphas,betas,n,k)
            o0 = ord_at_0(D)
            pred = k + delta0(n,k,a,b)
            # also check the b + sum ceil((n-b-j+1)/r) form
            r=a-b; s=k-b
            if s>0:
                pred2 = b + sum(ceil_div(n-b-j+1, r) for j in range(1,s+1))
            else:
                pred2 = k
            # eq:app-order-delta and eq:app-order-raw must agree with each other
            # and with the actual valuation; k <= b falls in the s <= 0 branch,
            # which is eq:app-order-small-k.
            assert o0 == pred, (a, b, n, k, o0, pred)
            assert pred == pred2, (a, b, n, k, pred, pred2)
            tested0 += 1
            print(f"a={a} b={b} n={n} k={k}: ord0={o0} k+delta0={pred} bform={pred2} OK")
assert tested0 > 0, "no (a>b) configuration was exercised"
print(f"\nPART (a): {tested0} configurations, ord_(p=0) cD_(n,k) = k + delta0 "
      f"in every one, both displayed forms agreeing: OK")
# cor:app-pure-polynomial is the b = 0 row above; assert it was reached.
assert any(b == 0 for _, _, _, b in configs), "cor:app-pure-polynomial (b=0) not exercised"

print()
print("="*70)
print("PART (b): endpoint orders  b>a   (ord_{p=1} D_{n,k} = delta1, no k term)")
print("="*70)
# prop:app-order-one / eq:app-order-one: the p = 1 mirror, on b > a symbols.
configs1 = [
    ([sp.Rational(3)], [sp.Rational(2),sp.Rational(5),sp.Rational(7)], 1,3),
    ([], [sp.Rational(2),sp.Rational(3)], 0, 2),        # a=0
    ([sp.Rational(3),sp.Rational(7)],[sp.Rational(2),sp.Rational(5),sp.Rational(11),sp.Rational(13)],2,4),
]
tested1 = 0
for alphas,betas,a,b in configs1:
    for n in range(max(a,b)+1, max(a,b)+6):
        for k in range(1, b+1):
            D = staircase(alphas,betas,n,k)
            o1 = ord_at_1(D)
            # eq:app-order-one carries no k term: the p^k of eq:app-full-factor
            # sits entirely at the p = 0 endpoint.
            pred = delta1(n,k,a,b)
            assert o1 == pred, (a, b, n, k, o1, pred)
            # eq:app-full-factor: only one excess exponent can be nonzero.
            assert delta0(n,k,a,b) == 0 or pred == 0, (a, b, n, k)
            tested1 += 1
            print(f"a={a} b={b} n={n} k={k}: ord1={o1} delta1={pred} OK")
assert tested1 > 0, "no (b>a) configuration was exercised"
assert any(delta1(n,k,a,b) > 0
           for _, _, a, b in configs1
           for n in range(max(a,b)+1, max(a,b)+6)
           for k in range(1, b+1)), "no configuration reached a nonzero delta1"
print(f"\nPART (b): {tested1} configurations, ord_(p=1) cD_(n,k) = delta1 "
      f"in every one: OK")

print()
print("ALL CHECKS PASSED")
