r"""Paper section 10 (Rational hook compactification) -- sec:rational.

Direction of eq:equal-degree-alternation: it is NOT universal.

thm:rational-sturm currently states, for the equal-degree step m_{n+1,k}=m_{n,k}=m,

    rho_{n+1,1} > rho_{n,1} > rho_{n+1,2} > ... > rho_{n+1,m} > rho_{n,m},

i.e. the successor carries the larger extreme zero.  That was checked only on a
NUMERATOR-dominant symbol (a=4, b=1).

Claim tested here: the direction is decided by sign(a-b).  By thm:rational-orders
only one excess exponent is nonzero -- delta_0 needs a>b, delta_1 needs b>a -- so
in an equal-degree step exactly one increments, and the absorbed zero goes to

    p = 0  if a > b        (delta_0 increments)
    p = 1  if b > a        (delta_1 increments).

When it goes to 0 the top of the array is undisturbed and the successor holds the
larger top zero; when it goes to 1 the reflection holds.  The two cases are exact
images of one another under eq:D-duality, which sends p -> 1-p and swaps a,b.
When a = b both excesses vanish identically, so the increment is always 1 and the
equal-degree case never arises.

Exact rational arithmetic throughout.
"""
import sympy as sp
from math import ceil

p, z = sp.symbols('p z')


def dcoeffs(al, be, N):
    D = sp.prod([(1 + a * z) for a in al]) / sp.prod([(1 - b * z) for b in be])
    P = sp.Poly(sp.expand(sp.series(D, z, 0, N + 1).removeO()), z)
    return [sp.nsimplify(P.coeff_monomial(z ** i)) for i in range(N + 1)]


def cD(al, be, n, k):
    d = dcoeffs(al, be, n + k + 2)

    def c(m):
        if m < 0:
            return sp.Integer(0)
        if m == 0:
            return sp.Integer(1)
        return p * d[m]
    return sp.expand(sp.Matrix(n, n, lambda i, j: c(k + j - i)).det())


def delta0(n, k, a, b):
    if a > b and k > b:
        return sum(ceil(sp.Rational(n - a - j + 1, a - b)) for j in range(1, k - b + 1))
    return 0


def delta1(n, k, a, b):
    if b > a and k > a:
        return sum(ceil(sp.Rational(n - b - j + 1, b - a)) for j in range(1, k - a + 1))
    return 0


def residual_roots(al, be, n, k):
    """interior zeros of Dhat_{n,k}, exactly, sorted decreasing"""
    a, b = len(al), len(be)
    e = cD(al, be, n, k)
    P = sp.Poly(e, p)
    # strip the structural factors p^* and (1-p)^*
    q = P
    while q.eval(0) == 0:
        q = sp.Poly(sp.quo(q.as_expr(), p, p), p)
    while sp.simplify(q.eval(1)) == 0:
        q = sp.Poly(sp.quo(q.as_expr(), 1 - p, p), p)
    rts = sp.real_roots(q)
    inside = sorted([r for r in rts if sp.And(r > 0, r < 1) == sp.true], reverse=True)
    return q, inside


def study(al, be, k, nlo, nhi, label):
    a, b = len(al), len(be)
    print("=" * 72)
    print(f"{label}: a={a} b={b} R={max(a,b)} k={k}   "
          f"({'a>b, absorbed at 0' if a > b else 'b>a, absorbed at 1'})")
    prev = None
    found = 0
    for n in range(nlo, nhi + 1):
        m_pred = n - k - delta0(n, k, a, b) - delta1(n, k, a, b)
        q, rts = residual_roots(al, be, n, k)
        assert len(rts) == m_pred, \
            f"n={n}: {len(rts)} interior roots, eq:residual-degree predicts {m_pred}"
        if prev is not None and len(prev[1]) == len(rts) and len(rts) > 0:
            found += 1
            pr, cu = prev[1], rts
            succ_top = cu[0] > pr[0]
            # full alternation, in whichever direction the top sets
            if succ_top:
                seq = [x for pair in zip(cu, pr) for x in pair]
            else:
                seq = [x for pair in zip(pr, cu) for x in pair]
            ok = all(seq[i] > seq[i + 1] for i in range(len(seq) - 1))
            print(f"   n={prev[0]}->{n}, common degree {len(rts)}: "
                  f"successor holds larger top zero = {succ_top}, "
                  f"strict alternation = {ok}")
            print(f"      n={prev[0]}: {[str(sp.N(x, 12)) for x in pr]}")
            print(f"      n={n}: {[str(sp.N(x, 12)) for x in cu]}")
            assert ok, f"alternation fails at n={prev[0]}->{n}"
            expect = (a > b)
            assert succ_top == expect, (
                f"direction is {succ_top}, sign(a-b) predicts {expect} "
                f"at n={prev[0]}->{n}")
        prev = (n, rts)
    assert found > 0, f"{label}: no equal-degree step in range"
    print(f"   -> {found} equal-degree step(s), direction matches sign(a-b) in all")


# numerator-dominant: absorbed at p = 0, successor holds the larger top zero
study([sp.Integer(4), sp.Integer(3), sp.Integer(2), sp.Integer(1)],
      [sp.Integer(1)], 3, 7, 11, "numerator-dominant")

# denominator-dominant: absorbed at p = 1, the REFLECTED direction
study([sp.Integer(1)],
      [sp.Integer(4), sp.Integer(3), sp.Integer(2), sp.Integer(1)], 3, 7, 11,
      "denominator-dominant")

print("=" * 72)
print("VERDICT: the direction in eq:equal-degree-alternation is decided by")
print("sign(a-b), not universal.  As written it holds for a > b only; for b > a")
print("the reflected chain holds, the two being exchanged by eq:D-duality.")
print("For a = b the equal-degree case does not occur at all.")
