"""The scope of the three clauses around the finite reconstruction.

Three scope questions, each settled by computation rather than by reading.

1.  At a nonrational symbol with R < infinity the rank bound gives k >= R, so the
    subterminal degree statement (which carries k < R) does not apply.  Does
    deg P_{n,k} = n - k hold there anyway?  It does, and thm:riesz is what
    supplies it.

2.  Does the normalized zero measure mu_{n,k} depend on nonrationality, or only
    on the guard attached to the ordered zero list -- a nonzero P_{n,k} of degree
    n - k with real zeros?  Only the latter, so the measure is available on
    rational strata too.

3.  Does the zero-multiset identification between the reconstructed pencil and
    P_{n,k} hold at EVEN k?  It does: the reconstruction dhat_r = d_r / d_1^r is a
    dilation in z and the pencil variable is p, so the zero set in p is fixed.
    That is why the identification is stated without a parity restriction and
    only the measure clause keeps odd k.

Run: python3 verify_spectrum_identity_parity.py
"""

import sympy as sp

z, p = sp.symbols("z p")


def coeffs(expr, M):
    ser = sp.series(expr, z, 0, M + 1).removeO()
    q = sp.Poly(sp.expand(ser), z)
    return [q.coeff_monomial(z**m) for m in range(M + 1)]


def pencil(d, n, k):
    """det[c_{k+j-i}], c_0 = 1, c_m = p*d_m -- the staircase determinant."""
    M = sp.zeros(n, n)
    for i in range(n):
        for j in range(n):
            m = k + j - i
            M[i, j] = (sp.Integer(1) if m == 0
                       else (p * d[m] if 0 < m < len(d) else sp.Integer(0)))
    return sp.expand(sp.det(M))


def P(d, n, k):
    v = pencil(d, n, k)
    return sp.expand(sp.cancel(v / p**k)) if v != 0 else sp.Integer(0)


print("=" * 72)
print("nonrational, R < infinity, k >= R : does deg P = n-k hold?")
print("=" * 72)
d = coeffs(sp.exp(z), 16)          # D = e^z : nonrational, a = b = 0, R = 0
for (n, k) in [(2, 1), (3, 1), (4, 1), (4, 3), (5, 3)]:
    Pp = P(d, n, k)
    deg = sp.Poly(Pp, p).degree() if Pp != 0 else None
    print(f"  e^z  (n,k)=({n},{k})  k>=R=0  deg P = {deg}, n-k = {n-k}, "
          f"match={deg == n-k}")
    assert deg == n - k
print("  -> the degree holds on this branch, and thm:riesz is the step that")
print("     supplies it.  A live domain, not an empty one.\n")

print("=" * 72)
print("does mu_{n,k} need nonrationality, or only real zeros of full count?")
print("=" * 72)
# A RATIONAL symbol on which the ordered zero list exists: (1+z)/(1-z), k=1.
dr = coeffs((1 + z) / (1 - z), 12)
Pp = P(dr, 3, 1)
rts = sp.roots(sp.Poly(Pp, p))
tot = sum(rts.values())
print(f"  D=(1+z)/(1-z) rational, (n,k)=(3,1): P = {sp.factor(Pp)}")
print(f"    roots {rts}, counted with multiplicity = {tot} = n-k = {3-1}")
assert tot == 2
mu = [(r, sp.Rational(m, tot)) for r, m in rts.items()]
print(f"    so mu_(n,k) = {mu} is well defined here with D RATIONAL")
print("  -> the formula needs only a nonzero P of degree n-k with real zeros,")
print("     which is exactly the guard on the ordered zero list, so the")
print("     measure is available on rational strata as well.\n")

print("=" * 72)
print("does the zero-multiset identification hold at EVEN k?")
print("=" * 72)
# reconstructed coefficients are dhat_r = d_r / d_1^r, a pure dilation in z;
# the pencil variable is p, so the zero set in p must be unchanged.
D = ((1 + 2 * z) * (1 + 3 * z)) / ((1 - z) * (1 - 4 * z))   # a=b=R=2, even
d = coeffs(D, 14)
d1 = d[1]
dhat = [d[r] / d1**r for r in range(len(d))]
for (n, k) in [(4, 2), (5, 2)]:
    A = P(d, n, k)
    B = P(dhat, n, k)
    ra = sp.roots(sp.Poly(A, p))
    rb = sp.roots(sp.Poly(B, p))
    ratio = sp.simplify(sp.cancel(A / B))
    print(f"  (n,k)=({n},{k}) even:  zeros(original) = {ra}")
    print(f"                      zeros(reconstructed) = {rb}")
    print(f"                      A/B = {ratio}  (constant in p: "
          f"{sp.diff(ratio, p) == 0})")
    assert ra == rb, "even-rank zero sets should agree"
    assert sp.diff(ratio, p) == 0, "should differ by a p-free constant"
print("  -> the identification holds at even k as well: the reconstruction is a")
print("     dilation in z and leaves the zero set in p fixed, so the")
print("     zero-multiset clause is stated without a parity restriction.\n")

print("All assertions passed.")
