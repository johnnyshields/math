"""What survival supplies, and what it does not.

rem:beyond-survival separates two consequences that are easy to conflate.

The DEGREE count deg P_{n,k} = n - k persists on the remark's domain -- mu = mu_f,
odd k, n > k, nonzero pencil -- whether or not rank k survives: a nonrational
symbol survives at every degree, and a rational one with a nonvanishing pencil
has k <= R.

SIMPLICITY is the consequence survival does not settle on its own.  The result
quoted in subsec:setup-symbols carries k < R, and at the balanced terminal rank
k = R survival holds while the zeros coalesce.

Run: python3 verify_survival_simplicity_terminal.py
"""

import sympy as sp

z, p = sp.symbols("z p")


def coeffs(expr, M):
    ser = sp.series(expr, z, 0, M + 1).removeO()
    q = sp.Poly(sp.expand(ser), z)
    return [q.coeff_monomial(z**m) for m in range(M + 1)]


def entry(d, m, with_p):
    if m < 0:
        return sp.Integer(0)
    if with_p:
        return sp.Integer(1) if m == 0 else p * d[m]
    return d[m] if m < len(d) else sp.Integer(0)


def det_block(d, n, k, with_p):
    M = sp.zeros(n, n)
    for i in range(n):
        for j in range(n):
            M[i, j] = entry(d, k + j - i, with_p)
    return sp.expand(sp.det(M))


print("=" * 70)
print("Does survival supply simplicity?")
print("=" * 70)
# D = (1+z)/(1-z): a = b = 1, R = 1, rational, balanced terminal at k = R = 1.
d = coeffs((1 + z) / (1 - z), 12)
n, k = 3, 1
D_nk = det_block(d, n, k, with_p=False)      # Delta_{n,k}
D_kn = det_block(d, k, n, with_p=False)      # Delta_{k,n}, complementary block
cd = det_block(d, n, k, with_p=True)
P = sp.expand(sp.cancel(cd / p**k))
roots = sp.roots(sp.Poly(P, p))
print(f"D(z)=(1+z)/(1-z):  a=b=1, R=1, so k=1 is the BALANCED TERMINAL rank (k=R)")
print(f"  Delta_({n},{k}) = {D_nk} > 0 ?  {D_nk > 0}")
print(f"  Delta_({k},{n}) = {D_kn} > 0 ?  {D_kn > 0}   -> rank {k} SURVIVES at degree {n}")
print(f"  P_({n},{k}) = {sp.factor(P)}   roots = {roots}")
assert D_nk > 0 and D_kn > 0, "survival should hold"
assert any(m >= 2 for m in roots.values()), "expected a repeated zero"
print("  -> survival HOLDS yet the zero is double, so survival alone does NOT")
print("     supply simplicity.  The quoted result carries k < R, and here k = R.\n")

print("=" * 70)
print("Is the degree count n-k guaranteed on the remark's domain?")
print("=" * 70)
# Both witnesses currently in the text, plus the new one: check deg P = n - k.
cases = [("(1+z)^3", (1 + z) ** 3, 5, 3),
         ("1/(1-2z)", 1 / (1 - 2 * z), 2, 1),
         ("(1+z)/(1-z)", (1 + z) / (1 - z), 3, 1)]
for name, expr, n, k in cases:
    dd = coeffs(expr, 3 * n + 6)
    cd = det_block(dd, n, k, with_p=True)
    if cd == 0:
        print(f"  {name}: pencil vanishes at (n,k)=({n},{k}) -- outside the domain")
        continue
    Pp = sp.expand(sp.cancel(cd / p**k))
    deg = sp.Poly(Pp, p).degree()
    print(f"  {name}: (n,k)=({n},{k})  deg P = {deg}, n-k = {n-k}  match={deg == n-k}")
    assert deg == n - k, "degree should equal n-k on the domain"
print("  -> in every nonvanishing case checked the degree IS n-k, so the")
print("     degree count is a consequence of the domain, not of survival.\n")

print("All assertions passed.")
