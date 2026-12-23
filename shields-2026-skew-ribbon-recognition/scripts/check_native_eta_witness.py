"""Witness r=3, v=2, s=t=1, coarse flags X=(6,5,2), Y=(3,1,0): A-valuation of the
native-right cleared coefficient det(Gm) * adj(Gm)_{y0,x} against the GoodAt
normalization A^{|nu|}, under two accountings of the eta factor.

Gm = A*T with T_{xy} = f_{x-y} (f_0 = 1, f_{k<0} = 0); eta = eps*A/B, and
eta*det(T) is the native scalar e (eEta_detT_clear).
"""
import sympy as sp
A = sp.Symbol('A')
X, Y = (6, 5, 2), (3, 1, 0)
m = 3
f = {k: sp.Symbol('f%d' % k) for k in range(1, 8)}
fv = [f[k] for k in sorted(f)]
def F(k): return 1 if k == 0 else (0 if k < 0 else f[k])
T = sp.Matrix(m, m, lambda a, b: F(X[a] - Y[b]))
G = A * T
detT = sp.expand(T.det())
y0 = Y.index(min(Y))
found = {}
for a, x in enumerate(X):
    if x == max(X): continue
    cofT = sp.expand(T.cofactor(a, y0))      # adj(T)_{y0,a}
    P = sp.Poly(sp.expand(detT * cofT), *fv)
    for mon, c in P.terms():
        if sum(mon) == 2 * m - 1:
            found[(x, mon)] = c
print("length-5 monomials of det(T)*adj(T)_{y0,x}, x != M:", len(found))
for (x, mon), c in sorted(found.items()):
    print(" x=%d" % x, {k: e for k, e in zip(sorted(f), mon) if e}, "coeff", c)
assert found, "witness has no all-pivot monomial"
# A-valuation bookkeeping in the cleared form of the Lean tree (TotalClear):
#   main:         Xi-cleared term has A^(2m-2), top monomials have |nu_T| <= 2m-2
#   native-right: D * eNatRightX = (A^m det T)(A^(m-1) adj T) -> A^(2m-1); eta's single A
#                 (eEta_detT_clear: eta*det(T)*A^m*B = +-A*det(Gm)) is this one extra A.
val_main, val_native = 2 * m - 2, 2 * m - 1
nu_max = 2 * m - 1
print("normalized valuation (val - |nu|) on a length-%d monomial: main-type %d, native %d"
      % (nu_max, val_main - (2 * m - 2), val_native - nu_max))
print("native coefficient divisible by A after A^|nu| normalization:", val_native - nu_max >= 1)

# Weight selection.  Total weight K0 = 2(sum X - sum Y) - 2*L0 (NativeRightTop); coarse weight of
# det(T)*adj(T)_{y0,x} is (sum X - sum Y) + (sum X - x - sum Y) = 18 - x; the kernel carries the rest.
sX, sY = sum(X), sum(Y)
for (x, mon) in sorted(found):
    wt = sum(k * e for k, e in zip(sorted(f), mon))
    assert wt == 2 * (sX - sY) - x
for L0 in (1, 2):
    K0 = 2 * (sX - sY) - 2 * L0
    for x in (2, 5):
        print("L0=%d x=%d: kernel weight %d (free weight zero iff 0)" % (L0, x, K0 - (2 * (sX - sY) - x)))

# Reading R1 (the paper's): reduce the f-coefficient at A of the TRUE scalar; the coarse cofactors
# are A-free polynomials in the shared alphabet and only the kernel monomial carries A^{|nu_K|}.
# After the constant clearing A^(2m-2): main coarse part is A^0, native-right coarse part is A^1
# (eta), at EVERY coarse monomial, so at nu_K = empty native vanishes mod A and main survives.
Gm = A * T
adjG = Gm.adjugate()
for a in range(m):
    e_nat = sp.expand(sp.Mul(sp.expand(Gm.det()), adjG[y0, a]))
    e_main = sp.expand(adjG[y0, a] * adjG[a, y0])
    for expr, v in ((e_nat, 2 * m - 1), (e_main, 2 * m - 2)):
        if expr != 0:
            assert sp.simplify(expr / A**v).free_symbols.isdisjoint({A}), (a, v)
print("R1: Gm-cleared native coarse part is exactly A^%d * (A-free), main A^%d * (A-free)"
      % (2 * m - 1, 2 * m - 2))
