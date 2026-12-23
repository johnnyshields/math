"""Exact (polynomial over QQ, R_0 = 1): for the smallest non-half coequal pair
a = ((2,3,2,1),(0,1,0)), b = ((3,2,2,1),(1,0,0)) the cutoff-two current J_2 vanishes identically
while H_1, H_2 do not.  Hence LandingFirstSplice (which forces J_2 != 0) is false for this pair, and
H_2 != 0 cannot be derived from a first graded J_2 part for every non-half coequal pair.
Also asserts coequality (equal Schur polynomials) and b != half(a)."""
import sympy as sp

def beta(r, g):
    n = len(r) - 1
    zeta = [sum(r[k + 1] - g[k] for k in range(i, n)) for i in range(n + 1)]
    xi = [zeta[i] + r[i] for i in range(n + 1)]
    return xi, zeta

a = ((2, 3, 2, 1), (0, 1, 0)); b = ((3, 2, 2, 1), (1, 0, 0))
xa, za = beta(*map(list, a)); xb, zb = beta(*map(list, b))
M = xa[0]; assert xb[0] == M
Rs = sp.symbols("R1:%d" % (M + 1)); R = [sp.Integer(1)] + list(Rs)
mat = lambda xi, ze: sp.Matrix(len(xi), len(xi), lambda i, l: R[xi[i] - ze[l]] if xi[i] - ze[l] >= 0 else 0)
ma, mb = mat(xa, za), mat(xb, zb)
assert sp.expand(ma.det() - mb.det()) == 0
assert b != (a[0][::-1], a[1][::-1])
ada, adb = ma.adjugate(), mb.adjugate()
A = lambda xi, ze, ad, j, k: ad[ze.index(k), xi.index(j)] if (j in xi and k in ze) else 0
U = [sp.Integer(1)]
for n in range(1, M + 1):
    U.append(sp.expand(-sum(R[i] * U[n - i] for i in range(1, n + 1))))
def fam(aa, L):
    t = 0
    for k in range(aa, M + 1):
        for j in range(M + 1):
            d = sp.expand(A(xa, za, ada, j, k) - A(xb, zb, adb, j, k)); i = j - k + aa - 1
            if d != 0 and i >= 0:
                t += d * L[i]
    return sp.expand(-t)
J2 = fam(2, R); H1 = fam(1, U); H2 = fam(2, U)
print("M =", M, " J2 =", J2, " H1 nonzero:", H1 != 0, " H2 nonzero:", H2 != 0)
assert J2 == 0 and H1 != 0 and H2 != 0
print("PASS")
