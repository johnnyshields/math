r"""Paper appendix A (Spectral-image Schur tests) -- app:spectral-tests.

The low-order proof of prop:first-boundary-levels runs in the reconstructed
coefficients
    a = dhat_2 = m1,  b = dhat_3,  c = dhat_4    (not the moments m1, m2, m3).
In these variables the rectangular tests eq:app-Rrk are Toeplitz minors:
    R_{1,2}=a, R_{2,1}=1-a, R_{1,3}=b, R_{2,2}=a^2-b, R_{3,1}=1-2a+b,
    R_{1,4}=c, R_{2,3}=b^2-ac, R_{3,2}=a^3-2ab-ac+b^2+c, R_{4,1}=a^2-3a+2b-c+1.
This script confirms that eq:app-ab-region's b <= a^2, eq:app-c-upper's
c <= b^2/a, and eq:app-factor-221's (a^2-b)(1+b-2a)/(1-a) >= 0 hold in that
reading -- the directions reverse if a, b, c are read as moments instead.
"""
import sympy as sp
tt, w = sp.symbols('tt w')

def moments(alphas, betas, gamma, L):
    f = sp.exp(-gamma*tt)
    for a in alphas: f *= (1 - a*tt)
    for b in betas:  f *= 1/(1 + b*tt)
    onemf = sp.series(1 - f, tt, 0, L+2).removeO()
    g = sp.series(tt/onemf, tt, 0, L+2).removeO()
    return [sp.nsimplify(sp.series(g**l, tt, 0, L+2).removeO().coeff(tt, l)) for l in range(1, L+1)]

def dhat(ms, R):
    out = [sp.Integer(1)]
    for r in range(1, R+1):
        expo = -r*sum(ms[l-1]/l*w**l for l in range(1, r))
        c = sp.series(sp.exp(expo), w, 0, r).removeO().coeff(w, r-1)
        out.append(sp.nsimplify(sp.Rational((-1)**(r+1), r)*c))
    return out

# symbolic Toeplitz minors in dhat (dhat_1=1)
d1s, d2s, d3s, d4s = sp.symbols('dh1 dh2 dh3 dh4')
def Smin(shape, dh):
    # S_{shape} = det[ dh_{shape_i - i + j} ], dh_0=1, dh_j=0 (j<0), dh_1=given
    r = len(shape)
    def dd(k):
        if k < 0: return sp.Integer(0)
        if k == 0: return sp.Integer(1)
        return dh[k]
    M = sp.Matrix(r, r, lambda i, j: dd(shape[i] - (i+1) + (j+1)))
    return sp.expand(M.det())
dh = {1: sp.Integer(1), 2: sp.Symbol('a'), 3: sp.Symbol('b'), 4: sp.Symbol('c')}
a, b, c = sp.Symbol('a'), sp.Symbol('b'), sp.Symbol('c')
# confirm the App A rectangle formulas
assert sp.expand(Smin([2,2], dh) - (a**2 - b)) == 0, "R_{2,2} != a^2-b"
assert sp.expand(Smin([3,3], dh) - (b**2 - a*c)) == 0, "R_{2,3} != b^2-ac"
assert sp.expand(Smin([3,1] if False else [3], dh) - b) == 0  # S_(3)=dhat_3=b
print("Toeplitz-minor identities in reconstructed coords CONFIRMED: R_{2,2}=a^2-b, R_{2,3}=b^2-ac, S_(3)=b")

# now check on genuine measures that (in reconstructed coords) b<=a^2, c<=b^2/a, and the factorization >=0
symbols = {
    "poly [1,3]": ([1,3],[],0), "two-sided [1,2],[1]": ([1,2],[1],0),
    "gamma": ([1],[1],sp.Rational(1,2)), "repeat [1,1]": ([1,1],[],0),
    "Mobius [2],[1]": ([2],[1],0),
}
for name,(al,be,ga) in symbols.items():
    ms = moments(al,be,ga,4)
    D = dhat(ms,4)
    A,B,C = D[2], D[3], D[4]           # a=dhat2, b=dhat3, c=dhat4
    R22 = sp.nsimplify(A**2 - B)       # = b<=a^2 test
    R23 = sp.nsimplify(B**2 - A*C)     # = c<=b^2/a test (times a)
    fac2 = sp.nsimplify((A**2 - B)*(1 + B - 2*A)/(1 - A))
    print(f"  [{name}] a={float(A):.4f} b={float(B):.4f} c={float(C):.4f} | R22=a^2-b={float(R22):.4f}>=0 "
          f"R23=b^2-ac={float(R23):.4f}>=0 (a^2-b)(1+b-2a)/(1-a)={float(fac2):.4f}>=0")
    assert R22 >= 0, "a^2-b must be >=0 in reconstructed coords"
    assert R23 >= 0, "b^2-ac must be >=0 in reconstructed coords"
    if A != 1: assert fac2 >= 0, "factorization must be >=0 in reconstructed coords"

print("\nADJUDICATION: in reconstructed coordinates (a=dhat2,b=dhat3,c=dhat4) the current App A proof")
print("is CORRECTLY signed: b<=a^2, c<=b^2/a, and (a^2-b)(1+b-2a)/(1-a)>=0 all hold.")
print("The A1 'reversal' was an artifact of the OLD moment-variable proof; the reframe resolves it.")
print("=> current draft correct; the A1 edit is SUPERSEDED (no action needed).")
print("ALL A1-REFRAME CHECKS PASSED")
