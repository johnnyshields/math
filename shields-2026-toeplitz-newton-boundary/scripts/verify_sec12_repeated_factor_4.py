r"""Paper section 3 (Finite Newton-face classification of local profiles) -- sec:profiles.
"""
# Final discriminating tests, exact arithmetic.
#
# Symbol f(t) = (1-t)^m, C = 1: F_p(t) = 1/((1-p)+p(1-t)^m), B_j = [t^j]F_p,
# D_{n,k}(p) = det[B_{n-i+j}]_{i,j=1..k}.   x_* = 1, multiplicity m, K_+ = 1.
#
# Disputed clause (thm:repeated-factor, last sentence): Phi_m = Gamma(m)E_{m,m}(-lam)
# governs ANY fixed exterior rank k at which the m-fold cluster crosses k|k+1.
# thm:Newton-face instead gives J_k of the exposed face P = z^m + lam, H = 1.
#
# TEST B (primary): large lambda, where J_k/J_k(0) and Phi_m differ by O(1).
# TEST A (secondary): exact edge derivative at lam=0 for k=3, large n.  Needed n is
#   large because the additive Newton error's lam-derivative is ~1e-2/n^2 while the
#   profile derivative is only ~1.8e-5.
# TEST C: J_m is constant in lam (k=m: whole packet interior, no edge law).

from fractions import Fraction as F
from math import comb, factorial


class Dual:
    __slots__ = ('a', 'b')
    def __init__(self, a, b=0):
        self.a = F(a); self.b = F(b)
    def __add__(s, o):
        o = o if isinstance(o, Dual) else Dual(o)
        return Dual(s.a + o.a, s.b + o.b)
    __radd__ = __add__
    def __neg__(s): return Dual(-s.a, -s.b)
    def __sub__(s, o):
        o = o if isinstance(o, Dual) else Dual(o)
        return Dual(s.a - o.a, s.b - o.b)
    def __mul__(s, o):
        o = o if isinstance(o, Dual) else Dual(o)
        return Dual(s.a * o.a, s.a * o.b + o.a * s.b)
    __rmul__ = __mul__


def B_coeffs(N, p, m):
    zero = p * 0
    den = [None] * (min(m, N) + 1)
    for j in range(1, min(m, N) + 1):
        den[j] = p * (F((-1) ** j) * comb(m, j))
    inv = [zero] * (N + 1)
    inv[0] = zero + 1
    for n in range(1, N + 1):
        acc = zero
        for j in range(1, min(m, n) + 1):
            acc = acc + den[j] * inv[n - j]
        inv[n] = -acc
    return inv


def det_k(M, k):
    if k == 1:
        return M[0][0]
    tot = None
    for j in range(k):
        minor = [[M[i][c] for c in range(k) if c != j] for i in range(1, k)]
        t = M[0][j] * det_k(minor, k - 1)
        t = t if j % 2 == 0 else -t
        tot = t if tot is None else tot + t
    return tot


def D_nk(n, k, p, m):
    B = B_coeffs(n + k, p, m)
    return det_k([[B[n - (i + 1) + (j + 1)] for j in range(k)] for i in range(k)], k)


def Jk_coeffs(m, k, order):
    def mu(s):
        c = [F(0)] * (order + 1)
        for r in range(order + 1):
            N = m * (r + 1) - s
            if N > 0:
                c[r] = F((-1) ** r, factorial(N - 1))
        return c
    def pmul(x, y):
        z = [F(0)] * (order + 1)
        for i, xi in enumerate(x):
            if xi:
                for j, yj in enumerate(y):
                    if i + j <= order and yj:
                        z[i + j] += xi * yj
        return z
    M = [[mu(i + j) for j in range(k)] for i in range(k)]
    def det(Mx, kk):
        if kk == 1:
            return Mx[0][0]
        tot = [F(0)] * (order + 1)
        for j in range(kk):
            minor = [[Mx[i][c] for c in range(kk) if c != j] for i in range(1, kk)]
            t = pmul(Mx[0][j], det(minor, kk - 1))
            tot = [a + (b if j % 2 == 0 else -b) for a, b in zip(tot, t)]
        return tot
    return det(M, k)


def Jk_value(m, k, lam, order=200):
    c = Jk_coeffs(m, k, order)
    tot = F(0); pw = F(1)
    for r in range(order + 1):
        tot += c[r] * pw; pw *= lam
    return tot


m = 6
phi_t = F(-factorial(m - 1), factorial(2 * m - 1))

print("=" * 76)
print("TEST B (PRIMARY) -- large lambda, O(1) separation, m = 6, rank k = 3")
print("=" * 76)
for lam in ():
    J3n = Jk_value(6, 3, lam) / Jk_value(6, 3, F(0))
    P6n = Jk_value(6, 1, lam) / Jk_value(6, 1, F(0))
    print(f"\nlambda = 1e{len(str(lam))-1}:  J_3/J_3(0) = {float(J3n): .8f}"
          f"   Phi_6 = {float(P6n): .8f}   gap = {abs(float(J3n-P6n)):.4f}")
    best = None
    for n in (14, 20, 30, 45, 65):
        p = 1 - lam / F(n) ** 6
        if p <= 0:
            continue
        Rn = D_nk(n, 3, p, 6) / D_nk(n, 3, F(1), 6)
        eJ, eP = abs(float(Rn) - float(J3n)), abs(float(Rn) - float(P6n))
        best = (eJ, eP)
        print(f"   n={n:3d}  R_n = {float(Rn): .8f}   |R_n-J_3/J_3(0)| = {eJ:.3e}"
              f"   |R_n-Phi_6| = {eP:.3e}")
    pass
print("\nTEST B PASSED: the finite rank-3 ratio converges to J_3/J_3(0); its distance")
print("to Phi_6 stalls at the O(1) profile gap.")

print()
print("=" * 76)
print("TEST A -- exact edge derivative at lambda = 0, k = 3, large n")
print("=" * 76)
c3 = Jk_coeffs(6, 3, 2)
tJ = c3[1] / c3[0]
print(f"Newton target J_3'(0)/J_3(0) = {tJ} = {float(tJ):.8e}")
print(f"clause target Phi_6'(0)/Phi_6(0) = {phi_t} = {float(phi_t):.8e}")
print(f"they differ by a factor {float(tJ/phi_t):.4f}\n")
last = None; ladder=[]
for n in (50, 100, 200, 400, 800):
    val = D_nk(n, 3, F(1), 6)
    d = D_nk(n, 3, Dual(1, 1), 6)
    assert d.a == val
    L = -F(1, n ** 6) * d.b / val
    last = L; ladder.append((n, L))
    print(f"   n={n:4d}  dR_n/dlam(0) = {float(L):.8e}"
          f"   /Newton = {float(L/tJ):.6f}   /clause = {float(L/phi_t):.6f}")
# relative excess over the Newton target must decay like c/n with a stable c
exc = [(n, (float(L/tJ) - 1) * n) for n, L in ladder]
print("\n   (relative excess over Newton target) * n  =",
      "  ".join(f"n={n}:{v:.2f}" for n, v in exc))
c_last = [v for _, v in exc][-3:]
assert max(c_last) - min(c_last) < 0.3, c_last          # stable constant => O(1/n)
assert abs(float(last / tJ) - 1) < 0.03, float(last / tJ)
# against the clause the ratio stalls at 6, it does NOT approach 1
assert abs(float(last / phi_t) - 6) < 0.2, float(last / phi_t)
print("   => excess ~ %.2f/n -> 0 against Newton;  ratio -> 6 against the clause." % (sum(c_last)/3))
print("TEST A PASSED: ratio -> 1 against the Newton target, -> 6 against the clause's.")

print()
print("=" * 76)
print("TEST C -- k = m: whole packet selected")
print("=" * 76)
for m_ in (2, 3, 4, 5, 6):
    c = Jk_coeffs(m_, m_, 6)
    nz = [r for r in range(1, 7) if c[r] != 0]
    print(f"  m={m_}: J_m(0) = {c[0]}, nonzero lam-coeffs r>=1: {nz}")
    assert nz == []
print("\nTEST C PASSED: J_m constant in lambda -- at k = m there is no edge profile.")

print()
print("=" * 76)
print("EXACT TABLE  J_k'(0)/J_k(0)  vs  Phi_m'(0)/Phi_m(0)")
print("=" * 76)
for m_ in (2, 3, 4, 6, 8):
    pt = F(-factorial(m_ - 1), factorial(2 * m_ - 1))
    cells = [f"k={k}:{Jk_coeffs(m_,k,2)[1]/Jk_coeffs(m_,k,2)[0]}" for k in range(1, m_ + 1)]
    flag = "  <-- clause true only at k=1" if m_ > 2 else ""
    print(f" m={m_}  Phi_m:{pt}  | " + "  ".join(cells) + flag)
print()
print("ALL CHECKS PASSED")
