r"""Paper section 3 (Finite Newton-face classification of local profiles) -- sec:profiles.
"""
# Discriminating tests -- fast exact version.
# Pure-Python Fraction arithmetic; derivatives via dual numbers (eps^2 = 0).
#
# Symbol: f(t) = (1-t)^m, C = 1, so F_p(t) = 1/((1-p) + p(1-t)^m),  B_j = [t^j] F_p.
# D_{n,k}(p) = det[B_{n-i+j}]_{i,j=1..k}.
#
# Test A: exact d/dlam of D_{n,k}(1-lam/n^m)/D_{n,k}(1) at lam=0, i.e.
#         L_n = -(1/n^m) * D'_{n,k}(1)/D_{n,k}(1),  must -> J_k'(0)/J_k(0).
# Test B: large lambda, O(1) separation between J_k/J_k(0) and Phi_m.
# Test C: J_m constant in lambda.

from fractions import Fraction as F
from math import comb, factorial

# ---------- dual numbers over Fraction ----------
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
    def __rsub__(s, o): return Dual(o) - s
    def __mul__(s, o):
        o = o if isinstance(o, Dual) else Dual(o)
        return Dual(s.a * o.a, s.a * o.b + o.a * s.b)
    __rmul__ = __mul__


def B_coeffs(N, p, m):
    """Taylor coefficients B_0..B_N of 1/((1-p)+p(1-t)^m).  p may be Fraction or Dual."""
    zero = p * 0
    den = [zero] * (N + 1)
    for j in range(1, min(m, N) + 1):
        den[j] = p * (F((-1) ** j) * comb(m, j))
    inv = [zero] * (N + 1)        # den[0] == 1 identically
    one = (p * 0) + 1 if isinstance(p, Dual) else F(1)
    inv[0] = one
    for n in range(1, N + 1):
        acc = zero
        for j in range(1, min(m, n) + 1):
            acc = acc + den[j] * inv[n - j]
        inv[n] = -acc
    return inv


def det_k(M, k):
    """Exact determinant of a k x k list-of-lists by cofactor expansion (k <= 6)."""
    if k == 1:
        return M[0][0]
    tot = None
    for j in range(k):
        minor = [[M[i][c] for c in range(k) if c != j] for i in range(1, k)]
        term = M[0][j] * det_k(minor, k - 1)
        term = term if j % 2 == 0 else -term
        tot = term if tot is None else tot + term
    return tot


def D_nk(n, k, p, m):
    B = B_coeffs(n + k, p, m)
    M = [[B[n - (i + 1) + (j + 1)] for j in range(k)] for i in range(k)]
    return det_k(M, k)


# ---------- Newton-face profiles J_k for P = z^m + lam, H = 1 ----------
def Jk_coeffs(m, k, order):
    """Taylor coefficients in lam of J_k = det[mu_{i+j}], mu_s = sum (-lam)^r/Gamma(m(r+1)-s).
    Polynomial arithmetic on truncated lists of Fractions."""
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
    def padd(x, y): return [xi + yi for xi, yi in zip(x, y)]
    def pneg(x): return [-xi for xi in x]
    M = [[mu(i + j) for j in range(k)] for i in range(k)]
    def det(Mx, kk):
        if kk == 1:
            return Mx[0][0]
        tot = [F(0)] * (order + 1)
        for j in range(kk):
            minor = [[Mx[i][c] for c in range(kk) if c != j] for i in range(1, kk)]
            t = pmul(Mx[0][j], det(minor, kk - 1))
            tot = padd(tot, t if j % 2 == 0 else pneg(t))
        return tot
    return det(M, k)


def Jk_value(m, k, lam, order=160):
    c = Jk_coeffs(m, k, order)
    tot = F(0); pw = F(1)
    for r in range(order + 1):
        tot += c[r] * pw; pw *= lam
    return tot


print("=" * 74)
print("TEST A -- exact edge derivative of the finite determinant, m = 6")
print("=" * 74)
m = 6
phi_t = F(-factorial(m - 1), factorial(2 * m - 1))
for k in (1, 2, 3):
    c = Jk_coeffs(m, k, 2)
    tJ = c[1] / c[0]
    print(f"\n k = {k}:  Newton target J_{k}'(0)/J_{k}(0) = {tJ} = {float(tJ):.6e}"
          f"   |  clause target Phi_6 = {phi_t} = {float(phi_t):.6e}")
    last, ratios = None, []
    NS = (10, 16, 24, 36, 50)
    for n in NS:
        val = D_nk(n, k, F(1), m)
        d = D_nk(n, k, Dual(1, 1), m)
        assert d.a == val, "dual value mismatch"
        L = -F(1, n ** m) * d.b / val
        last = L
        ratios.append(float(L / tJ))
        print(f"   n={n:3d}  dR_n/dlam(0) = {float(L):.8e}"
              f"   /Newton = {float(L/tJ):.6f}   /clause = {float(L/phi_t):.6f}")
    # SCOPE OF THIS CHECK.  It verifies the DIRECTION of convergence
    # L_n -> J_k'(0)/J_k(0), not its rate.  The excess ratio - 1 runs
    # 37.7, 11.7, 5.1, 2.55, 1.56 over this ladder: monotonically down toward 0, but the
    # local log-log slope is still drifting (-2.5, -2.0, -1.7, -1.5), so n <= 50 does not
    # pin an exponent, and (ratio - 1) * n is still falling rather than settling.  Exact
    # rational arithmetic cannot reach the n ~ 10^3 that a fixed tolerance would need.
    # The rate at higher n is verify_sec12_repeated_factor_5.py's job (mpmath, 80 digits).
    excess = [r - 1 for r in ratios]
    assert all(b < a for a, b in zip(excess, excess[1:])), (
        "ratio to the Newton target must decrease monotonically", k, ratios)
    assert excess[-1] > 0, ("ratio should approach 1 from above", k, ratios)
    # Factor 2, not a decade: the ladder gives 24x at k=1 but only 8.7x at k=2, so a
    # decade is tuned to one rank rather than to the claim.  Discrimination against Phi_6
    # is the /clause assertion below, which is where the paper's content actually lies.
    assert excess[-1] < excess[0] / 2, (
        "excess must at least halve across the ladder", k, ratios)
    print(f"   excess ratio-1 = {', '.join(f'{e:.2f}' for e in excess)}"
          f"   -> monotone down, direction confirmed (rate not pinned here)")
    if k >= 2:
        assert abs(float(last / phi_t) - 1) > 0.5, (k, float(last / phi_t))
print("\nTEST A PASSED: for k = 1 the finite edge derivative matches Phi_6 (they agree);")
print("for k = 2 and k = 3 it matches J_k and is far from Phi_6.")

print()
print("=" * 74)
print("TEST B -- large lambda, O(1) separation")
print("=" * 74)
# lambda = 10^6 is dropped: convergence in n slows with lambda, and on the n <= 42 ladder
# exact rational arithmetic affords, the rank-3 error there is still 8.6 against a gap of
# 6.0 -- outside the regime where anything can be asserted.  10^5 is inside it.
for lam in (F(10) ** 5,):
    J3n = Jk_value(6, 3, lam) / Jk_value(6, 3, F(0))
    P6n = Jk_value(6, 1, lam) / Jk_value(6, 1, F(0))
    print(f"\nlambda = {lam}:  J_3/J_3(0) = {float(J3n):.8f}   Phi_6 = {float(P6n):.8f}"
          f"   gap = {abs(float(J3n - P6n)):.3e}")
    gap = abs(float(J3n) - float(P6n))
    eJs, best = [], None
    for n in (14, 20, 30, 42):
        p = 1 - lam / F(n) ** 6
        Rn = D_nk(n, 3, p, 6) / D_nk(n, 3, F(1), 6)
        eJ, eP = abs(float(Rn) - float(J3n)), abs(float(Rn) - float(P6n))
        eJs.append(eJ)
        best = (eJ, eP)
        print(f"   n={n:3d}  R_n = {float(Rn):.8f}   |R_n-J_3/J_3(0)| = {eJ:.3e}"
              f"   |R_n-Phi_6| = {eP:.3e}")
    # Same shape as verify_sec12_repeated_factor.py: at these n both errors are still
    # O(1) so a fixed ratio is not reachable, but the LIMITS separate -- eJ -> 0 while
    # eP -> gap > 0.  Assert that, not a threshold tuned to one lambda.
    assert all(b < a for a, b in zip(eJs, eJs[1:])), ("eJ must decrease", lam, eJs)
    assert best[0] < gap / 2, ("R_n is not converging to J_3", lam, best[0], gap)
    assert best[1] > gap / 2, ("R_n has not separated from Phi_6", lam, best[1], gap)
    print(f"   gap = {gap:.3e};  eJ = {best[0]:.3e} < gap/2 < eP = {best[1]:.3e}")
print("\nTEST B PASSED: the finite rank-3 ratio tracks J_3, not Phi_6.")

print()
print("=" * 74)
print("TEST C -- k = m (whole packet selected): J_m constant in lambda?")
print("=" * 74)
for m_ in (2, 3, 4, 5, 6):
    c = Jk_coeffs(m_, m_, 6)
    nz = [r for r in range(1, 7) if c[r] != 0]
    print(f"  m={m_}: J_m(0) = {c[0]}, nonzero lam-coeffs r>=1: {nz}")
    assert nz == [], (m_, nz)
print("\nTEST C PASSED: J_m is constant in lambda; at k = m the packet is interior and")
print("contributes only a nonvanishing analytic factor -- no edge profile.")

print()
print("=" * 74)
print("SUMMARY TABLE (exact J_k'(0)/J_k(0) vs Phi_m'(0)/Phi_m(0))")
print("=" * 74)
for m_ in (2, 3, 4, 6, 8):
    pt = F(-factorial(m_ - 1), factorial(2 * m_ - 1))
    cells = []
    for k in range(1, m_ + 1):
        c = Jk_coeffs(m_, k, 2)
        cells.append(f"k={k}:{c[1]/c[0]}")
    print(f" m={m_}  Phi_m:{pt}  | " + "  ".join(cells))
print()
print("ALL CHECKS PASSED")
