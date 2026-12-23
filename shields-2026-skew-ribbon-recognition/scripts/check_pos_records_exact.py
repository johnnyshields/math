"""Exact check (rational h) of the positive-finer record identification against the
e-chain definitions: bordered matrix [[N,Q0],[P,H]] with alternating B+/B- native blocks,
rows/cols in `nativeBlock` order, K_Q = h(Q+row-col), restoreKernel = V0 K U0, versus the
coefficient [z^E] H P_x P_{M-y}, P_n = [P]_{< n r + v}, P = z^t - sum g z^{c+l r}.
Run: nice taskset -c 1 python3 -I check_pos_records_exact.py"""
import random
from fractions import Fraction as Fr
import sympy as sp

random.seed(3)
r, v, t = 7, 3, 1
s = v - t
Bp, Bm, Cp, Cm = [3], [5], [0], [5]
B0 = set(Bp) | set(Bm); C0 = set(Cp) | set(Cm)
assert {(v - b) % r for b in B0} == C0
M = 3
NH = 200
h = [Fr(1)] + [Fr(random.randint(-9, 9), random.randint(1, 5)) for _ in range(NH)]
def H(n):
    return h[n] if 0 <= n < len(h) else Fr(0)

# chart: P = z^t - sum g[c,l] z^{c+l r}, [z^n]HP = 0 on residues of B0
L = M + 3
g = {}
def posS(n):
    val = H(n - t)
    for (c, l), gv in g.items():
        val -= gv * H(n - c - l * r)
    return val
Cl = sorted(C0); Bl = sorted(B0)
for l in range(L):
    # unknown g[c,l], c in C0, so that posS(b + l r)=0 for b in B0
    syms = {c: sp.Symbol(f"x{c}") for c in Cl}
    eqs = []
    for b in Bl:
        n = b + l * r
        e = sp.Rational(posS(n).numerator, posS(n).denominator)
        for c in Cl:
            e -= syms[c] * sp.Rational(H(n - c - l * r).numerator, H(n - c - l * r).denominator)
        eqs.append(e)
    sol = sp.solve(eqs, list(syms.values()), dict=True)[0]
    for c in Cl:
        x = sol[syms[c]]; g[(c, l)] = Fr(int(x.p), int(x.q))

def blocks(Xp, Xm):
    out = []
    for a in range(2 * M + 1):
        j = a // 2
        out += [r * j + b for b in (Xp if a % 2 == 0 else Xm)]
    return sorted(out)
Rr = blocks(Bp, Bm); Cc = blocks(Cp, Cm)
assert len(Rr) == len(Cc)
k = len(Rr)

def run(xs, ys, Q):
    n = k + len(xs)
    rows = [Fr(x) for x in Rr] + [r * x + s for x in xs]
    cols = [Fr(x) for x in Cc] + [r * y + t for y in ys]
    K = sp.Matrix(n, n, lambda i, j: sp.Rational(H(int(Q + rows[i] - cols[j])).numerator, H(int(Q + rows[i] - cols[j])).denominator))
    N = sp.Matrix(k, k, lambda i, j: sp.Rational(H(int(Rr[i] - Cc[j])).numerator, H(int(Rr[i] - Cc[j])).denominator))
    assert N.det() != 0
    Q0 = sp.Matrix(k, len(ys), lambda i, y: sp.Rational(H(int(Rr[i] - r * ys[y] - t)).numerator, H(int(Rr[i] - r * ys[y] - t)).denominator))
    P = sp.Matrix(len(xs), k, lambda x, j: sp.Rational(H(int(r * xs[x] + s - Cc[j])).numerator, H(int(r * xs[x] + s - Cc[j])).denominator))
    Ni = N.inv()
    V0 = sp.Matrix.hstack(-(P * Ni), sp.eye(len(xs)))
    U0 = sp.Matrix.vstack(-(Ni * Q0), sp.eye(len(ys)))
    return V0 * K * U0

def coeff(E, n, m):
    # [z^E] H P_n P_m, P_n = [P]_{< n r + v}
    def Pn(nn):
        d = {t: Fr(1)}
        for (c, l), gv in g.items():
            if c + l * r < nn * r + v:
                d[c + l * r] = d.get(c + l * r, 0) - gv
        return d
    A, B = Pn(n), Pn(m)
    tot = Fr(0)
    for ea, ca in A.items():
        for eb, cb in B.items():
            tot += ca * cb * H(E - ea - eb)
    return tot

for tau_minus_v in (0, 2, -1, 1):
    Q = M * r + tau_minus_v           # Q = M r + tau - v
    xs = [1, 2, 3]; ys = [0, 1, 2]
    ker = run(xs, ys, Q)
    ok = True
    for ix, x in enumerate(xs):
        for iy, y in enumerate(ys):
            E = Q + r * x - r * y + v
            c = coeff(E, x, M - y)
            lhs = Fr(int(ker[ix, iy].p), int(ker[ix, iy].q))
            if lhs != c:
                ok = False; print("MISMATCH", tau_minus_v, x, y, lhs, c)
    print("Q-v-offset", tau_minus_v, "ok" if ok else "FAIL")
