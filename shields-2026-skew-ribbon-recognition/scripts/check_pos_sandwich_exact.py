r"""Exact check of the adjugate sandwich of the bordered matrix of a positive finer at its two native
flags against  (D dZ)^2 S0 - D^2 dZ (sum_y cap(M-y) A(y,x0) + sum_x A(y0,x) cap(x))
                + D^2 sum_{x,y} A(y0,x) ker(x, M-y) A(y,x0),
with the cap Zmine = Zp/theta; mu_y = [y=0]/theta, nu_x = [x=M]/theta (so the cross terms carry 1/theta and the kernel term 1/theta^2), theta = [H Zp]_v, Zp the cap column [H Zp]_b = [b = s] (b in X_W \ {v}).
Run: nice taskset -c 1 python3 check_pos_sandwich_exact.py"""
import random
from fractions import Fraction as Fr
import sympy as sp

random.seed(11)
r, v, t = 7, 3, 1
s = v - t
Bp, Bm, Cp, Cm = [3], [5], [0], [5]
B0 = sorted(set(Bp) | set(Bm)); C0 = sorted(set(Cp) | set(Cm))
M = 3
h = [Fr(1)] + [Fr(random.randint(-9, 9), random.randint(1, 5)) for _ in range(300)]
def H(n):
    return h[n] if 0 <= n < len(h) else Fr(0)
def R_(x): return sp.Rational(x.numerator, x.denominator)

L = M + 3
g = {}
def posS(n):
    val = H(n - t)
    for (c, l), gv in g.items():
        val -= gv * H(n - c - l * r)
    return val
for l in range(L):
    syms = {c: sp.Symbol(f"x{c}") for c in C0}
    eqs = []
    for b in B0:
        n = b + l * r
        e = R_(posS(n))
        for c in C0:
            e -= syms[c] * R_(H(n - c - l * r))
        eqs.append(e)
    sol = sp.solve(eqs, list(syms.values()), dict=True)[0]
    for c in C0:
        x = sol[syms[c]]; g[(c, l)] = Fr(int(x.p), int(x.q))
q = {}
for n in range(r * (L) ):
    q[n] = posS(n)

def blocks(Xp, Xm):
    out = []
    for a in range(2 * M + 1):
        j = a // 2
        out += [r * j + b for b in (Xp if a % 2 == 0 else Xm)]
    return sorted(out)
Rr = blocks(Bp, Bm); Cc = blocks(Cp, Cm); k = len(Rr)
# cap Zp: columns Cp (k<v), rows X_W\{v} = Bp\{v} U {s}
cols = sorted(set(Cp)); zs = [sp.Symbol(f"z{c}") for c in cols]
rows = [b for b in Bp if b != v] + [s]
sol2 = sp.solve([sum(sy * R_(H(b - c)) for c, sy in zip(cols, zs)) - (1 if b == s else 0) for b in rows], zs, dict=True)[0]
Zp = {c: sol2[sy] for c, sy in zip(cols, zs)}
theta = sum(Zp[c] * R_(H(v - c)) for c in cols)
Zm = {c: Zp[c] / theta for c in cols}

def case(xs, ys, Q):
    n = k + len(xs)
    rows_ = [x for x in Rr] + [r * x + s for x in xs]
    cols_ = [x for x in Cc] + [r * y + t for y in ys]
    Mx = sp.Matrix(n, n, lambda i, j: R_(H(rows_[i] - cols_[j])))
    Kx = sp.Matrix(n, n, lambda i, j: R_(H(Q + rows_[i] - cols_[j])))
    adj = Mx.adjugate()
    ip = cols_.index(0); iq = rows_.index(M * r + v)
    lhs = (adj * Kx * adj)[ip, iq]
    N = Mx[:k, :k]; Q0 = Mx[:k, k:]; P = Mx[k:, :k]; Hh = Mx[k:, k:]
    Ni = N.inv(); Zs = Hh - P * Ni * Q0
    D = N.det(); dZ = Zs.det(); A = Zs.adjugate()
    # S0: sum_{rho,kappa} Zs(Mr+v-rho) K(rho-kappa) Zs(kappa)
    def Zsf(kap):
        for c in cols:
            if kap == M * r + c: return Zm[c]
        return 0
    S0 = sum(Zsf(M * r + v - rho) * R_(H(Q + rho - kap)) * Zsf(kap) for rho in Rr for kap in Cc)
    tau = Q - M * r + v
    def cap(nn):
        return sum(Zm[c] * (R_(H(nn * r + tau - c - t)) - sum(R_(g[(cc, l)]) * R_(H(nn * r + tau - c - cc - l * r)) for cc in C0 for l in range(L) if cc + l * r <= r * nn + v)) for c in cols)
    def ker(nn, mm):
        E = (nn + mm) * r + tau
        def Pn(a):
            d = {t: Fr(1)}
            for (c, l), gv in g.items():
                if c + l * r < a * r + v: d[c + l * r] = d.get(c + l * r, 0) - gv
            return d
        A_, B_ = Pn(nn), Pn(mm)
        return sum(R_(ca * cb * H(E - ea - eb)) for ea, ca in A_.items() for eb, cb in B_.items())
    y0 = ys.index(0); x0 = xs.index(M)
    th = theta
    rhs = (D * dZ) ** 2 * S0 - D ** 2 * dZ / th * (sum(cap(M - ys[y]) * A[y, x0] for y in range(len(ys))) + sum(A[y0, x] * cap(xs[x]) for x in range(len(xs)))) \
        + D ** 2 / th ** 2 * sum(A[y0, x] * ker(xs[x], M - ys[y]) * A[y, x0] for x in range(len(xs)) for y in range(len(ys)))
    return sp.nsimplify(lhs - rhs)

for Qoff in (0, 1, 2):
    Q = M * r + Qoff - v   # tau = Qoff < v
    d1, d2 = case([1, 3], [0, 2], Q), case([2, 3], [0, 1], Q)
    print("tau", Qoff, d1, d2)
    assert d1 == 0 and d2 == 0, (Qoff, d1, d2)
print("theta", theta, "g00", g[(0, 0)], "g00*theta", g[(0, 0)] * theta)
assert g[(0, 0)] * theta == 1
