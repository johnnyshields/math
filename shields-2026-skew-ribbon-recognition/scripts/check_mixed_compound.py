"""Exact check of the mixed compound identity on random mixed block data.

Paper section: Finite comparisons on actual composition charts, ph:mixed-compound.

For random block data of a mixed (d) source E of period Q and mark width w (rows
X_E = X_W + B + (Q + X_W), columns Y_E = (Y_W + {s}) + C + (Q + (Y_W - {t}))), builds the
sorted Jacobi-Trudi matrices of E, of the minor K_t (top row and column t deleted), of the mark
minor h = det JT(X_W - {w}, Y_W - {t}) and of the two-copy diagram Z = Row_2 o E, with exact
integer letters, and tests  k_t T_Q(E) - s_E T_Q(K_t) = (-1)^(k+b) h s_Z  where
T_Q(A) = tr(adj(A) K_Q).  Run with `python -I`; requires sympy.
"""
import random, sys
import sympy as sp


def run(seed):
    rnd = random.Random(seed)
    w = rnd.randint(2, 4)
    Q = w + rnd.randint(1, 3)
    s = rnd.randint(1, w)
    t = rnd.randint(0, s - 1)
    k = rnd.randint(1, 3)
    b = rnd.randint(0, min(2, Q - w - 1))
    pool = [i for i in range(0, w + 1)]
    cX = [i for i in pool if i != w]
    cY = [i for i in pool if i not in (s, t)]
    if k - 1 > len(cX) or k - 1 > len(cY):
        return None
    XW = sorted(rnd.sample(cX, k - 1) + [w], reverse=True)
    YW = sorted(rnd.sample(cY, k - 1) + [t], reverse=True)
    B = sorted(rnd.sample(range(w + 1, Q), b), reverse=True)
    C = sorted(rnd.sample(range(w + 1, Q), b), reverse=True)
    hv = {j: sp.Integer(rnd.randint(2, 9)) for j in range(1, 4 * Q + 4)}
    hv[0] = sp.Integer(1)
    h = lambda j: hv[j] if j >= 0 else 0
    JT = lambda X, Y: sp.Matrix(len(X), len(Y), lambda i, j: h(X[i] - Y[j]))
    srt = lambda L: sorted(L, reverse=True)
    XE = srt(XW + B + [Q + x for x in XW])
    YE = srt(YW + [s] + C + [Q + y for y in YW if y != t])
    if len(set(XE)) < len(XE) or len(set(YE)) < len(YE) or len(XE) != len(YE):
        return None
    A = JT(XE, YE)
    sE = A.det()
    if sE == 0:
        return None
    n = len(XE)

    def T(X, Y):
        Am = JT(X, Y)
        Km = sp.Matrix(len(X), len(Y), lambda i, j: h(Q + X[i] - Y[j]))
        return (Am.adjugate() * Km).trace()

    iT = XE.index(max(XE))
    Xk = XE[1:]
    Yk = [y for y in YE if y != t]
    kt = JT(Xk, Yk).det()
    hh = JT([x for x in XW if x != w], [y for y in YW if y != t]).det() if k > 1 else sp.Integer(1)
    XZ = srt(sum(([l * Q + x for x in XW] for l in range(3)), []) + sum(([l * Q + x for x in B] for l in range(2)), []))
    YZ = srt(sum(([l * Q + y for y in YW if y != t] for l in range(3)), []) + sum(([l * Q + y for y in C] for l in range(2)), []) + [t, s, Q + s])
    if len(set(XZ)) < len(XZ) or len(set(YZ)) < len(YZ) or len(XZ) != len(YZ):
        return None
    sZ = JT(XZ, YZ).det()
    lhs = kt * T(XE, YE) - sE * T(Xk, Yk)
    rhs = hh * sZ
    return (lhs == (-1) ** (k + b) * rhs, lhs == -(-1) ** (k + b) * rhs, lhs == 0, (w, Q, s, t, XW, YW, B, C))


if __name__ == "__main__":
    ok = bad = 0
    for seed in range(int(sys.argv[1]) if len(sys.argv) > 1 else 60):
        res = run(seed)
        if res is None:
            continue
        print(seed, res)
        ok += res[0]
        bad += not res[0]
    print("ok", ok, "bad", bad)
    assert bad == 0 and ok > 0
