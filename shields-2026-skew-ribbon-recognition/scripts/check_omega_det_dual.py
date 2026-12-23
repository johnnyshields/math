r"""PROFILE DETERMINANT DUALITY under omega (h_k -> e_k), `ph:transpose`.

For a connected skew diagram `J` with flags `(X, Y)` (`X` the row ends with `max X = N`, `Y` the
column starts with `min Y = 0`, `|X| = |Y|`, interlacing `Y_i <= X_{i+1}`), `R = rotate J` has flags
`(N - Y, N - X)` and `Q = rotate (antitranspose J)` has flags `(N - Y^dag, N - X^dag)` with
`X^dag = {N} u {k in (0,N) : k not in Y}`, `Y^dag = {k in (0,N) : k not in X} u {0}`.  The proper
Jacobi-Trudi determinants `dR = det(h_{xi_i - zeta_j})` (rows `xi_1 ..`, columns `.. zeta_{n-1}`)
satisfy `omega(dQ) = +-dR`, exactly.  Checked for every pair of flag sets with `N <= 8` for which
both `J` and its antitranspose are valid (2046 instances).  The Lean statement is
`omegaDetDual`.
"""
import itertools, random
import sympy as sp
NMAX = 9
h = sp.symbols('h1:%d' % (NMAX + 2))
def H(k):
    if k < 0: return 0
    if k == 0: return 1
    return h[k - 1]
# e_k via sum_{k}(-1)^k e_k h_{n-k} = 0
E = [sp.Integer(1)]
for n in range(1, NMAX + 1):
    E.append(sp.expand(sum((-1) ** (n + 1 + k) * E[k] * H(n - k) for k in range(n)) ))
# check: sum_{k=0}^n (-1)^k e_k h_{n-k} = 0
for n in range(1, NMAX + 1):
    assert sp.expand(sum((-1) ** k * E[k] * H(n - k) for k in range(n + 1))) == 0, n
sub = {h[k - 1]: E[k] for k in range(1, NMAX + 1)}
def omega(p):
    return sp.expand(p.xreplace(sub)) if hasattr(p, 'xreplace') else p
def det(rows, cols):
    if not rows: return sp.Integer(1)
    M = sp.Matrix(len(rows), len(cols), lambda i, j: H(rows[i] - cols[j]))
    return sp.expand(M.det())
def flags(N, Xp):
    Yp = [k for k in range(1, N) if k not in Xp]
    X = sorted(Xp, reverse=True) + []
    X = [N] + X
    Y = sorted(Yp, reverse=True) + [0]
    return X, Y
def dual(N, X, Y):
    Xd = [N] + sorted([k for k in range(1, N) if k not in Y], reverse=True)
    Yd = sorted([k for k in range(1, N) if k not in X], reverse=True) + [0]
    return Xd, Yd
def rot(N, X, Y):
    return sorted([N - y for y in Y], reverse=True), sorted([N - x for x in X], reverse=True)
def proper(X, Y):
    return X[1:], Y[:-1]
def valid(X, Y):
    return len(X) == len(Y) and all(Y[i] <= X[i + 1] for i in range(len(X) - 1)) and all(X[i] > Y[i] for i in range(len(X)))
random.seed(1)
cnt = ok = diff = 0
for N in range(3, 9):
    for r in range(1, N):
        for Xp in itertools.combinations(range(1, N), r):
            for Yp in itertools.combinations(range(1, N), r):
                X = [N] + sorted(Xp, reverse=True)
                Y = sorted(Yp, reverse=True) + [0]
                if not valid(X, Y): continue
                Xd, Yd = dual(N, X, Y)
                if not valid(Xd, Yd): continue
                XR, YR = rot(N, X, Y)
                XQ, YQ = rot(N, Xd, Yd)
                dR = det(*proper(XR, YR))
                dQ = det(*proper(XQ, YQ))
                odQ = omega(dQ)
                cnt += 1
                same = sp.expand(odQ - dR) == 0
                neg = sp.expand(odQ + dR) == 0
                ok += same or neg
                if not (same or neg):
                    diff += 1
                    if diff < 6: print('DIFF', N, X, Y, Xd, Yd)
assert cnt > 0 and ok == cnt and diff == 0, (cnt, ok, diff)
print('ok', cnt)
