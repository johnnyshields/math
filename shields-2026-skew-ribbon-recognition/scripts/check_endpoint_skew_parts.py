r"""The four coefficient identities of the endpoint zero equation at actual landings (ph:endpoint-splice).

Landings are those of `check_landing_low_equation.py`: E = V o_mu J, U = V' o_mu J, V, V' Schur-equal
connected of equal span at least 3, mu a legal ordinary case-(a) mark of a small J with phases
(s, t) = (v, 0), omega, omega' legal marks of E and U of one width 0 < w < v with equal whole parents.
Put N = r + v the span of J, delta = v - w, K = N + delta, and let G (right coframe, G_0 = 1) and C
(left coframe, C_{N-x} = cf_x) be the coframes of J at random letters modulo a 61-bit prime, so that
(HG)_x = 0 at the rows x != N and (HC)_{N-y} = 0 at the columns y != 0.  Asserted at every landing:

  S  : sum_{m in (delta, K-v)} (HC)_m G_{K-m} = sum_{i in (v, N)} (HG)_i C_{K-i} + G_{K-v} (HG)_v,
  L1 : sum_{i < v} (HG)_i C_{K-i} = 0,
  Lv : C_{K-v} = G_{K-v},
  L2 : sum_{m in [K-v, N)} (HC)_m G_{K-m} = 0,

and the scalar [z^K] H (G C_{<=delta} - C G_{<=delta}) = 0, together with the structural vanishing of
(HG) at the rows and of (HC) at the columns.  Optional arguments: the cell bounds of V and of J
(defaults 5 and 6).
"""
import random
import sys

from _gluing_common import compose, intersection_mark, legal, schur, span, empty_mark
from check_activation_current import ROW2, diagrams
from check_self_inner_scalar import P
from check_tail_identity import solve
from check_two_copy_flags import betas, phases

OUTER = int(sys.argv[1]) if len(sys.argv) > 1 else 5
INNER = int(sys.argv[2]) if len(sys.argv) > 2 else 6


def marks(E):
    yield empty_mark(E)
    for cell in E:
        try:
            yield intersection_mark(E, cell)
        except AssertionError:
            continue


def coframes(J, hh):
    X, Y = betas(J)
    n = len(X) - 1
    N = X[0]
    if n < 1 or Y[-1] != 0 or len(Y) != n + 1:
        return None
    T = [[hh(X[i] - Y[j]) for j in range(n)] for i in range(1, n + 1)]
    g = solve(T, [(-hh(X[i])) % P for i in range(1, n + 1)])
    Tt = [list(r) for r in zip(*T)]
    c = solve(Tt, [(-hh(N - Y[j])) % P for j in range(n)])
    if g is None or c is None:
        return None
    G = {0: 1}
    for j in range(n):
        G[Y[j]] = (G.get(Y[j], 0) + g[j]) % P
    C = {0: 1}
    for i in range(1, n + 1):
        C[N - X[i]] = (C.get(N - X[i], 0) + c[i - 1]) % P
    return N, X, Y, G, C


def main():
    rng = random.Random(21)
    h = [1] + [rng.randrange(1, P) for _ in range(400)]
    hh = lambda m: 0 if m < 0 else h[m]
    classes = {}
    for V in diagrams(OUTER):
        if span(V) >= 3:
            classes.setdefault(schur(V), []).append(V)
    pairs = [(vs[i], vs[j]) for vs in classes.values() for i in range(len(vs))
             for j in range(i + 1, len(vs)) if span(vs[i]) == span(vs[j])]
    cache = {}
    tested = 0
    flagsB = []
    fails = []
    for V, V2 in pairs:
        for J in diagrams(INNER):
            for mu in marks(J):
                if mu.case != 'a' or not mu.lower or not legal(mu):
                    continue
                v = mu.width
                if phases(mu) != (v, 0):
                    continue
                key = tuple(sorted(J))
                if key not in cache:
                    cache[key] = coframes(J, hh)
                cf = cache[key]
                if cf is None:
                    continue
                N, X, Y, G, C = cf
                Gc = lambda a: G.get(a, 0) if a >= 0 else 0
                Cc = lambda a: C.get(a, 0) if a >= 0 else 0
                HG = lambda i: sum(Gc(y) * hh(i - y) for y in G) % P
                HC = lambda m: sum(Cc(a) * hh(m - a) for a in C) % P
                for x in X:
                    if x != N:
                        assert HG(x) == 0, ('(HG) at a row', sorted(J), x)
                for y in Y:
                    if y != 0:
                        assert HC(N - y) == 0, ('(HC) at a column', sorted(J), y)
                E, U = compose(V, mu), compose(V2, mu)
                mE = [o for o in marks(E) if legal(o)]
                mU = [o for o in marks(U) if legal(o)]
                for om in mE:
                    w = om.width
                    if not (0 < w < v) or not om.lower:
                        continue
                    for om2 in mU:
                        if om2.width != w or not om2.lower:
                            continue
                        if schur(compose(ROW2, om)) != schur(compose(ROW2, om2)):
                            continue
                        d = v - w
                        Xs, Ys = set(X), set(Y)
                        for i in range(d + 1, v):
                            if (i - d) in Xs:
                                assert i in Xs, ('low row mate', sorted(J), v, w, i)
                        for j in range(d + 1, v + 1):
                            if j in Ys:
                                flagsB.append((j == v, (j - d) in Ys))
                        K = N + d
                        S = (sum(HC(m) * Gc(K - m) for m in range(d + 1, K - v))
                             - sum(HG(i) * Cc(K - i) for i in range(v + 1, N))
                             - Gc(K - v) * HG(v)) % P
                        L1 = sum(HG(i) * Cc(K - i) for i in range(0, v)) % P
                        Lv = (Cc(K - v) - Gc(K - v)) % P
                        L2 = sum(HC(m) * Gc(K - m) for m in range(K - v, N)) % P
                        tail = sum(Gc(a) * Cc(b) * hh(K - a - b) * ((b <= d) - (a <= d))
                                   for a in G for b in C if K - a - b >= 0) % P
                        tested += 1
                        if S or L1 or Lv or L2 or tail:
                            fails.append((sorted(J), v, w, bool(S), bool(L1), bool(Lv), bool(L2),
                                          bool(tail)))
    print('column mate (j == v, holds):', {k: flagsB.count(k) for k in set(flagsB)})
    print('landings tested:', tested, '; failures (S, L1, Lv, L2, tail):', len(fails), fails[:3])
    assert tested > 0, 'no landing with a finer of phases (v, 0) and an ordinary upper of width 0 < w < v'
    assert not fails, 'an identity of the endpoint zero equation fails at an actual landing'


if __name__ == '__main__':
    main()
