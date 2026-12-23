r"""The first response matrix of a mixed finer (case d), and the private gate of its active GG
entries (ph:first-response, ph:finite-block, ph:private-two).

Mirrors check_first_matrix.py for case (d) with the Lean definitions: the chart is
H = P'/G_full, P' = sum over the low non-rows k <= v and the outside non-rows of J, G_full =
z^t + (low and outside columns of J other than t) - sum_{l=1}^{M} R_l z^{s+lr} (the returned
monomials sit in the denominator), with G'_t = 1.  The rows are B0 = X_J cap (0, r), the columns are
C0 = ((Y_J cap [0, r)) minus t) cup {s}, sigma is the index of s in C0 (increasing order), the
fixed block is D(u) = (H_{B0_b - C0_c}(u)), H_d(u) = sum_n h_{nr+d} u^n, and ell = e_sigma^T D^-1.
The first responses are F_{P_i} = [u^1] ell_{b}, B0_b = i - delta (zero when i - delta is not a row)
and F_{G_j} = -[u^1] sum_b ell_b H_{B0_b - (j - delta)}.  The outside coordinates are P'_i, G'_j with
v < i, j < N_J; the matrix is the exact Jacobian by first-order arithmetic.

For every legal case-(d) mark of a finer J (at most J_CELLS cells) and every 0 < w < r with
w != v, the nonzero GG entries (j, k) on the weight line j + k = r + s + t + delta are tabulated by
the sign of delta, and the private gate v < j, k, j - delta, k - delta < r is asserted for every
active entry at delta < 0.  Entries off the weight line are counted separately."""
import random
import sys
from fractions import Fraction as Fr

from check_first_matrix import _Tangent, _value, mm, solve
from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 8
M_RET = 4
SHAPED_BIG = []
SHAPE_ONLY = len(sys.argv) > 2 and sys.argv[2] == 'shape'
rng = random.Random(12)


def moments(J, mk, base, count):
    X, Y = betas(J)
    s, t = phases(mk)
    r, v = mk.period, mk.width
    N = X[0]
    G = {j: (Fr(1) if j == t else base['G', j]) for j in Y if j < N}
    for ell in range(1, M_RET + 1):
        G[s + ell * r] = G.get(s + ell * r, 0) - base['R', ell]
    P = {i: base['P', i] for i in range(0, N) if i not in X}
    g0 = G[0]
    h = [None] * count
    for k in range(count):
        acc = P.get(k, 0)
        for j in range(1, k + 1):
            if j in G:
                acc = acc - G[j] * h[k - j]
        h[k] = acc / g0
    return h


def responses(J, mk, w, base, labels):
    r, v = mk.period, mk.width
    s, t = phases(mk)
    X, Y = betas(J)
    N = X[0]
    delta = v - w
    B0 = sorted(x for x in X if 0 < x < r)
    C0 = sorted(set(y for y in Y if 0 <= y < r and y != t) | {s})
    if len(B0) != len(C0):
        return None
    sigma = C0.index(s)
    K = (M_RET + 4) * r + N + 4
    h = moments(J, mk, base, K)

    def Hm(m, n):
        i = n * r + m
        return h[i] if 0 <= i < K else Fr(0)
    m = len(B0)
    D0 = [[Hm(b - c, 0) for c in C0] for b in B0]
    D1 = [[Hm(b - c, 1) for c in C0] for b in B0]
    D0i = solve(D0, [[Fr(int(i == j)) for j in range(m)] for i in range(m)])
    if D0i is None:
        return None
    ell0 = D0i[sigma]
    t1 = mm([ell0], D1)[0]
    ell1 = [-x for x in mm([t1], D0i)[0]]

    def Theta(d):
        return sum((ell0[b] * Hm(B0[b] - d, 1) + ell1[b] * Hm(B0[b] - d, 0) for b in range(m)), Fr(0))
    out = {}
    for lab in labels:
        kind, pos = lab
        if kind == 'P':
            i = pos - delta
            out[lab] = ell1[B0.index(i)] if i in B0 else Fr(0)
        else:
            out[lab] = -Theta(pos - delta)
    return out


def jacobian(J, mk, w, base, labels):
    values = responses(J, mk, w, base, labels)
    if values is None:
        return None
    cols = []
    for lab in labels:
        moving = {k: (_Tangent(v_, 1) if k == lab else _Tangent(v_)) for k, v_ in base.items()}
        res = responses(J, mk, w, moving, labels)
        if res is None:
            return None
        cols.append([res[k].derivative if isinstance(res[k], _Tangent) else Fr(0) for k in labels])
    return [[cols[j][i] for j in range(len(labels))] for i in range(len(labels))]


def main():
    tally = {}
    bad = []
    for J in diagrams(J_CELLS):
        X, Y = betas(J)
        N = X[0]
        Xs = set(X)
        for cell in J:
            try:
                mk = intersection_mark(J, cell)
            except AssertionError:
                continue
            if mk.case != 'd' or not legal(mk) or mk.width == 0:
                continue
            r, v = mk.period, mk.width
            s, t = phases(mk)
            labels = [('P', i) for i in range(v + 1, N) if i not in Xs] + \
                     [('G', j) for j in Y if v < j < N]
            for w in range(1, r):
                if w == v:
                    continue
                delta = v - w
                base = {('P', i): Fr(rng.randint(1, 9), rng.randint(1, 5)) for i in range(0, N)
                        if i not in Xs}
                base.update({('G', j): Fr(rng.randint(1, 9), rng.randint(1, 5)) for j in Y if j < N})
                base.update({('R', ell): Fr(rng.randint(1, 9), rng.randint(1, 5))
                             for ell in range(1, M_RET + 1)})
                try:
                    A = jacobian(J, mk, w, base, labels)
                except ZeroDivisionError:
                    continue
                if A is None:
                    continue
                shape = all(A[a][b] == -A[b][a] for a in range(len(labels)) for b in range(len(labels))) \
                    and all(A[a][b] == 0 for a, la in enumerate(labels) for b, lb in enumerate(labels)
                            if la[0] == 'P')
                tally['shape' if shape else 'no shape'] = tally.get('shape' if shape else 'no shape', 0) + 1
                if s + t > v and shape and any(A[a][b] != 0 for a, la in enumerate(labels)
                                                for b, lb in enumerate(labels)
                                                if la[0] == 'G' and lb[0] == 'G'):
                    SHAPED_BIG.append((sorted(J), (r, v), (s, t), w))
                if SHAPE_ONLY and not shape:
                    continue
                for a, la in enumerate(labels):
                    for b, lb in enumerate(labels):
                        if la[0] != 'G' or lb[0] != 'G' or A[a][b] == 0:
                            continue
                        j, k = la[1], lb[1]
                        sgn = 'delta<0' if delta < 0 else 'delta>0'
                        if j + k != r + s + t + delta:
                            key = (sgn, 'off the weight line')
                        else:
                            ok = (v < j and v < k and v < j - delta and v < k - delta and j < r and
                                  k < r and j - delta < r and k - delta < r)
                            key = (sgn, 'on the line', 'private' if ok else 'NOT private')
                            if delta < 0 and not ok and len(bad) < 50:
                                bad.append((sorted(J), (r, v), (s, t), w, (j, k)))
                        tally[key] = tally.get(key, 0) + 1
    for k in sorted(tally, key=str):
        print(k, tally[k])
    for b in bad:
        print('active entry at delta<0 that is not private:', b)
    assert not SHAPED_BIG, ('shaped mark with s + t > v and a nonzero GG entry', SHAPED_BIG[:3])
    assert not bad, 'PrivateMixed fails at an active GG entry with delta < 0'
    if SHAPE_ONLY:
        off = {k: v for k, v in tally.items() if len(k) > 1 and k[1] == 'off the weight line'}
        assert not off, ('a nonzero GG entry of a skew-shaped matrix is off the weight line', off)
    print('ALL PASS')


if __name__ == '__main__':
    main()
