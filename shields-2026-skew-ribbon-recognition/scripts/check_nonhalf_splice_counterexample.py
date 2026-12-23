r"""Landing data on the four non-half pairs whose all-J cutoff-two family vanishes.

`check_firstsplice_nonhalf.py` finds four coequal non-half pairs (V, V') for which the family
allJ_2 = -sum_{k>=2} sum_j dA(j,k) R_{j-k+1} (Endpoints/AllJ.lean; the sum includes the letter R_0)
vanishes at generic letters.  This is NOT the cutoff-two current of the landing (Lean
`jacobiForm ... 2`, `currentPoly`), which multiplies by the returned letters R_l, l >= 1, only;
`check_nonhalf_first_splice.py` shows that current is nonzero at its first grade on the same
pairs.  What this script checks is the landing data: a landing needs a legal marked inner mu of a
connected J; connected V, V' of equal span at least 3 with equal skew Schur function, V' not a
translate of V; the chart (V, mu) source-minimal for V o_mu J; and w < period, w != width.  As in
`check_landing_data_satisfiable.py`, the horizontal empty mark on the two-cell J has period 2,
width 0 and score (0, 2), which no proper chart can beat, so it is source-minimal for every V.
Asserted for each pair: the landing data, neither a translate nor a half-turn, and allJ_2 = 0 at
random letters modulo 2^61 - 1.
"""
import random

from _gluing_common import empty_mark, from_profile, legal, normalize, rotate, schur, span

P = (1 << 61) - 1
random.seed(5)

PAIRS = [
    (((2, 3, 2, 1), (0, 1, 0)), ((3, 2, 2, 1), (1, 0, 0))),
    (((1, 2, 1, 3, 2), (0, 0, 0, 0)), ((1, 3, 2, 1, 2), (0, 0, 0, 0))),
    (((2, 2, 3, 2, 1), (0, 0, 1, 0)), ((3, 2, 2, 2, 1), (1, 0, 0, 0))),
    (((2, 3, 3, 2, 1), (0, 1, 1, 0)), ((3, 3, 2, 2, 1), (1, 1, 0, 0))),
]


def inv(a):
    return pow(a % P, P - 2, P)


def beta(r, g):
    n = len(r) - 1
    zeta = [sum(r[k + 1] - g[k] for k in range(i, n)) for i in range(n + 1)]
    xi = [zeta[i] + r[i] for i in range(n + 1)]
    return xi, zeta


def det(m):
    n = len(m)
    m = [row[:] for row in m]
    d = 1
    for c in range(n):
        piv = next((i for i in range(c, n) if m[i][c] % P), None)
        if piv is None:
            return 0
        if piv != c:
            m[c], m[piv] = m[piv], m[c]
            d = -d
        d = d * m[c][c] % P
        iv = inv(m[c][c])
        for i in range(c + 1, n):
            f = m[i][c] * iv % P
            if f:
                for j in range(c, n):
                    m[i][j] = (m[i][j] - f * m[c][j]) % P
    return d % P


def cmat(xi, zeta, R):
    return [[R[xi[i] - zeta[l]] if xi[i] - zeta[l] >= 0 else 0 for l in range(len(zeta))]
            for i in range(len(xi))]


def adj_entry(m, l, i):
    n = len(m)
    sub = [[m[a][b] for b in range(n) if b != l] for a in range(n) if a != i]
    return ((-1) ** (i + l)) * det(sub) % P if n > 1 else 1


def absadj(xi, zeta, m, j, k):
    if j not in xi or k not in zeta:
        return 0
    return adj_entry(m, zeta.index(k), xi.index(j))


def j2(a, b, M, R):
    xa, za = beta(list(a[0]), list(a[1]))
    xb, zb = beta(list(b[0]), list(b[1]))
    ma, mb = cmat(xa, za, R), cmat(xb, zb, R)
    tot = 0
    for k in range(2, M + 1):
        for j in range(0, M + 1):
            d = (absadj(xa, za, ma, j, k) - absadj(xb, zb, mb, j, k)) % P
            idx = j - k + 1
            if d and idx >= 0:
                tot += d * R[idx]
    return (-tot) % P


def main():
    J = from_profile((2,), ())
    mk = empty_mark(J)
    assert legal(mk) and mk.period == 2 and mk.width == 0
    for a, b in PAIRS:
        V, V2 = from_profile(*a), from_profile(*b)
        assert span(V) == span(V2) >= 3
        assert schur(V) == schur(V2)
        assert V != V2 and normalize(V2) != normalize(rotate(V)), 'translate or half-turn'
        M = beta(list(a[0]), list(a[1]))[0][0]
        for _ in range(3):
            R = [1] + [random.randrange(1, P) for _ in range(3 * M)]
            assert j2(a, b, M, R) == 0, ('allJ_2 is nonzero', a, b)
    print('four non-half pairs: landing data with the empty mark on a two-cell J; allJ_2 = 0')


if __name__ == '__main__':
    main()
