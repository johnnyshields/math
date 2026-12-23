r"""The cutoff-weight current of a pair as a difference of cell splices (ph:gradient, lines of the
proof that define C_{a,D} and J_2).

For a pair (V, V') the cutoff-two current of the paper and of Lean (`jacobiForm ... 2`,
`currentPoly`) is
    J_2 = sum_{j=1..M, k<M} dA(j,k) ([k<2] - [j>M-2]) h_{j-k+1},   dA = A_V - A_V',
with the letter h_0 included or excluded (the diagonal j - k = -1 does not contribute).  With the
horizontal splice flags of `ph:endpoint-splice` and s the full Jacobi-Trudi determinant, the script
asserts, with exact sympy polynomials in the letters h_n, that
    J_2 = (s_{V<|CELL} - s_{CELL<|V}) - (s_{V'<|CELL} - s_{CELL<|V'}),
for three half-turn controls (V' = V*, where the right side is the printed s_{V<|CELL} - s_{CELL<|V}
by rotation of a splice) and for all four non-half coequal pairs of `check_firstsplice_nonhalf.py`.
The paper states the identification of its C_{a,D} with the all-J prefixes only for V' = V*; the
identity here is checked, not assumed, for the four non-half pairs.
"""
import sympy as sp

import check_nonhalf_j2_symbolic as C

H, beta, schur = C.H, C.beta, C.schur


def adj(xs, ys, m, j, k):
    if j not in xs or k not in ys:
        return 0
    i, l = xs.index(j), ys.index(k)
    return (-1) ** (i + l) * m.minor_submatrix(i, l).det()


def current(a, b, lo):
    xa, ya = beta(list(a[0]), list(a[1]))
    xb, yb = beta(list(b[0]), list(b[1]))
    M = xa[0]
    ma = sp.Matrix(len(xa), len(xa), lambda i, j: H(xa[i] - ya[j]))
    mb = sp.Matrix(len(xb), len(xb), lambda i, j: H(xb[i] - yb[j]))
    tot = 0
    for j in range(1, M + 1):
        for k in range(M):
            idx = j - k + 1
            if idx >= lo:
                w = (1 if k < 2 else 0) - (1 if M - 2 < j else 0)
                if w:
                    tot += (adj(xa, ya, ma, j, k) - adj(xb, yb, mb, j, k)) * w * H(idx)
    return sp.expand(tot)


def splice_difference(r, g):
    X, Y = beta(list(r), list(g))
    return sp.expand(schur(*C.right_cell(X, Y)) - schur(*C.left_cell(X, Y)))


def main():
    pairs = [((r, g), (r[::-1], g[::-1])) for r, g in C.CONTROLS] + list(C.PAIRS)
    nonzero = 0
    for a, b in pairs:
        target = sp.expand(splice_difference(*a) - splice_difference(*b))
        for lo in (0, 1):
            assert sp.expand(current(a, b, lo) - target) == 0, ('identity fails', a, b, lo)
        nonzero += (a, b) in C.PAIRS and target != 0
    assert nonzero == len(C.PAIRS), 'the current vanishes on a non-half pair'
    print('J_2 = (s_{V<|C} - s_{C<|V}) - (s_{V\'<|C} - s_{C<|V\'}) at %d pairs; nonzero on all %d non-half pairs'
          % (len(pairs), len(C.PAIRS)))


if __name__ == '__main__':
    main()
