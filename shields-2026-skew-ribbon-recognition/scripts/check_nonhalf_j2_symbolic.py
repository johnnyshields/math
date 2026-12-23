r"""The all-J cutoff-two family allJ_2 of a pair, computed symbolically (ph:ordinary-gradient).

Definitions.  A diagram is given by its profile (row lengths, gaps) with beta sets X, Y; its skew
Schur function is the full Jacobi-Trudi determinant s = det(h_{X_i - Y_j}), h_0 = 1, h_n = 0 for
n < 0.  The horizontal splice has X_{A<|Z} = (c + X_A) u (X_Z \ c), Y_{A<|Z} = (c + (Y_A \ 0)) u Y_Z
with c the span of Z (the flag formulas of `ph:endpoint-splice`).  For a pair (V, V') the cutoff-two
family allJ_2 (with the letter R_0 in the sum) is J_2 = -sum_{k=2..M} sum_{j=0..M} (A_V - A_V')(j, k) h_{j-k+1}, with A the
adjugate entry at the flags (j, k).  Asserted, with exact sympy polynomials in the letters h_n:

* control: for the half-turn pair (V, V*) of three small diagrams, J_2 = s_{V<|CELL} - s_{CELL<|V}
  (the formula printed in the paper for the half-turn pair), and s_{V*<|CELL} = s_{CELL<|V};
* the four non-half coequal pairs of `check_firstsplice_nonhalf.py`: s_V = s_V' and J_2 = 0
  identically as a polynomial in h, while s_{V<|CELL} - s_{V'<|CELL} is not zero.
"""
import sympy as sp

PAIRS = [
    (((2, 3, 2, 1), (0, 1, 0)), ((3, 2, 2, 1), (1, 0, 0))),
    (((1, 2, 1, 3, 2), (0, 0, 0, 0)), ((1, 3, 2, 1, 2), (0, 0, 0, 0))),
    (((2, 2, 3, 2, 1), (0, 0, 1, 0)), ((3, 2, 2, 2, 1), (1, 0, 0, 0))),
    (((2, 3, 3, 2, 1), (0, 1, 1, 0)), ((3, 3, 2, 2, 1), (1, 1, 0, 0))),
]
CONTROLS = [((2, 1, 2), (0, 0)), ((1, 2, 3), (0, 1)), ((2, 3, 2), (1, 0))]
h = sp.symbols('h0:40')


def H(m):
    return 0 if m < 0 else (1 if m == 0 else h[m])


def beta(r, g):
    n = len(r) - 1
    zeta = [sum(r[k + 1] - g[k] for k in range(i, n)) for i in range(n + 1)]
    return [zeta[i] + r[i] for i in range(n + 1)], zeta


def schur(X, Y):
    assert len(X) == len(Y)
    return sp.expand(sp.Matrix(len(X), len(X), lambda i, j: H(X[i] - Y[j])).det())


def right_cell(X, Y):
    return sorted([1 + x for x in X], reverse=True), sorted([0] + [1 + y for y in Y if y != 0],
                                                            reverse=True)


def left_cell(X, Y):
    c = X[0]
    return sorted([c + 1] + [x for x in X if x != c], reverse=True), sorted(Y, reverse=True)


def j2(a, b, M):
    xa, ya = beta(list(a[0]), list(a[1]))
    xb, yb = beta(list(b[0]), list(b[1]))
    ma = sp.Matrix(len(xa), len(xa), lambda i, j: H(xa[i] - ya[j]))
    mb = sp.Matrix(len(xb), len(xb), lambda i, j: H(xb[i] - yb[j]))

    def adj(xs, ys, m, j, k):
        if j not in xs or k not in ys:
            return 0
        i, l = xs.index(j), ys.index(k)
        return (-1) ** (i + l) * m.minor_submatrix(i, l).det()

    tot = 0
    for k in range(2, M + 1):
        for j in range(0, M + 1):
            idx = j - k + 1
            if idx >= 0:
                tot += (adj(xa, ya, ma, j, k) - adj(xb, yb, mb, j, k)) * H(idx)
    return sp.expand(-tot)


def main():
    for r, g in CONTROLS:
        X, Y = beta(list(r), list(g))
        r2, g2 = r[::-1], g[::-1]
        X2, Y2 = beta(list(r2), list(g2))
        vc, cv = schur(*right_cell(X, Y)), schur(*left_cell(X, Y))
        assert sp.expand(schur(*right_cell(X2, Y2)) - cv) == 0, 'rotation of a splice'
        assert sp.expand(j2((r, g), (r2, g2), X[0]) - (vc - cv)) == 0, ('half-turn formula', r, g)
    for a, b in PAIRS:
        Xa, Ya = beta(list(a[0]), list(a[1]))
        Xb, Yb = beta(list(b[0]), list(b[1]))
        assert sp.expand(schur(Xa, Ya) - schur(Xb, Yb)) == 0, 'coequal'
        assert Xa[0] == Xb[0] >= 3
        assert j2(a, b, Xa[0]) == 0, ('J_2 is not zero', a, b)
        assert sp.expand(schur(*right_cell(Xa, Ya)) - schur(*right_cell(Xb, Yb))) != 0
    print('controls: J_2 = s_{V<|CELL} - s_{CELL<|V} at half-turn pairs; '
          'four non-half pairs: J_2 = 0 identically')


if __name__ == '__main__':
    main()
