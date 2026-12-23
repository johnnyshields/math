r"""`LandingFirstSplice` on the four non-half pairs whose all-J cutoff-two family vanishes.

Lean: the cutoff-two current of a landing is `currentPoly = sum_{n=2..M} x_{n-1} * C_{2,n-2}`, with
`C_{2,D} = sum_{j-k=D} dA(j,k) ([k<2] - [j>M-2])` and the plain letters x_l = R_l (l >= 1) the
returned coordinates (`jacobi_two_eq_currentPoly`); the grade of a polynomial is its degree in the
x_l (the letter R_0 has grade 0, `scaleEps`).  `LandingFirstSplice L mu` says dA has no part of
grade below mu and the grade-(mu+1) part of `currentPoly` (`gradeSplice L mu`) is nonzero.
For the four pairs of `check_firstsplice_nonhalf.py` the script computes, with exact sympy
polynomials (R_0 = 1, which cannot create a nonzero part), the first grade mu of dA = A_V - A_V'
and asserts that the grade-(mu+1) part of `currentPoly` is nonzero, i.e. `LandingFirstSplice`
holds with mu the first grade, while the all-J family allJ_2 (which includes R_0 in its sum)
vanishes identically on the same pairs.
"""
import sympy as sp

import check_nonhalf_j2_symbolic as C

H, beta = C.H, C.beta
t = sp.symbols('t')
letters = C.h[1:40]


def adj(xs, ys, m, j, k):
    if j not in xs or k not in ys:
        return 0
    i, l = xs.index(j), ys.index(k)
    return (-1) ** (i + l) * m.minor_submatrix(i, l).det()


def grade_part(expr, g):
    e = sp.expand(expr.subs({x: t * x for x in letters}, simultaneous=True))
    return sp.expand(sp.Poly(e, t).coeff_monomial(t ** g)) if e != 0 else 0


def lowest_grade(expr):
    e = sp.expand(expr.subs({x: t * x for x in letters}, simultaneous=True))
    return min(m[0] for m in sp.Poly(e, t).monoms()) if e != 0 else None


def main():
    for a, b in C.PAIRS:
        xa, ya = beta(list(a[0]), list(a[1]))
        xb, yb = beta(list(b[0]), list(b[1]))
        M = xa[0]
        ma = sp.Matrix(len(xa), len(xa), lambda i, j: H(xa[i] - ya[j]))
        mb = sp.Matrix(len(xb), len(xb), lambda i, j: H(xb[i] - yb[j]))
        dA = {(j, k): sp.expand(adj(xa, ya, ma, j, k) - adj(xb, yb, mb, j, k))
              for j in range(M + 1) for k in range(M + 1)}
        mu = min(g for g in (lowest_grade(v) for v in dA.values()) if g is not None)
        cur = sp.expand(sum(dA[j, k] * (((1 if k < 2 else 0) - (1 if M - 2 < j else 0))
                                        * H(j - k + 1))
                            for j in range(1, M + 1) for k in range(M) if j - k + 1 >= 1))
        assert lowest_grade(cur) == mu + 1, ('lowest grade of the current', a)
        assert grade_part(cur, mu + 1) != 0, ('gradeSplice vanishes', a)
        alj = sp.expand(-sum(dA[j, k] * H(j - k + 1) for k in range(2, M + 1)
                             for j in range(M + 1) if j - k + 1 >= 0))
        assert alj == 0, ('allJ_2 is not zero', a)
        print(a, 'first grade mu =', mu, '; gradeSplice(mu) != 0; allJ_2 = 0')


if __name__ == '__main__':
    main()
