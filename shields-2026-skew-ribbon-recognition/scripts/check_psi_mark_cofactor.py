r"""Psi = OrdinaryMarkCofactorEq: for a legal ordinary (case a, nonempty) mark with phases s + t = v,
is A_{s,0}(W) = A_{v,t}(W) for the signed cofactors A of the Jacobi-Trudi matrix of the lower copy W?

For every legal case-(a) mark of a finer J with at most J_CELLS cells and s + t = v, compare the two
cofactors at random rational letters (h_0 = 1, h_k = 0 below zero), at three independent letter
sets.  Reports the counts, how many marks are half-turn symmetric (equal to their own rotation up to
translation), and the first counterexamples."""
import random
import sys
from fractions import Fraction as Fr

import sympy as sp

from _gluing_common import intersection_mark, legal, normalize, rotated_mark
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 7
lrng = random.Random(11)


def cofactor(W, x, y, h):
    X, Y = betas(W)
    if x not in X or y not in Y:
        return 0
    n = len(X)
    M = sp.Matrix(n, n, lambda i, j: h(X[i] - Y[j]))
    i, j = X.index(x), Y.index(y)
    return M.cofactor(i, j)


def main():
    tot = bad = sym = symbad = 0
    first = []
    for J in diagrams(J_CELLS):
        for cell in J:
            try:
                mk = intersection_mark(J, cell)
            except AssertionError:
                continue
            if mk.case != 'a' or not legal(mk) or mk.width == 0:
                continue
            s, t = phases(mk)
            v = mk.width
            if s + t != v:
                continue
            tot += 1
            ok = True
            for _ in range(3):
                vals = [Fr(1)] + [Fr(lrng.randint(1, 9), lrng.randint(1, 5)) for _ in range(40)]
                h = lambda k, vals=vals: 0 if k < 0 else sp.Rational(vals[k].numerator, vals[k].denominator)
                a = cofactor(mk.lower, s, 0, h)
                b = cofactor(mk.lower, v, t, h)
                if a != b:
                    ok = False
                    break
            try:
                rm = rotated_mark(mk)
                issym = normalize(rm.inner) == normalize(mk.inner) and rm.width == mk.width
            except Exception:
                issym = False
            sym += issym
            if not ok:
                bad += 1
                symbad += issym
                if len(first) < 5:
                    first.append((sorted(mk.inner), mk.displacement, s, t, v, issym))
    print(f"marks with s+t=v: {tot}; Psi fails: {bad}; half-turn-symmetric marks: {sym}; "
          f"fails among symmetric: {symbad}")
    for f in first:
        print("counterexample", f)
    assert tot > 0 and bad == 0, 'Psi fails on a legal ordinary mark with s + t = v'
    print('ALL PASS')


if __name__ == "__main__":
    main()
