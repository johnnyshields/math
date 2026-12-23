r"""Is the skew Schur function s_J(h) = det(h_{xi_i - zeta_j}) of the finer J of a legal case-(a) mark
irreducible over Q as a polynomial in h_1, ..., h_N?  (Needed to decide whether a polynomial of smaller
weighted degree can vanish on the hypersurface s_J = 0 on which the neutral chart alphabets live.)
Exact (sympy factor_list).  Counts of irreducible and reducible classes are printed; the factorizations of
reducible ones are listed (first few)."""
import sys
import sympy as sp
from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 6
MAX_R = int(sys.argv[2]) if len(sys.argv) > 2 else 5


def main():
    seen = set()
    irr = red = 0
    shown = 0
    for D in diagrams(J_CELLS):
        for cell in D:
            try:
                mk = intersection_mark(D, cell)
            except AssertionError:
                continue
            if mk.case != 'a' or not legal(mk) or mk.width == 0 or mk.period > MAX_R:
                continue
            X, Y = betas(D)
            key = (tuple(X), tuple(Y))
            if key in seen:
                continue
            seen.add(key)
            N = X[0]
            H = [sp.Integer(1)] + list(sp.symbols('h1:%d' % (N + 1)))
            h = lambda k: 0 if k < 0 else H[k]
            xs, ys = sorted(X, reverse=True), sorted(Y, reverse=True)
            M = sp.Matrix(len(xs), len(ys), lambda i, j: h(xs[i] - ys[j]))
            f = sp.expand(M.det())
            c, fl = sp.factor_list(f)
            nontriv = [(p, e) for p, e in fl if p.free_symbols]
            if len(nontriv) == 1 and nontriv[0][1] == 1:
                irr += 1
            else:
                red += 1
                if shown < 5:
                    shown += 1
                    print('reducible:', xs, ys, [(str(p), e) for p, e in nontriv])
    print('classes', len(seen), 'irreducible', irr, 'reducible', red)


if __name__ == '__main__':
    main()
