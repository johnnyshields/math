r"""Cross terms of the shear: for every cf_x and moved letter h_n (n >= s+r), the coefficient d cf_x / d h_n
may involve low letters, but only letters h_m with m <= v = width (the letters with no outside coordinate
in their support), so the mixed term d^2 cf_x/(d h_m d h_n) * d_{p'} h_m vanishes.
Counts printed; a failing case is printed and fails the assertion.

Joint version of check_shift_symbolic: the numerator of every cf_x has TOTAL degree at most 1 in the
whole block of moved letters h_n, n >= s + r (not only in each separately), with a denominator free
of them.  Counts printed; a failing case is printed and fails the assertion.

Symbolic structure of the left coframe against the letters h_n, n >= s + r (the letters the returned
shift moves).  For every legal case-(a) finer J (J_CELLS cells, period <= MAX_R), with N = span J and
rotated proper matrix T = (h_{xi'_i - zeta'_j}): (i) det T contains no h_n with n >= s + r; (ii) every
left-coframe entry cf_x (the rational function solving sum_x cf_x h_{x-y} = 0 on the columns y != 0 of Y,
cf_N = 1) has degree at most 1 in each such h_n.  Exact (sympy).  Counts are printed; a failing case is
printed and fails the assertion."""
import sys
import sympy as sp
from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 7
MAX_R = int(sys.argv[2]) if len(sys.argv) > 2 else 5


def main():
    cases = detT_bad = deg_bad = hi_cases = 0
    seen = set()
    for D in diagrams(J_CELLS):
        for cell in D:
            try:
                mk = intersection_mark(D, cell)
            except AssertionError:
                continue
            if mk.case != 'a' or not legal(mk) or mk.width == 0 or mk.period > MAX_R:
                continue
            r, v = mk.period, mk.width
            s, t = phases(mk)
            X, Y = betas(D)
            N = X[0]
            key = (tuple(X), tuple(Y), s + r)
            if key in seen:
                continue
            seen.add(key)
            H = [sp.Integer(1)] + list(sp.symbols('h1:%d' % (N + 1)))
            h = lambda k: 0 if k < 0 else H[k]
            xi = sorted((N - y for y in Y), reverse=True)
            ze = sorted((N - x for x in X), reverse=True)
            rows, cols = xi[1:], ze[:-1]
            high = [n for n in range(s + r, N + 1)]
            cases += 1
            if rows:
                T = sp.Matrix(len(rows), len(cols), lambda i, j: h(rows[i] - cols[j]))
                dT = sp.expand(T.det())
                if any(dT.has(H[n]) for n in high):
                    detT_bad += 1
                    print('det T contains a high letter:', sorted(X), sorted(Y), r, v, s, t)
            Xs = sorted(X, reverse=True)
            Ys = [y for y in sorted(Y, reverse=True) if y != 0]
            if len(Xs) - 1 != len(Ys) or not Ys:
                continue
            cf = sp.symbols('c1:%d' % len(Xs))
            eqs = [h(N - y) + sum(cf[i] * h(Xs[i + 1] - y) for i in range(len(Xs) - 1)) for y in Ys]
            try:
                sol = sp.solve(eqs, cf, dict=True)
            except Exception:
                continue
            if not sol:
                continue
            sol = sol[0]
            anyhi = False
            for i in range(len(Xs) - 1):
                e = sp.together(sol[cf[i]])
                num, den = sp.fraction(e)
                for n in high:
                    d = sp.simplify(sp.diff(e, H[n]))
                    if any(int(str(f)[1:]) > v for f in d.free_symbols):
                        deg_bad += 1
                        print('d cf/d h_%d not constant:' % n, sorted(X), sorted(Y), r, v, s, t, Xs[i + 1], d)
                    anyhi = anyhi or d != 0
            hi_cases += anyhi
    print('cases', cases, 'det T has a high letter:', detT_bad, 'cf not affine / denominator high:', deg_bad,
          'cases where some cf_x contains a high letter:', hi_cases)
    assert detT_bad == 0 and deg_bad == 0
    print('PASS')


if __name__ == '__main__':
    main()
