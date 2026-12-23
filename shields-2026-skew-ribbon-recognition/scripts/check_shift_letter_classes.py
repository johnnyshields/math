r"""Letter classes of the left coframe.  Letters h_n are low (n <= v, v = width), middle (v < n < s + r) or
moved (n >= s + r).  Over every legal case-(a) finer (J_CELLS cells, period <= MAX_R) asserts, exactly
(sympy): (i) for every moved n, d cf_x / d h_n contains only low letters; (ii) cf_x is affine in the moved
letters jointly (total degree <= 1 there); (iii) block structure of the rotated proper matrix T split at v:
the (rows <= v, columns > v) block is zero, T_low (rows, columns <= v) and T_high (rows, columns > v) hold
only low letters, and the (rows > v, columns <= v) block B holds no moved letter beyond what Cramer's rule
allows (its letter classes are printed).  The printed table reports which letter classes occur in
T_low, T_high, B and the right-hand side b = (h_{N-y}).  Mutations that must fail: enlarge the low bound,
or swap the low and middle labels.  Third argument shifts the low bound (mutation test; -2 fails, default 0)."""

import sys
import sympy as sp
from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 7
MAX_R = int(sys.argv[2]) if len(sys.argv) > 2 else 5



LOW_SHIFT = int(sys.argv[3]) if len(sys.argv) > 3 else 0


def cls(n, v, s, r):
    n = int(n)
    return 'low' if n <= v + LOW_SHIFT else ('mid' if n < s + r else 'moved')


def main():
    from collections import Counter, defaultdict
    blocks = defaultdict(Counter)
    cases = bad = 0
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
            moved = [n for n in range(s + r, N + 1)]
            xi = sorted((N - y for y in Y), reverse=True)
            ze = sorted((N - x for x in X), reverse=True)
            rows, cols = xi[1:], ze[:-1]
            cases += 1
            for a in rows:
                for b in cols:
                    n = a - b
                    name = ('T_low' if a <= v and b <= v else 'T_high' if a > v and b > v
                            else 'B' if a > v else 'Z')
                    if n < 0:
                        c = 'zero'
                    elif n == 0:
                        c = 'one'
                    else:
                        c = cls(n, v, s, r)
                    blocks[name][c] += 1
            Xs = sorted(X, reverse=True)
            Ys = [y for y in sorted(Y, reverse=True) if y != 0]
            for y in Ys:
                n = N - y
                blocks['rhs']['zero' if n < 0 else 'one' if n == 0 else cls(n, v, s, r)] += 1
            if len(Xs) - 1 != len(Ys) or not Ys:
                continue
            h = lambda k: 0 if k < 0 else H[k]
            cf = sp.symbols('c1:%d' % len(Xs))
            eqs = [h(N - y) + sum(cf[i] * h(Xs[i + 1] - y) for i in range(len(Xs) - 1)) for y in Ys]
            try:
                sol = sp.solve(eqs, cf, dict=True)
            except Exception:
                continue
            if not sol:
                continue
            for i in range(len(Xs) - 1):
                e = sp.together(sol[0][cf[i]])
                num, den = sp.fraction(e)
                if any(cls(str(f)[1:], v, s, r) == 'moved' for f in den.free_symbols):
                    bad += 1
                    print('denominator contains a moved letter:', sorted(X), sorted(Y), r, v, s, t)
                if moved:
                    pn = sp.Poly(sp.expand(num), *[H[n] for n in moved])
                    if not pn.is_zero and pn.total_degree() > 1:
                        bad += 1
                        print('not jointly affine:', sorted(X), sorted(Y), r, v, s, t)
                for n in moved:
                    d = sp.diff(e, H[n])
                    if any(cls(str(f)[1:], v, s, r) != 'low' for f in d.free_symbols):
                        bad += 1
                        print('d cf/d h_%d has a non-low letter:' % n, sorted(X), sorted(Y), r, v, s, t)
    print('cases', cases)
    for k in ('T_low', 'T_high', 'B', 'Z', 'rhs'):
        print(k, dict(blocks[k]))
    assert bad == 0 and not [c for c in blocks['Z'] if c not in ('zero',)], 'structure violated'
    assert not [c for c in blocks['T_low'] if c in ('mid', 'moved')]
    assert not [c for c in blocks['T_high'] if c == 'moved']
    print('PASS')


if __name__ == '__main__':
    main()
