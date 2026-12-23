r"""Do the neutral chart coordinates parametrize the hypersurface s_J(h) = 0 densely?

Neutral chart of a finer J (N = span J, rows X, columns Y): numerator P = sum of free P_i at the non-rows
1 <= i < N, denominator G = sum of free G_j at the columns j in Y with G_t normalized to 1 (t = 0 phase of
the mark); the alphabet is h = P / G.  This script computes the Jacobian of (P_i, G_j) -> (h_1, ..., h_N) at a
random rational points (the maximum rank over up to 4 points, since a rank drop at a special point is not a drop of the generic rank) and asserts that s_J(h) = det(h_{x-y}) = 0 at the point and that the Jacobian rank is at most N - 1, and REPORTS
the classes where the rank is below N - 1 = dim of the hypersurface (the map is then not dominant onto it).  Exact (sympy), classes by flags."""
import random
import sys
import sympy as sp
from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 6
MAX_R = int(sys.argv[2]) if len(sys.argv) > 2 else 5
rng = random.Random(3)


def main():
    seen = set()
    ok = bad = 0
    for D in diagrams(J_CELLS):
        for cell in D:
            try:
                mk = intersection_mark(D, cell)
            except AssertionError:
                continue
            if mk.case != 'a' or not legal(mk) or mk.width == 0 or mk.period > MAX_R:
                continue
            s, t = phases(mk)
            X, Y = betas(D)
            key = (tuple(X), tuple(Y), t)
            if key in seen:
                continue
            seen.add(key)
            N = X[0]
            Ps = {i: sp.Symbol('p%d' % i) for i in range(1, N) if i not in X}
            Gs = {j: (sp.Integer(1) if j == t else sp.Symbol('g%d' % j)) for j in Y}
            params = list(Ps.values()) + [g for j, g in Gs.items() if j != t]
            G0 = Gs.get(0, None)
            if G0 is None:
                continue
            # h_0 = P_0 / G_0 with P_0 = G_0 (unit physical normalization) => h_0 = 1
            h = [sp.Integer(1)]
            for k in range(1, N + 1):
                num = Ps.get(k, 0) - sum(Gs.get(j, 0) * h[k - j] for j in range(1, k + 1))
                h.append(sp.together(num / G0))
            best = 0
            for _ in range(4):
                pt = {p: sp.Rational(rng.randint(1, 9), rng.randint(1, 5)) for p in params}
                hv = [e.subs(pt) for e in h]
                JacT = sp.Matrix([[sp.diff(h[k], p).subs(pt) for p in params] for k in range(1, N + 1)])
                best = max(best, JacT.rank())
                if best == N - 1:
                    break
            xs, ys = sorted(X, reverse=True), sorted(Y, reverse=True)
            Mx = sp.Matrix(len(xs), len(ys), lambda a, b: 0 if xs[a] - ys[b] < 0 else hv[xs[a] - ys[b]])
            sJ = Mx.det()
            assert sJ == 0 and best <= N - 1, ('image off the hypersurface', sorted(X), sorted(Y))
            good = best == N - 1
            ok += good
            if not good:
                bad += 1
                print('NOT DOMINANT', sorted(X), sorted(Y), 't', t, 'sJ', sJ, 'rank', best, 'N-1', N - 1,
                      'params', len(params))
    print('classes', len(seen), 'dominant onto s_J = 0:', ok, 'not dominant:', bad)
    assert ok > 0
    print('PASS')


if __name__ == '__main__':
    main()
