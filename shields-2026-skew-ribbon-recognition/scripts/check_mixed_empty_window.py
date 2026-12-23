r"""The window cofactors of an empty upper over a mixed inner (rt:mixed-empty).

Paper section `app:mixed-empty` (An empty upper over a mixed inner), the proof of
rt:mixed-empty-window-cofactor and rt:mixed-empty-observable.

On compositions E = V o_mu J through a legal case (d) mark of period r and width 0 < v < r
(source rows X_E, N = M r + v), with l_x the signed cofactor at row x, column zero, and
alpha = l_N, the paper asserts that at every row x of the last window (N - r, N]

    l_x = kappa_x alpha,   kappa_x != 0,

with kappa_x depending only on h_0, ..., h_{r-1} and on the marked J.  Asserted here, exactly,
at random integer letters shared across every outer V of one marked J:

* every row of X_E in the window has l_x != 0 when alpha != 0, and the ratio l_x / alpha,
  keyed by the offset x - M r, is the same for every V (and every M);
* the observable O = (-1)^{L*-1} alpha^{-1} [zeta^{L*}] P_E(h + zeta h_{.-r}) equals
  sum_{b in I} kappa_b Q_b, with S = {b in B: (b+v) mod r not in B}, S_+ = S cap [1, v],
  I = S_+ and L* = M + 1 if S_+ is nonempty, else I = S and L* = M;
* S is nonempty.

Uncovered: the fixed-block elimination, the cyclic annihilator, and the recovery of V from O.
"""
import random
from fractions import Fraction

from _gluing_common import compose, empty_mark, intersection_mark, legal, span
from check_mixed_empty import J_CELLS, V_CELLS, interpolate, JT, det, minor
from check_two_copy_flags import betas, diagrams

rng = random.Random(23)


def letters():
    vals = {n: Fraction(rng.randint(1, 7)) for n in range(1, 120)}
    vals[0] = Fraction(1)
    return lambda n, vals=vals: vals[n] if n >= 0 else Fraction(0)


def data(E, h, r):
    X, Y = betas(E)
    N = X[0]
    A = JT(h, X, Y)
    j0 = Y.index(0)
    ell = {x: (-1) ** (i + j0) * minor(A, i, j0) for i, x in enumerate(X)}
    R = {y: (-1) ** j * minor(A, 0, j) for j, y in enumerate(Y)}
    row = betas(compose(frozenset({(0, 0), (0, 1)}), empty_mark(E)))
    deg = 2 * len(row[0])
    pts = list(range(deg + 1))
    vals = []
    for z in pts:
        hz = lambda m, z=z: h(m) + Fraction(z) * h(m - r)  # noqa: E731
        vals.append(det(JT(hz, *row)))
    return X, Y, N, ell, R, interpolate(pts, vals)


def main():
    marks = outers_seen = checks = obs = 0
    outers = [V for V in diagrams(V_CELLS) if span(V) >= 2]
    for J in diagrams(J_CELLS):
        for cell in J:
            try:
                mk = intersection_mark(J, cell)
            except AssertionError:
                continue
            if mk.case != 'd' or not legal(mk) or not 0 < mk.width < mk.period:
                continue
            r, v = mk.period, mk.width
            h = letters()
            kappa = {}
            first = True
            for V in outers:
                try:
                    E = compose(V, mk)
                except AssertionError:
                    continue
                M = span(V)
                X, Y, N, ell, R, co = data(E, h, r)
                alpha = ell[N]
                if alpha == 0:
                    continue
                B = {x % r for x in X}
                if first:
                    first = False
                    marks += 1
                    S = {b for b in B if (b + v) % r not in B}
                    assert S, (sorted(J), r, v)
                outers_seen += 1
                for x in X:
                    if N - r < x <= N:
                        k = ell[x] / alpha
                        assert k != 0
                        off = x - M * r
                        assert kappa.setdefault(off, k) == k, (sorted(J), r, v, off)
                        checks += 1
                S = {b for b in B if (b + v) % r not in B}
                Sp = {b for b in S if b <= v}
                I, Ls = (Sp, M + 1) if Sp else (S, M)
                Phi = lambda a: sum(R[y] * h(a - y) for y in Y)  # noqa: E731
                lhs = (-1) ** (Ls - 1) * (co[Ls] if Ls < len(co) else 0) / alpha
                rhs = sum(ell.get(b + (Ls - 1) * r, 0) / alpha * Phi(N + b - r) for b in I)
                assert lhs == rhs, (sorted(J), sorted(V), r, v, Ls)
                obs += 1
    print(f'marks {marks}, (mark, outer) pairs {outers_seen}, window ratios {checks}, '
          f'observables {obs}')
    assert marks > 3 and checks > 20 and obs > 20
    print('ALL PASS')


if __name__ == '__main__':
    main()
