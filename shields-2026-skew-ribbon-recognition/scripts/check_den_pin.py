r"""The clock coefficient of the order-zero denominator response of an ordinary finer.

Paper section `sec:comparison`, ph:gradient, ph:row-value.

For a legal case (a) mark of J with its own returned chart H = P'/G' (G'_t = 1, P'_b = 0 at the
rows, P'_s = R_0 the clock), the order-zero response at the outside denominator j is
`F_{0,G_j} = Theta_{j - delta}[u^0]` with `Theta_d = H_{s-d} - L H_{B0-d}`, `L = H_{s-C0} D^-1`.
The decomposition `F_0 = lowLin + q R_0` has `lowLin` free of the clock under the mate hypotheses.

Under the mate hypotheses the lemma gives `F_0 - lowLin = q R_0` with `lowLin` linear in the other
coordinates, so at the point where every coordinate other than the clock, `G'_0` and `G'_t` is zero
(a point on the mate locus) `F_0 = q R_0`.  Two regimes, at two clock values each:

* on a native-closed shift (`check_first_matrix.closure`, the setting of the mate hypotheses)
  `F_{0,G_j} = 0` at every outside denominator, and no outside denominator has input position
  `delta + t`: the pin `q = +1` is not exercised, only `q = 0` off `delta + t`;
* on a mate-free shift, every outside denominator with `j - delta = t` has `F_{0,G_j} = R_0`
  (`q = +1`), so the sign is `+1` wherever the position occurs.

The same two regimes are asserted for the intercept of the first response `F_1 = [u^1]Theta` at\nthe input position `r + delta + t`: `F_1 = R_0` (`q' = +1`) on mate-free and on closed shifts alike.\nThe identity `Theta_t[0] = P_s - sum_{y != t} G_y Theta_y[0]` (from `H G = P` and `P = 0` at the native\nrows `B0`) is asserted at generic points on every mark; every column `y != t` of `J` has `Theta_y[0] = 0` (those below `r` are the columns of `C0`, those at\nor above `r` see only negative letters), so `Theta_t[0] = P_s = R_0` exactly.\nOther mate-free rows are unconstrained: a generic point is off the mate locus, where `F_0` is
neither affine in `R_0` nor free of constants.
"""
import os
import random
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(__file__))

from _gluing_common import intersection_mark, legal  # noqa: E402
from check_first_matrix import _moments, closure, mm, solve  # noqa: E402
from check_two_copy_flags import betas, diagrams, phases  # noqa: E402

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 9
rng = random.Random(21)


def theta0(J, mk, w, base):
    """The vector (F_{0,G_j}) over the outside denominators, or None for a singular block."""
    r, v = mk.period, mk.width
    s, t = phases(mk)
    X, Y = betas(J)
    N = X[0]
    XW = sorted(x - r for x in X if x >= r)
    Bm = sorted(x for x in X if v < x < r)
    YW = sorted(y for y in Y if y <= v)
    Cm = sorted(y for y in Y if v < y < r)
    delta = v - w
    K = 2 * r + N + 4
    h = _moments(J, mk, base, K)

    def Hm(m, n):
        return h[n * r + m] if 0 <= n * r + m < K else Fr(0)
    B0 = sorted((set(XW) - {s}) | set(Bm))
    C0 = sorted((set(YW) - {t}) | set(Cm))
    if len(B0) != len(C0):
        return None
    m = len(B0)
    L0 = []
    if m:
        D0 = [[Hm(b - c, 0) for c in C0] for b in B0]
        D0i = solve(D0, [[Fr(int(i == j)) for j in range(m)] for i in range(m)])
        if D0i is None:
            return None
        L0 = mm([[Hm(s - c, 0) for c in C0]], D0i)[0]
        D1 = [[Hm(b - c, 1) for c in C0] for b in B0]
        t1 = mm([L0], D1)[0]
        L1 = mm([[Hm(s - c, 1) - x for c, x in zip(C0, t1)]], D0i)[0]
    out = {}
    out1 = {}
    for j in [j for j in Y if v < j < N]:
        d = j - delta
        a = Hm(s - d, 0)
        if m:
            a = a - sum(x * Hm(b - d, 0) for x, b in zip(L0, B0))
        out[j] = a
        a1 = Hm(s - d, 1)
        if m:
            a1 = a1 - sum(x * Hm(b - d, 1) + z * Hm(b - d, 0) for x, z, b in zip(L0, L1, B0))
        out1[j] = a1
    return out, delta, t, out1


def check_schur_identity(J, mk, n_checked):
    """`Theta_t[0] = P_s - sum_{y != t} G_y Theta_y[0]` at a generic point (needs only H G = P and
    P = 0 at the rows B0, with `Theta_y = h_{s-y} - L0 h_{B0-y}`, `L0 = h_{s-C0} D0^-1`)."""
    r, v = mk.period, mk.width
    s, t = phases(mk)
    X, Y = betas(J)
    N = X[0]
    XW = sorted(x - r for x in X if x >= r)
    Bm = sorted(x for x in X if v < x < r)
    YW = sorted(y for y in Y if y <= v)
    Cm = sorted(y for y in Y if v < y < r)
    B0 = sorted((set(XW) - {s}) | set(Bm))
    C0 = sorted((set(YW) - {t}) | set(Cm))
    if len(B0) != len(C0) or not B0:
        return n_checked
    base = {('P', i): Fr(rng.randint(1, 9), rng.randint(1, 5)) for i in range(1, N) if i not in X}
    base.update({('G', j): Fr(rng.randint(1, 9), rng.randint(1, 5)) for j in Y})
    base['R0'] = Fr(rng.randint(1, 9), rng.randint(1, 5))
    K = 2 * r + N + 4
    h = _moments(J, mk, base, K)

    def Hm(m):
        return h[m] if 0 <= m < K else Fr(0)
    D0i = solve([[Hm(b - c) for c in C0] for b in B0],
                [[Fr(int(i == j)) for j in range(len(B0))] for i in range(len(B0))])
    if D0i is None:
        return n_checked
    L0 = mm([[Hm(s - c) for c in C0]], D0i)[0]

    def theta(d):
        return Hm(s - d) - sum(x * Hm(b - d) for x, b in zip(L0, B0))
    G = {j: (Fr(1) if j == t else base['G', j]) for j in Y}
    P = {i: base['P', i] for i in range(1, N) if i not in X}
    P[s] = base['R0']
    assert all(P.get(b, 0) == 0 for b in B0), ('P is not zero at a native row', sorted(J))
    assert theta(t) == P[s] - sum(G[y] * theta(y) for y in Y if y != t), (
        'Schur identity', sorted(J))
    assert theta(t) == P[s], ('Theta_t[0] is the clock', sorted(J))
    assert all(theta(y) == 0 for y in Y if y != t), ('Theta_y[0] vanishes off t', sorted(J))
    return n_checked + 1


def main():
    n_closed = at_t_closed = n_pin = n_q1 = n_q1_closed = n_schur = 0
    for J in diagrams(J_CELLS):
        X, Y = betas(J)
        for cell in J:
            try:
                mk = intersection_mark(J, cell)
            except AssertionError:
                continue
            if mk.case != 'a' or not legal(mk) or mk.width == 0:
                continue
            r, v = mk.period, mk.width
            n_schur = check_schur_identity(J, mk, n_schur)
            for w in range(1, r):
                if w == v:
                    continue

                def sample():
                    base = {('P', i): Fr(rng.randint(1, 9), rng.randint(1, 5))
                            for i in range(1, X[0]) if i not in X}
                    base.update({('G', j): Fr(rng.randint(1, 9), rng.randint(1, 5)) for j in Y})
                    base['R0'] = Fr(rng.randint(1, 9), rng.randint(1, 5))
                    return base
                closed = closure(J, mk, w)
                for clock in (Fr(1), Fr(-3, 7)):
                    base = {('P', i): Fr(0) for i in range(1, X[0]) if i not in X}
                    base.update({('G', j): Fr(0) for j in Y})
                    base['G', 0] = Fr(1)
                    base['R0'] = clock
                    res = theta0(J, mk, w, base)
                    if res is None:
                        continue
                    out, delta, t, out1 = res
                    for j, val in out.items():
                        d = j - delta
                        if d == r + t:
                            assert out1[j] == clock, ('F_1 at input position r + delta + t',
                                                      sorted(J), (r, v), w, j, out1[j], clock)
                            n_q1_closed += closed
                            n_q1 += not closed
                        if closed:
                            assert val == 0, ('F_0 at the origin on a native-closed shift',
                                              sorted(J), (r, v), w, j, val)
                            n_closed += 1
                            at_t_closed += d == t
                        elif d == t:
                            assert val == clock, ('F_0 at input position delta + t',
                                                  sorted(J), (r, v), w, j, val, clock)
                            n_pin += 1
    assert n_closed > 0 and n_pin > 0 and at_t_closed == 0
    assert n_schur > 0
    print('Schur identity checked at generic points:', n_schur)
    print('F_1 intercept: mate-free rows at r + delta + t (value = clock):', n_q1,
          '| closed-shift rows there (value = clock):', n_q1_closed)
    print('native-closed rows (all zero):', n_closed, 'with input position delta + t:',
          at_t_closed, '| mate-free rows at delta + t (value = clock):', n_pin)
    print('ALL PASS')


if __name__ == '__main__':
    main()
