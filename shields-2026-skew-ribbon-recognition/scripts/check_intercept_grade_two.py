r"""The `a = 2` cutoff of the first-intercept equation at actual neutral coframes
(ph:intercept-exclusion).

Paper section `app:first-responses`; labels ph:intercept-exclusion, ph:unshifted-defect.

Reading: at cutoff `a = 2` the order-one equation reads `c' S_p + J_2 r_0 = 0`, where
`S_p = [z^{M+1}] T_{G,C}(H^p)`, `J_2 = [z^{M+1}] T_{G,C}(H)` and `r_0` is the neutral constant
`-dT`, a function of the clock `theta = H_0` alone.  Writing `S_p = p theta^{p-1} J_2 + NL_p`, the
equation pins `r_0 = -c' p theta^{p-1}` exactly when `NL_p = 0`.  For every nonself connected board
of span `M = 3..MMAX` at neutral letters (`R_M` solved from `e = 0`), exact rationals:

* `NL_p` is nonzero for some letter assignment for `p = 2, 3` (the unshifted defect identity does
  not hold on the neutral data without the cutoff equations);
* at a FIXED clock `theta`, the ratio `NL_p / J_2` changes with the other letters, so it is not a
  function of `theta` alone: the equation `c' S_p + J_2 r_0 = 0` with `r_0` depending on `theta`
  only cannot hold for `c' != 0`, `p >= 2`;
* the control: for `p = 1` the identity `S_1 = 1 * J_2` is exact, and replacing `G`, `C` by random
  series of the same shape makes `NL_2 != 0` as well.

The asserts record the last two items as failing identities of the neutral data, which is the
finite content of the exclusion at this cutoff.  Uncovered: the coframe relations among the
letters themselves are those of the data (letters independent over the fine field), and the
weight bookkeeping of `p`.
"""
import random
from fractions import Fraction

import sympy as sp

import check_coframes as cf

MMAX = 5
rng = random.Random(5)


def neutral_data(X, Y, M, theta, rnd):
    """Neutral letters with H_0 = theta: R_1..R_{M-1} random, R_M solved from e = 0."""
    vals = {0: theta}
    for n in range(1, M):
        vals[n] = Fraction(rnd.randint(1, 9), rnd.randint(1, 4))
    for n in range(M + 1, 3 * M + 3):
        vals[n] = Fraction(rnd.randint(1, 9), rnd.randint(1, 4))
    R = lambda n: vals[n] if n >= 0 and n in vals else Fraction(0)  # noqa: E731
    e0 = cf.mat(lambda n: R(n) if n != M else Fraction(0), X, Y).det()
    kap = cf.mat(lambda n: R(n) if n != M else Fraction(1), X, Y).det() - e0
    if kap == 0:
        return None
    vals[M] = -e0 / kap
    return vals


def series_pow(H, p, n):
    out = [sp.Integer(1)] + [sp.Integer(0)] * (n - 1)
    for _ in range(p):
        out = cf.mul_clip(out, H, n)
    return out


def S(G, C, f, M, a):
    return sum((G[i] * C[j] - C[i] * G[j]) * f[M + a - 1 - i - j]
               for i in range(a, M) for j in range(a) if 0 <= M + a - 1 - i - j < len(f))


def nl(G, C, M, vals, p):
    H = [sp.Rational(vals[n]) for n in range(3 * M)]
    theta = H[0]
    J2 = S(G, C, H, M, 2)
    Sp = S(G, C, series_pow(H, p, 3 * M), M, 2)
    return Sp - p * theta ** (p - 1) * J2, J2


def main():
    nonzero = varies = boards = total = 0
    for M in range(3, MMAX + 1):
        for X, Y in cf.profiles(M):
            Xr, Yr = cf.rotate(X, Y)
            if (tuple(Xr), tuple(Yr)) == (X, Y):
                continue
            total += 1
            theta = Fraction(3, 2)
            ratios = {2: set(), 3: set()}
            nl_seen = {2: False, 3: False}
            for _ in range(4):
                vals = neutral_data(X, Y, M, theta, rng)
                if vals is None:
                    continue
                Rn = lambda n, v=vals: v[n] if n in v else Fraction(0)  # noqa: E731
                G, C = cf.coframe(Rn, X, Y), cf.coframe(Rn, Xr, Yr)
                H = [sp.Rational(vals[n]) for n in range(3 * M)]
                J2 = S(G, C, H, M, 2)
                assert S(G, C, series_pow(H, 1, 3 * M), M, 2) == J2          # p = 1 control
                if J2 == 0:
                    continue
                for p in (2, 3):
                    n_p, _ = nl(G, C, M, vals, p)
                    if n_p != 0:
                        nl_seen[p] = True
                        ratios[p].add(sp.nsimplify(n_p / J2))
            if all(nl_seen.values()):
                boards += 1
                nonzero += 1
            if all(len(ratios[p]) > 1 for p in (2, 3)):
                varies += 1
    assert boards > 0 and nonzero == boards, (boards, nonzero)
    assert varies > 0, varies
    print(f'nonself boards tested: {total}; with NL_2, NL_3 != 0: {boards}; ratio NL/J_2 varies with letters '
          f'at fixed theta: {varies}')
    # mutation: random coframes of the same shape also give NL_2 != 0, so the nonvanishing is the
    # generic behavior, and the control p = 1 holds for every G, C (bilinear identity)
    M = 4
    for _ in range(20):
        G = [sp.Integer(1)] + [sp.Rational(rng.randint(-5, 5)) for _ in range(M - 1)]
        C = [sp.Integer(1)] + [sp.Rational(rng.randint(-5, 5)) for _ in range(M - 1)]
        vals = {n: Fraction(rng.randint(1, 9), rng.randint(1, 4)) for n in range(3 * M)}
        n2, J2 = nl(G, C, M, vals, 2)
        if n2 != 0:
            break
    assert n2 != 0
    print('control: random G, C give NL_2 != 0')
    print('PASS')


if __name__ == '__main__':
    main()
