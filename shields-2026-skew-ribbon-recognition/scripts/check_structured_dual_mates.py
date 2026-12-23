r"""Paper section `app:endpoints` (Endpoint scalars and ordinary reflection), ph:structured-dual.

The hypothesis of the lemma that the proof consumes is the pair of open mate implications

    x in X_E, 0 < x < w  =>  Q + x in X_E,      y in Y_E, Q < y < S  =>  y - Q in Y_E,

with Q = S - w.  This probe drops the mark: for every connected E of at most CELLS cells and every
width 0 <= w < S for which the mate implications hold, the identities

    w > 0:   G_Q(AT E) = (-1)^{w+1} i(G_Q(E));        w = 0:   G_S(AT E) = i(e^2 - G_S(E))

are asserted at random positive integer letters.  Non-vacuity: the numbers of instances with and
without the implications are reported, and the control counts the widths where the implications
fail and the identity fails with them, so the hypothesis is load-bearing rather than decorative.
"""
import random

from _gluing_common import antitranspose
from check_two_copy_flags import betas, diagrams
from verify_structured_dual import G, elementary

CELLS = 8
SAMPLES = 2


def mates(X, Y, S, w):
    Q = S - w
    return (all((Q + x) in X for x in X if 0 < x < w) and
            all((y - Q) in Y for y in Y if Q < y < S))


def main():
    rng = random.Random(11)
    holds = fails_with = fails_without = ok_without = 0
    for E in diagrams(CELLS):
        X, Y = betas(E)
        S = X[0]
        AE = antitranspose(E)
        for w in range(0, S):
            Q = S - w
            m = mates(set(X), set(Y), S, w)
            good = True
            for _ in range(SAMPLES):
                size = 2 * S + Q + 3
                hs = [None] + [rng.randint(1, 5) for _ in range(size)]
                hv = lambda i, hs=hs: 0 if i < 0 else 1 if i == 0 else hs[i]
                ev = elementary(hs, size)
                ehv = lambda i, ev=ev: 0 if i < 0 else ev[i]
                g_at, _ = G(AE, Q, hv)
                g_e, det_e = G(E, Q, ehv)
                lhs = g_at
                rhs = (-1) ** (w + 1) * g_e if w > 0 else det_e ** 2 - g_e
                good = good and lhs == rhs
            if m:
                holds += 1
                if not good:
                    fails_with += 1
            else:
                if good:
                    ok_without += 1
                else:
                    fails_without += 1
    print(f'mate implications hold: {holds - fails_with} identities hold, {fails_with} fail;'
          f' without them: {ok_without} hold, {fails_without} fail')
    assert holds > 0 and fails_with == 0, 'identity fails under the mate implications alone'
    print('ALL PASS')


if __name__ == '__main__':
    main()
