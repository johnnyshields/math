"""Interlacing count of the swapped native row list at an ordinary finer (ph:ordinary-zero).

Paper section `app:physical`, ph:ordinary-zero.  For every connected skew diagram E with at most
CELLS cells and every legal ordinary case (a) mark (W nonempty), with X, Y the beta lists of E,
phases (s, t), width v and B+ = X cap [1, v], C+ = (Y cap [0, v]) minus {t}, assert

  (1) h_E(k) = h_W(k) + [s <= k] for 0 <= k < v, with h the diagonal heights;
  (2) h_E(k) >= 2 for s <= k < v, so the slack of the swapped list is positive above s;
  (3) for every b in B+: |C+| = |(B+ u {s}) minus b| and, for every theta,
      #(C+ >= theta) <= #(((B+ u {s}) minus b) >= theta).
"""

import sys

from _gluing_common import content, empty_mark, legal, normalize  # noqa: E402
from check_two_copy_flags import betas, diagrams, marks, phases  # noqa: E402

CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 9


def height(D, k):
    """h_D(k) = #(Y cap [0,k]) - #(X cap [0,k])."""
    X, Y = betas(D)
    return sum(1 for y in Y if y <= k) - sum(1 for x in X if x <= k)


def main():
    total = 0
    for E in diagrams(CELLS):
        for mk in marks(E):
            if mk.case != 'a' or not mk.lower or not legal(mk):
                continue
            s, t = phases(mk)
            v = mk.width
            if not (1 <= s <= v and 0 <= t < v):
                continue
            total += 1
            W = normalize(mk.lower)
            for k in range(0, v):
                assert height(E, k) == height(W, k) + (1 if s <= k else 0), (sorted(E), k)
                if s <= k:
                    assert height(E, k) >= 2
            X, Y = betas(E)
            Bp = {x for x in X if 1 <= x <= v}
            Cp = {y for y in Y if 0 <= y <= v and y != t}
            assert s not in Bp
            for b in Bp:
                R = (Bp | {s}) - {b}
                assert len(R) == len(Cp)
                for th in range(-1, v + 3):
                    assert sum(1 for c in Cp if c >= th) <= sum(1 for x in R if x >= th), \
                        (sorted(E), b, th)
    print(f'ordinary legal marks: {total}')
    assert total > 0
    print('ALL PASS')


if __name__ == '__main__':
    main()
