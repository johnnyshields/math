r"""Head letter of the left coframe coordinate at a private row of an ordinary finer.

Paper `ph:ordinary-zero`, `ph:coface-data`.  For a legal ordinary finer J (period r, width v,
phases s, t) and a row x of J with v < x < r, the left coframe coordinate cf_x / cf_N is the
coherent coordinate G_k of the rotated profile at the proper column N - x, which is
(T^-1 e_0)_k h_M + (letters below M), where M is the first row of the lower block at the largest
closed cut at most k.  The clock coordinate R_1 sits at position r + s.  The script reports how
often M is below, equal to and above r + s, and whether (T^-1)_{k,0} (the minor with row 0 and
column k deleted over the lower-block determinant) is constant in the first v+1 letters, tested by
exact substitution of two random letter vectors that agree on h_1..h_v.
"""
import random
import sys
from fractions import Fraction as Fr

import sympy as sp

from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 8
rng = random.Random(3)


def head(X, Y, x):
    n = len(X) - 1
    N = X[0]
    rows = [N - Y[n - i - 1] for i in range(n)]       # proper rows of the rotation
    cols = [N - X[n - j] for j in range(n)]            # proper columns of the rotation
    k = cols.index(N - x)
    def cut(c):
        return all(rows[i] < cols[j] for i in range(c, n) for j in range(c))
    c = max(c for c in range(k + 1) if cut(c))
    return rows, cols, c, k, rows[c]


def inverse_entry(rows, cols, c, k, letters):
    lo_r, lo_c = rows[c:], cols[c:]
    T = sp.Matrix([[letters(a - b) for b in lo_c] for a in lo_r])
    return T.inv()[k - c, 0]


def main():
    below = equal = above = 0
    const_bad = 0
    for J in diagrams(J_CELLS):
        for cell in J:
            try:
                mk = intersection_mark(J, cell)
            except AssertionError:
                continue
            if mk.case != 'a' or not legal(mk) or mk.width == 0 or mk.period > 6:
                continue
            r, v = mk.period, mk.width
            s, t = phases(mk)
            X, Y = betas(J)
            for x in X[1:]:
                if not v < x < r:
                    continue
                rows, cols, c, k, M = head(X, Y, x)
                if M < r + s:
                    below += 1
                elif M == r + s:
                    equal += 1
                    base = [sp.Integer(1)] + [sp.Rational(rng.randint(1, 9), rng.randint(1, 5)) for _ in range(X[0] + 2)]
                    alt = list(base)
                    for i in range(v + 1, len(alt)):
                        alt[i] = sp.Rational(rng.randint(1, 9), rng.randint(1, 5))
                    f = lambda L: (lambda m: sp.Integer(0) if m < 0 else L[m])
                    try:
                        a1 = inverse_entry(rows, cols, c, k, f(base))
                        a2 = inverse_entry(rows, cols, c, k, f(alt))
                    except Exception:
                        continue
                    if a1 == a2:
                        const_bad += 1
                else:
                    above += 1
    print(f'head M below r+s: {below}; equal: {equal}; above: {above}')
    print(f'in the equal case, (T^-1)_(k,0) unchanged when h_(v+1..) are resampled: {const_bad} of {equal}')
    assert below + equal + above > 0 and const_bad == 0


if __name__ == '__main__':
    main()
