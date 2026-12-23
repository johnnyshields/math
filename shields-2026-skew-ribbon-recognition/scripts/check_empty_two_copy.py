r"""Instance test of the conclusion of EmptyTwoCopyPair (ph:ordinary-two-copy, empty finer).

For every connected J up to CELLS cells with a legal empty mark (period r = span J, width 0,
phases (0, 0), epsilon = 0), Z = Row_2 o_mu J has span 2r.  With random rational letters
h_1, h_2, ... (h_0 = 1), the coface G_c of a diagram at a proper column c is -(T^-1 b) there and
the coface P_a at a non-row a is h_a + sum_j h_{a - y_j} G_{y_j}.  For every proper column c of J
(0 < c < r) the script compares  G_{Z*}(r + c)  with  G_Z(r + c)  and counts how often the ratio
is +-1:

  all      every proper column;
  G-pair   columns with G_{J*}(c) = +-G_J(c);
  GP-pair  G-pair columns for which some i (0 < i < r, i a row of neither J nor J*) has
           P_{J*}(i) = same sign * P_J(i);
  active   GP-pair columns with an i on the active relation i + c = r - w for some integer w
           (w = r - i - c in [0, r)), recorded as the number of distinct relations.

The Lean Prop `EmptyTwoCopyPairCur` carries the G-pair and P-pair hypotheses and not the relation
`i + c = r - w`.  The result tells which of these is what the conclusion needs.
"""
import random
import time
from fractions import Fraction

from _gluing_common import compose, empty_mark, legal
from check_two_copy_flags import betas, diagrams
from check_two_copy_pair import coface_G, hval, rot

CELLS = 8
ROW2 = frozenset({(0, 0), (0, 1)})
rng = random.Random(11)
LIMIT = 300


def coface_P(X, Y, h, G, a):
    cols = Y[:-1]
    return hval(h, a) + sum(hval(h, a - y) * G[y] for y in cols)


def main():
    t0 = time.time()
    tot = {'all': 0, 'G': 0, 'GP': 0, 'act': 0, 'act2': 0}
    ok = {'all': 0, 'G': 0, 'GP': 0, 'act': 0, 'act2': 0}
    for J in diagrams(CELLS):
        mk = empty_mark(J)
        if mk.case != 'a' or not legal(mk):
            continue
        r = mk.period
        Z = compose(ROW2, mk)
        XJ, YJ = betas(J)
        XZ, YZ = betas(Z)
        if XJ[0] != r or YJ[-1] != 0 or XZ[0] != 2 * r or YZ[-1] != 0:
            continue
        h = {k: Fraction(rng.randint(2, 50)) for k in range(1, 3 * (XZ[0] + 2))}
        GJ = coface_G(XJ, YJ, h)
        XJs, YJs = rot(XJ, YJ)
        GJs = coface_G(XJs, YJs, h)
        GZ = coface_G(XZ, YZ, h)
        XZs, YZs = rot(XZ, YZ)
        GZs = coface_G(XZs, YZs, h)
        if None in (GJ, GJs, GZ, GZs):
            continue
        for c in YJ[:-1]:
            if not (0 < c < r) or (r + c) not in GZ or (r + c) not in GZs or c not in GJs:
                continue
            a, b = GZs[r + c], GZ[r + c]
            good = b != 0 and a in (b, -b)
            tot['all'] += 1
            ok['all'] += good
            if GJ[c] != 0 and GJs[c] in (GJ[c], -GJ[c]):
                sg = 1 if GJs[c] == GJ[c] else -1
                tot['G'] += 1
                ok['G'] += good
                PJ = {i: coface_P(XJ, YJ, h, GJ, i) for i in range(1, r)
                      if i not in XJ and i not in XJs}
                PJs = {i: coface_P(XJs, YJs, h, GJs, i) for i in PJ}
                if any(PJs[i] == sg * PJ[i] for i in PJ):
                    tot['GP'] += 1
                    ok['GP'] += good
                    if any(PJs[i] == sg * PJ[i] and r - i - c >= 0 for i in PJ):
                        tot['act'] += 1
                        ok['act'] += good
                    if any(PJs[i] == sg * PJ[i] and r - i - c >= 0 and (r - c) in XJ for i in PJ):
                        tot['act2'] += 1
                        ok['act2'] += good
        if time.time() - t0 > LIMIT:
            print('TIME LIMIT')
            break
    print(tot, ok)


if __name__ == '__main__':
    main()
