r"""The Lean landing shape of a mixed finer, tested as a whole, and the mixed gate at s + t > v.

The Lean premise set at a case-(d) landing (MixedShape, mixedFiniteBlock_of_current, the constant
rational entries) is: (1) the first response vanishes at the outside P inputs; (2) the intercept of
the first response at every G input, F_G minus its linearization in the outside coordinates, does
not depend on the outside coordinates; (3) the GG block of the first matrix is skew; (4) the GG
block is constant (same at two chart points); and no P-row entries.  Each (mark, w) with
s + t > v is tested at two chart points that share the non-outside coordinates (the low
numerator and denominator coefficients and the returns) and differ in the outside coordinates.
Reports, for the pairs with s + t > v and a nonzero GG entry, which of (1)-(4) hold, and asserts
that no pair satisfies all of them."""
import random
import sys
from fractions import Fraction as Fr

from check_mixed_first_matrix import M_RET, jacobian, responses
from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 9
rng = random.Random(77)


def rnd():
    return Fr(rng.randint(1, 9), rng.randint(1, 5))


def main():
    tally = {}
    surv = []
    for J in diagrams(J_CELLS):
        X, Y = betas(J)
        N = X[0]
        Xs = set(X)
        for cell in J:
            try:
                mk = intersection_mark(J, cell)
            except AssertionError:
                continue
            if mk.case != 'd' or not legal(mk) or mk.width == 0:
                continue
            r, v = mk.period, mk.width
            s, t = phases(mk)
            if s + t <= v:
                continue
            labels = [('P', i) for i in range(v + 1, N) if i not in Xs] + \
                     [('G', j) for j in Y if v < j < N]
            for w in range(1, r):
                if w == v:
                    continue
                pts = []
                b1 = {('P', i): rnd() for i in range(0, N) if i not in Xs}
                b1.update({('G', j): rnd() for j in Y if j < N})
                b1.update({('R', ell): rnd() for ell in range(1, M_RET + 1)})
                b2 = dict(b1)
                for k_ in b2:
                    if k_[0] in 'PG' and k_[1] > v:
                        b2[k_] = rnd()
                try:
                    pts = [(b, jacobian(J, mk, w, b, labels), responses(J, mk, w, b, labels))
                           for b in (b1, b2)]
                except ZeroDivisionError:
                    continue
                if any(p[1] is None or p[2] is None for p in pts):
                    continue
                idxG = [i for i, l in enumerate(labels) if l[0] == 'G']
                A1, A2 = pts[0][1], pts[1][1]
                nz = any(A1[a][b] != 0 for a in idxG for b in idxG)
                if not nz:
                    continue
                p1 = all(pt[2][l] == 0 for pt in pts for l in labels if l[0] == 'P')
                skew = all(A1[a][b] == -A1[b][a] for a in idxG for b in idxG)
                const = all(A1[a][b] == A2[a][b] for a in idxG for b in idxG)
                noP = all(A1[a][b] == 0 for a, la in enumerate(labels) if la[0] == 'P'
                          for b in range(len(labels)))

                def inter(pt, g):
                    base, A, F = pt
                    return F[g] - sum(A[labels.index(g)][labels.index(c)] * base[c]
                                      for c in labels)
                p2 = all(inter(pts[0], l) == inter(pts[1], l) for l in labels if l[0] == 'G')
                key = ('P-resp=0' if p1 else 'P-resp!=0', 'intercept const' if p2 else 'intercept varies',
                       'skew' if skew else 'not skew', 'GG const' if const else 'GG varies',
                       'noP' if noP else 'P rows')
                tally[key] = tally.get(key, 0) + 1
                if p1 and p2 and skew and const and noP:
                    surv.append((sorted(J), (r, v), (s, t), w))
    for k in sorted(tally):
        print(k, tally[k])
    for x in surv[:5]:
        print('SURVIVES all of the landing shape:', x)
    assert not surv, 'a mark with s + t > v satisfies the whole landing shape and has a nonzero GG entry'
    print('ALL PASS')


if __name__ == '__main__':
    main()
