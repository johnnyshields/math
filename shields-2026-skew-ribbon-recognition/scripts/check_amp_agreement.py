r"""Is the dense chart of Z = Row_2 o_mu J able to reproduce generic letters through degree 2r+v?

Chart at horizon M = 2 for an ordinary (a) finer mu of period r, width v, phases (s, t):
  P_full supported on  lowP (missing rows <= v), availableRows (v < i < N_J, missing),
      r + availableRows (waves), r + s (R_1), 2r + s (R_2);
  G_full supported on  t (coefficient 1), lowG (present columns <= v, != t), availableCols,
      r + availableCols (waves), no returned term.
Given random letters h (h_0 = 1), P = G h must hold in every degree <= 2r + v.  The equations
(G h)_e = 0 for e outside the support of P are linear in the coefficients of G.  The script reports
whether the system is solvable with G(0) != 0 (agreement through 2r + v is then attainable) and,
if not, the smallest (r, v) instance.
"""
import random
import time
from fractions import Fraction

from _gluing_common import intersection_mark
from check_two_copy_flags import betas, diagrams, phases

CELLS = 7
rng = random.Random(3)
LIMIT = 200


def solve_consistent(rows, rhs, ncols):
    M = [[Fraction(x) for x in row] + [Fraction(b)] for row, b in zip(rows, rhs)]
    piv = []
    r = 0
    for c in range(ncols):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        inv = 1 / M[r][c]
        M[r] = [v * inv for v in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        piv.append(c)
        r += 1
    ok = all(M[i][ncols] == 0 for i in range(r, len(M)))
    sol = [Fraction(0)] * ncols
    if ok:
        for i, c in enumerate(piv):
            sol[c] = M[i][ncols]
    return ok, sol


def main():
    t0 = time.time()
    total = good = 0
    bad = None
    for J in diagrams(CELLS):
        for cell in J:
            try:
                mu = intersection_mark(J, cell)
            except AssertionError:
                continue
            if mu.case != 'a' or not mu.lower:
                continue
            r, v = mu.period, mu.width
            s, t = phases(mu)
            XJ, YJ = betas(J)
            if YJ[-1] != 0:
                continue
            NJ = XJ[0]
            X, Y = set(XJ), set(YJ)
            lowP = {k for k in range(v + 1) if k not in X}
            availR = {i for i in range(v + 1, NJ) if i not in X}
            availC = {j for j in range(v + 1, NJ) if j in Y}
            lowG = {k for k in range(v + 1) if k != t and k in Y}
            Sp = lowP | availR | {r + i for i in availR} | {r + s, 2 * r + s}
            Sg = {t} | lowG | availC | {r + j for j in availC}
            top = 2 * r + v
            h = {k: Fraction(rng.randint(2, 60)) for k in range(1, top + 2)}
            hv = lambda k: 1 if k == 0 else (0 if k < 0 else h[k])
            free = sorted(Sg - {t})
            rows, rhs = [], []
            for e in range(top + 1):
                if e in Sp:
                    continue
                rows.append([hv(e - y) for y in free])
                rhs.append(-hv(e - t))
            ok, sol = solve_consistent(rows, rhs, len(free)) if free else (all(x == 0 for x in rhs), [])
            total += 1
            if ok:
                g0 = (1 if t == 0 else 0) + (sol[free.index(0)] if 0 in free else 0)
                if g0 == 0:
                    ok = False
            good += ok
            if not ok and (bad is None or (r, v) < bad[0]):
                bad = ((r, v), sorted(J), s, t)
        if time.time() - t0 > LIMIT:
            print('TIME LIMIT'); break
    print(f'finers: {total}, agreement through 2r+v attainable: {good}; smallest failure: {bad}')
    assert total > 0 and good == total, ('agreement fails', bad)


if __name__ == '__main__':
    main()
