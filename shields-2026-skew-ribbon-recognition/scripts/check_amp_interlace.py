r"""Interlacing of the extended amplified-chart system (rows of degree <= 2r+v outside supp P_full,
unknown coefficients of G_full): #{cols >= theta} <= #{rows >= theta} for every theta, with the
sets of check_amp_agreement.py.  Reports violations (smallest instance) and the structure of the
row and column sets in the window [2r, 2r+v]."""
from _gluing_common import intersection_mark
from check_two_copy_flags import betas, diagrams, phases

CELLS = 8


def main():
    n = bad = 0
    ex = None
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
            cols = lowG | availC | {r + j for j in availC}
            rows = {e for e in range(1, 2 * r + v + 1) if e not in Sp}
            n += 1
            ok = len(rows) == len(cols) and all(
                sum(1 for c in cols if c >= th) <= sum(1 for x in rows if x >= th)
                for th in range(-1, 2 * r + v + 3))
            if not ok:
                bad += 1
                if ex is None or (r, v) < ex[0]:
                    ex = ((r, v), sorted(J), s, t, sorted(rows), sorted(cols))
    print('finers', n, 'violations', bad, 'first', ex)
    assert n > 0 and bad == 0, ('interlacing fails', ex)


if __name__ == '__main__':
    main()
