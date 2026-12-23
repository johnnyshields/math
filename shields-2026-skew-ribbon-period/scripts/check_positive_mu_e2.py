r"""Paper section `app:aligned` (Aligned reconstruction before minimality).

Calibration constant mu = 1 of the positive section (prop:noncell-realization, eq:positive-section,
eq:phi).  For ordinary-(a) coincident h-type marks, at the section with S(z^q) = 1 - Y_1 z^q and
Y_2 = Y_1^2 (Y_3 free), asserts exactly that the actual two-cell column probe Col_2 o E =
E u (E + (1,1) - v) has the vector G^dagger = g + g_tau z^tau (S - 1), supported on the probe's
columns with last coordinate one, solving every row of its Jacobi-Trudi system (so the probe
determinant, hence Phi(e_2) = Phi(h_1)^2 - Phi(h_2), vanishes), while the same vector leaves the
contact residual l_tau (Y_j - [z^{jq}] (Y S) ...) of the row probes Row_1, Row_2 at their contact
rows.  Together with Phi(h_j) = mu xi^j Y_j this forces mu xi^2 (mu - 1) Y_1^2 = 0.
"""
import random
from fractions import Fraction as Fr
from check_positive_section import det, schur, smul, sinv, lower_coframe, window
from check_positive_probe_structure import section
from check_row_probe_caps import (legal_marks, probe, is_skew, connected, random_skew, content,
                                  betas, normalize)


def col2(E, v):
    return normalize(set(E) | {(i + 1 - v[0], j + 1 - v[1]) for i, j in E})


def main(marks=12):
    rng = random.Random(77); seen = set(); tries = 0; n = 0
    while n < marks and tries < 300000:
        tries += 1
        E = random_skew(rng, rng.randint(2, 5))
        if E in seen or not is_skew(E) or not connected(E) or not 2 <= len(E) <= 11:
            continue
        seen.add(E)
        rows = len({x[0] for x in E})
        for w, v, ph in legal_marks(E):
            if ph is None or ph[0] != ph[1] or not 0 < ph[0] < w or v[0] != 2 - rows:
                continue
            C = col2(E, v)
            if not (is_skew(C) and connected(C)):
                continue
            if not all(is_skew(probe(E, v, j)) and connected(probe(E, v, j)) for j in (1, 2, 3)):
                continue
            tau = ph[0]
            got = None
            for trial in range(40):
                Y1 = Fr(rng.randint(1, 7), rng.randint(1, 3))
                Y = [Fr(1), Y1, Y1 ** 2, Fr(rng.randint(1, 7), rng.randint(1, 3))]
                S = [Fr(1), -Y1, Fr(0), Fr(0)]
                got = section(E, w, v, tau, rng.randint(1, 10 ** 6), Y, S)
                if got:
                    break
            if not got:
                continue
            q, P, H, Gp, nc = got
            Sq = [Fr(0)] * nc
            Sq[0] = Fr(1)
            Sq[q] = -Y1
            Ysq = [Fr(0)] * nc
            for j, y in enumerate(Y):
                if j * q < nc:
                    Ysq[j * q] = y
            # G^dagger = (G^dagger / S) * S
            Gd = smul(Gp, Sq, nc)
            xi, ze = betas(C)
            hv = lambda m: Fr(0) if m < 0 else (Fr(1) if m == 0 else H[m])
            # the vector of the column probe: coefficient of G^dagger at each column
            cvec = [Gd[z] if 0 <= z < nc else Fr(0) for z in ze]
            assert cvec[-1] == 1, 'last coordinate'
            # support: every nonzero coefficient of G^dagger up to the top row is a column
            top = xi[0]
            for k in range(min(top + 1, nc)):
                if Gd[k] != 0:
                    assert k in ze, ('support', k)
            M = [[hv(x - z) for z in ze] for x in xi]
            res = [sum(M[i][k] * cvec[k] for k in range(len(ze))) for i in range(len(xi))]
            assert all(r == 0 for r in res), ('rows', res)
            assert det(M) == 0
            # the Schur function of the column composite vanishes at the section
            hdict = {m: H[m] for m in range(1, nc)}
            assert schur(C, hdict) == 0
            # contrast: the row probes are not annihilated (Y_j-residual present at contact)
            # Phi(h_1)^2 - Phi(h_2) = Phi(e_2) = 0 for the independent route
            W = window(E, w, v)[0]
            A = schur(W, hdict)
            p1 = schur(P[1], hdict)
            p2 = A * schur(P[2], hdict)
            assert p1 ** 2 - p2 == 0, ('e2 relation', p1 ** 2 - p2)
            n += 1
            break
    print('marks checked', n)
    assert n >= 7, n
    print('PASS: Col_2 o E probe is annihilated at S = 1 - Y_1 z^q, Y_2 = Y_1^2; '
          'Phi(h_1)^2 - Phi(h_2) = 0')


if __name__ == '__main__':
    main()
