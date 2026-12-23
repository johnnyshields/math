r"""Paper section `app:aligned` (prop:noncell-realization, eq:positive-section).

Left kernel w of M' (probe Jacobi-Trudi matrix at the positive section, last column deleted),
w_i = (-1)^i cof_i.  Reports which entries w_i/w_0 are independent of (Y, S) at fixed raw labels,
and asserts that the entries with x_0 - x_i <= u - tau (the cap block down to the contact row)
are, that w^T M' = 0, and that w_{i0}/w_0 does not depend on j.
"""
import random
from fractions import Fraction as Fr
from check_positive_probe_structure import section, det
from check_positive_section import window
from check_positive_proper_det import corner_factors
from check_row_probe_caps import legal_marks, probe, is_skew, connected, random_skew, betas
from check_positive_gradient import minor


def main(marks=6):
    rng = random.Random(5); seen = set(); n = 0; tries = 0; indep_all = True
    while n < marks and tries < 600000:
        tries += 1
        E = random_skew(rng, rng.randint(2, 5))
        if E in seen or not is_skew(E) or not connected(E) or not 2 <= len(E) <= 11:
            continue
        seen.add(E)
        rows = len({x[0] for x in E})
        for w, v, ph in legal_marks(E):
            if ph is None or ph[0] != ph[1] or not 0 < ph[0] < w or v[0] != 2 - rows:
                continue
            if not all(is_skew(probe(E, v, j)) and connected(probe(E, v, j)) for j in (1, 2, 3)):
                continue
            tau = ph[0]
            seed0 = None
            for seed in range(1, 30):
                if section(E, w, v, tau, seed, [Fr(1)] * 4, [Fr(1)] * 4):
                    seed0 = seed; break
            if seed0 is None:
                continue
            data = {}
            for trial in range(3):
                Y = [Fr(1)] + [Fr(rng.randint(1, 7), rng.randint(1, 3)) for _ in range(3)]
                S = [Fr(1)] + [Fr(rng.randint(-6, 6), rng.randint(1, 3)) for _ in range(3)]
                q, P, H, Gp, nc = section(E, w, v, tau, seed0, Y, S)
                hf = lambda m: Fr(0) if m < 0 else (Fr(1) if m == 0 else H[m])
                for j in (1, 2, 3):
                    X, Z = betas(P[j])
                    M = [[hf(x - z) for z in Z] for x in X]
                    cof = [minor(M, i, len(Z) - 1) for i in range(len(X))]
                    wv = [(-1) ** i * cof[i] for i in range(len(X))]
                    for k in range(len(Z) - 1):
                        assert sum(wv[i] * M[i][k] for i in range(len(X))) == 0
                    i0 = X.index(j * q + tau)
                    rel = [wv[i] / wv[0] for i in range(len(X))]
                    data.setdefault(j, []).append((X, rel, i0, j * q))
            rj = set()
            for j, lst in data.items():
                X = lst[0][0]
                for i in range(len(X)):
                    vals = {t[1][i] for t in lst}
                    if len(vals) > 1:
                        indep_all = False
                        assert X[0] - X[i] > X[0] - (j * q + tau), ('cap entry depends on (Y,S)', j, i)
                rj.add(lst[0][1][lst[0][2]])
            assert len(rj) == 1, ('contact ratio depends on j', sorted(E), w, v)
            n += 1
            print('mark', len(E), 'cells w', w, 'v', v, 'tau', tau, 'all entries independent:', indep_all)
            break
    assert n >= 4
    print('PASS')


if __name__ == '__main__':
    main()
