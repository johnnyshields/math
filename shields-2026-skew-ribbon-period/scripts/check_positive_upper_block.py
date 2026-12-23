r"""Paper section `app:aligned` (prop:noncell-realization, eq:positive-section, eq:gradient-product).

Upper block of the row-probe matrix M_j = (h_{x_i - z_k}) at the positive section (positive coincident
ordinary-(a) marks, phases (tau, tau)).  With i0 the index of the contact row x_{i0} = j q + tau and
the rows x_i >= j q and columns z_k >= j q (the top block, c columns and c+1 rows), asserted for j = 1..4:
  (B1) the block has c columns and c+1 rows, an initial segment of each list, containing row i0;
  (B2) every label x_i - z_k in the block is < q;
  (B3) the label matrix of the block is the same for every j (rows re-indexed from the top);
  (B4) the signed maximal minors b of the block (c x (c+1)) are not all zero at the section;
  (B5) the left kernel w of M_j (last column deleted) satisfies w_i b_i' = w_i' b_i on the block rows,
       so w_i / w_0 = b_i / b_0 there, a function of the raw labels alone.
"""
import random
from fractions import Fraction as Fr
from check_positive_probe_structure import section, det
from check_row_probe_caps import legal_marks, probe, is_skew, connected, random_skew, betas

MARKS = [{(0, 1), (0, 2), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (4, 0)}]


def analyse(E, w, v, tau, seed):
    Y = [Fr(1)] + [Fr(3, 2), Fr(2), Fr(5, 3)]
    S = [Fr(1)] + [Fr(-2), Fr(1, 3), Fr(4)]
    q, P, H, Gp, nc = section(E, w, v, tau, seed, Y, S, J=4)
    hf = lambda m: Fr(0) if m < 0 else (Fr(1) if m == 0 else H[m])
    ref = None
    out = []
    for j in (1, 2, 3, 4):
        X, Z = betas(P[j])
        i0 = X.index(j * q + tau)
        rows = [i for i in range(len(X)) if X[i] >= j * q]
        cols = [k for k in range(len(Z)) if Z[k] >= j * q]
        assert rows == list(range(len(rows))) and cols == list(range(len(cols)))
        assert len(rows) == len(cols) + 1 and i0 < len(rows), ('B1', j, i0, len(rows), len(cols))
        labs = [[X[i] - Z[k] for k in cols] for i in rows]
        assert all(x < q for r in labs for x in r), ('B2', j)
        if ref is None:
            ref = labs
        assert labs == ref, ('B3', j)
        # signed maximal minors of the block: nonzero, and w restricted to the block is proportional
        Bm = [[hf(x) for x in r] for r in labs]
        bvec = [(-1) ** i * det([r for t, r in enumerate(Bm) if t != i]) if cols else Fr(1) for i in range(len(rows))]
        assert any(x != 0 for x in bvec), ('B4', j)
        M = [[hf(x - z) for z in Z[:-1]] for x in X]
        wv = [(-1) ** i * det([r for t, r in enumerate(M) if t != i]) for i in range(len(X))]
        assert any(wv)
        for i in rows:
            for i2 in rows:
                assert wv[i] * bvec[i2] == wv[i2] * bvec[i], ('B5', j, i, i2)
        out.append((j, i0, len(rows), len(cols)))
    return q, out, ref


def main(extra=8):
    rng = random.Random(7)
    marks = [m for m in MARKS]
    seen = set(frozenset(m) for m in MARKS); tries = 0
    while len(marks) < 1 + extra and tries < 600000:
        tries += 1
        E = random_skew(rng, rng.randint(2, 5))
        if frozenset(E) in seen or not is_skew(E) or not connected(E) or not 2 <= len(E) <= 11:
            continue
        seen.add(frozenset(E))
        rows = len({x[0] for x in E})
        for w, v, ph in legal_marks(E):
            if ph is None or ph[0] != ph[1] or not 0 < ph[0] < w or v[0] != 2 - rows:
                continue
            if all(is_skew(probe(E, v, j)) and connected(probe(E, v, j)) for j in (1, 2, 3, 4)):
                marks.append(E); break
    n = 0
    for E in marks:
        rows = len({x[0] for x in E})
        for w, v, ph in legal_marks(E):
            if ph is None or ph[0] != ph[1] or not 0 < ph[0] < w or v[0] != 2 - rows:
                continue
            if not all(is_skew(probe(E, v, j)) and connected(probe(E, v, j)) for j in (1, 2, 3, 4)):
                continue
            tau = ph[0]
            for seed in range(1, 40):
                try:
                    r = analyse(E, w, v, tau, seed)
                except (StopIteration, TypeError):
                    continue
                if r is None:
                    continue
                q, out, ref = r
                print(len(E), 'cells w', w, 'v', v, 'tau', tau, 'q', q, '(j,i0,n+1,|Z|)', out, 'block', len(ref), 'x', len(ref[0]) if ref else 0)
                n += 1
                break
            else:
                continue
            break
    assert n >= 6, n
    print('PASS')


if __name__ == '__main__':
    main()
