r"""Why the high letters h_n, n >= s + r (moved by the returned shift) enter the left coframe affinely.

For every legal case-(a) finer J (J_CELLS cells, period <= MAX_R; classes by flags and s + r), with
N = span J, rotated proper matrix T = (h_{xi'_i - zeta'_j}) and the bordered matrix
B_a = [[T, (h_{xi'_i})], [(h_{a - zeta'_j}), h_a]], a = N - x for the rows x of J:
  (1) the cofactor of T at every position carrying a high letter is identically zero (exact sympy);
  (2) the bordered determinant has degree <= 1 in every high letter: the maximal number of entries
      carrying one high letter in a permutation avoiding the zero entries (index < 0) is at most 1,
      computed exactly by a subset DP.  Repetition of a letter along Toeplitz diagonals is counted
      separately (occurrences), since it does occur.
Counts are printed; a violation fails the assertion."""
import sys
import sympy as sp
from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 7
MAX_R = int(sys.argv[2]) if len(sys.argv) > 2 else 5


def max_letter_count(idx, n):
    """Max number of positions with index n over permutations using only entries with index >= 0."""
    size = len(idx)
    best = {0: 0}
    for i in range(size):
        new = {}
        for mask, val in best.items():
            for j in range(size):
                if mask >> j & 1 or idx[i][j] < 0:
                    continue
                m2 = mask | 1 << j
                v2 = val + (idx[i][j] == n)
                if new.get(m2, -1) < v2:
                    new[m2] = v2
        best = new
        if not best:
            return None
    return max(best.values())


def main():
    seen = set()
    classes = hi_classes = pos = cof_nonzero = mats = occ = repeated = viol = 0
    for D in diagrams(J_CELLS):
        for cell in D:
            try:
                mk = intersection_mark(D, cell)
            except AssertionError:
                continue
            if mk.case != 'a' or not legal(mk) or mk.width == 0 or mk.period > MAX_R:
                continue
            r, v = mk.period, mk.width
            s, t = phases(mk)
            X, Y = betas(D)
            N = X[0]
            key = (tuple(X), tuple(Y), s + r)
            if key in seen:
                continue
            seen.add(key)
            classes += 1
            xi = sorted((N - y for y in Y), reverse=True)
            ze = sorted((N - x for x in X), reverse=True)
            rows, cols = xi[1:], ze[:-1]
            if not rows:
                continue
            H = [sp.Integer(1)] + list(sp.symbols('h1:%d' % (N + 1)))
            h = lambda k: 0 if k < 0 else H[k]
            T = sp.Matrix(len(rows), len(cols), lambda i, j: h(rows[i] - cols[j]))
            hi = [(i, j) for i in range(len(rows)) for j in range(len(cols)) if rows[i] - cols[j] >= s + r]
            if hi:
                hi_classes += 1
            for (i, j) in hi:
                pos += 1
                M = T.copy()
                M.row_del(i)
                M.col_del(j)
                c = sp.expand(M.det()) if M.shape[0] > 0 else sp.Integer(1)
                cof_nonzero += c != 0
            for x in X:
                a = N - x
                if not 0 < a < N:
                    continue
                k = len(rows)
                idx = [[rows[i] - cols[j] for j in range(k)] + [rows[i]] for i in range(k)]
                idx.append([a - cols[j] for j in range(k)] + [a])
                mats += 1
                counts = {}
                for row in idx:
                    for e in row:
                        if e >= s + r:
                            counts[e] = counts.get(e, 0) + 1
                for n, c in counts.items():
                    occ += 1
                    repeated += c > 1
                    m = max_letter_count(idx, n)
                    if m is not None and m > 1:
                        viol += 1
                        print('degree > 1:', sorted(X), sorted(Y), r, v, s, t, x, n)
    print('classes', classes, 'with a high T entry', hi_classes, 'high positions', pos,
          'nonzero cofactors', cof_nonzero)
    print('bordered matrices', mats, 'high-letter occurrences', occ, 'letters at several positions',
          repeated, 'letters whose max transversal count exceeds 1:', viol)
    assert cof_nonzero == 0 and viol == 0
    print('PASS')


if __name__ == '__main__':
    main()
