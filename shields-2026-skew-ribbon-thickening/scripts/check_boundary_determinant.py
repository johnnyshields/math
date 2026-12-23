"""Paper section `sec:boundary` (The determinant at the first excluded width).

Check `prop:complement` using exact SymPy arithmetic: compare finite
stream convolutions with direct elimination on the full geometric board.
"""

from itertools import accumulate
from random import Random

from sympy import Matrix, eye, zeros


def row_word(outer, inner):
    result = []
    for part in outer:
        result.extend(inner)
        for _ in range(1, part):
            result[-1] += inner[0]
            result.extend(inner[1:])
    return result


def exact_board(word, width, h):
    # Recover endpoints from adjacent geometric overlaps, starting at the bottom.
    starts = [0]
    for a in word[:-1]:
        starts.append(starts[-1] + a - 1)
    ends = [start + a + width for start, a in zip(starts, word)]
    return Matrix(len(word), len(word), lambda i, j: h(ends[i] + i - starts[j] - j))


def stream_matrix(outer, inner, h):
    width, period = inner[0], sum(inner)
    sites = list(accumulate(inner))[:-1]
    r, m = len(sites), sum(outer)
    g = [Matrix(r, r, lambda i, j: h(n*period + width + sites[i] - sites[j]))
         for n in range(m + 1)]
    inv = g[0].inv()
    c = [Matrix(1, r, lambda _, j: h(n*period + width - sites[j]))
         for n in range(m + 1)]
    a = {n: Matrix(r, 1, lambda i, _: h(n*period + width + sites[i]))
         for n in range(-1, m + 1)}
    assert c[0] == eye(r)[0, :]
    assert a[-1] == (eye(r)[:, -1] if inner[-1] == width else zeros(r, 1))

    def solve(force, first, last):
        v = {}
        for n in range(first, last + 1):
            v[n] = inv*(force[n] - sum((g[k]*v[n-k] for k in range(1, n-first+1)), zeros(r, 1)))
        return v

    v_both = solve(a, -1, m-1)
    v_no_left = solve(a, 0, m)
    cuts = [0, *accumulate(outer)]
    ell = len(outer)

    def entry(i, j):
        n = cuts[i+1] - cuts[j]
        v = v_both if j else v_no_left
        return h(n*period + width) - sum(
            (c[k]*v[n-k])[0] for k in range(int(i == ell-1), n + 1 + int(j != 0))
        )

    effective = Matrix(ell, ell, entry)
    return g[0], effective


def check():
    rng = Random(872)
    letters = {j: rng.randrange(-49, 50) for j in range(1, 180)}
    h = lambda j: letters[j] if j > 0 else int(j == 0)
    # Unequal ends, equal ends with unequal block spans, one block,
    # equal-span different outside readings, equal-span reflected end blocks.
    cases = (((2, 1, 5, 3), (3, 2)), ((3, 1, 7, 2, 2, 3), (4, 7)),
             ((3, 1, 2, 3), (6,)), ((3, 1, 2, 7, 1, 2, 3), (6, 6)),
             ((3, 1, 2, 7, 8, 2, 1, 3), (6, 3, 6)))
    for inner, spans in cases:
        width = inner[0]
        blocks = [width]
        for gap in inner[1:-1]:
            if gap > width:
                blocks.append(width)
            else:
                blocks[-1] += gap
        assert tuple(blocks) == spans and inner != inner[::-1]
        for outer in ((1,), (2, 1, 1), (1, 2, 1), (1, 1, 1, 1)):
            g0, actual = stream_matrix(outer, inner, h)
            m, r = sum(outer), len(inner)-1
            word = row_word(outer, inner)
            full = exact_board(word, width, h)
            assert full.rows == m*r+len(outer)
            # Compare the whole with an independently assembled cell-endpoint board.
            assert full.det() == ((-1)**r*g0.det())**m*actual.det(method='domain-ge'), (inner, outer)
            # Recover the two geometric selections from the ribbons' actual cuts.
            grid = [k for k, cut in enumerate(accumulate(word)) if cut % sum(inner) == 0]
            rows = [i for i in range(full.rows) if i not in grid]
            grid_cols = [0, *(i+1 for i in grid[:-1])]
            cols = [j for j in range(full.cols) if j not in grid_cols]
            direct = (full.extract(grid, grid_cols)
                      - full.extract(grid, cols)*full.extract(rows, cols).inv()*full.extract(rows, grid_cols))
            assert actual == direct, (inner, outer)
    print('PASS exact boundary Schur complement: five inner geometries and four outers each')


if __name__ == '__main__':
    check()
