"""Evacuate groups, then the whole recording tableau, for a ribbon outer.

Only the outer is required to be a ribbon. The repeated tile may be thick.
The mark is empty. A free seam separates two groups in the signed expansion.
"""

from bisect import bisect_right
from functools import lru_cache
from itertools import accumulate

from .ports import lengths
from .geometry import decode, profile, put, star


def standard(p):
    by_letter = sorted((value, -i, j) for i, row in enumerate(p) for j, value in enumerate(row))
    result = list(map(list, p))
    for label, (_, i, j) in enumerate(by_letter, 1):
        result[-i][j] = label
    return tuple(map(tuple, result))


def destandard(r, f):
    breaks = tuple(accumulate(lengths(*profile(f))))
    return tuple(tuple(bisect_right(breaks, x-1) for x in row) for row in r)


@lru_cache(maxsize=16384)
def evacuate(r, k):
    """On positions 1 through k; the remaining cells do not move."""
    left = {(i, j): x for i, row in enumerate(r) for j, x in enumerate(row) if x <= k}
    loc = {x: pos for pos, x in left.items()}
    result = list(map(list, r))
    for smallest in range(1, k+1):
        i, j = loc[smallest]
        while True:
            a = left.get((i+1, j), k+1)
            b = left.get((i, j+1), k+1)
            if a == b:
                break
            x = min(a, b)
            loc[x] = i, j
            left[i, j] = x
            i, j = (i+1, j) if a < b else (i, j+1)
        del left[i, j]
        result[i][j] = k+1-smallest
    return tuple(map(tuple, result))


def reverse_groups(r, boundaries, inverse):
    # boundaries are those of the chosen reference side, even on the inverse run.
    if len(boundaries) == 2:
        return r
    ops = []
    for a, b in zip(boundaries, boundaries[1:]):
        ops.extend((b, b-a, b))
    ops.append(boundaries[-1])
    for k in reversed(ops) if inverse else ops:
        r = evacuate(r, k)
    return r


def seam_move(f, pitch, p, stats=None):
    d, e = decode(f, pitch)
    assert len(e) == pitch+1 and set(d[1:-1]) <= {1, 2}
    g = put(star(d), e, pitch)
    m = len(d)-1
    tile = sum(lengths(*profile(e)))
    vert = {i for i in range(1, m) if d[i] == 1}
    front = d < star(d)
    on_source = True
    forced = set()
    r = standard(p)
    steps = 0
    while True:
        free = vert - forced
        boundaries = (0, *sorted((j if front else m-j)*tile for j in free), m*tile)
        r = reverse_groups(r, boundaries, not front)
        on_source = not on_source
        front = not front
        vert = {m-j for j in vert}
        forced = {m-j for j in forced}
        row = {label: i for i, line in enumerate(r) for label in line}
        bad = {j for j in vert if row[j*tile+1] <= row[j*tile]}
        assert forced <= bad
        steps += 1
        if not bad:
            assert not on_source
            if stats is not None:
                stats['seam runs'] += 1
                stats['longest seam path'] = max(stats['longest seam path'], steps)
                stats['seam toggles'] += steps-1
            return destandard(r, g)
        forced.symmetric_difference_update({min(bad) if front else max(bad)})
