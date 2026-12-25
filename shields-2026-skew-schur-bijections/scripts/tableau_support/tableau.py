"""Exact tableau transport without computing Schur, descent or rectification fibers.

An actual standard filling is encoded by its row letters for labels 1,...,n,
with rows numbered from 0 at the bottom.  P is the semistandard insertion
coordinate of these letters, Q the ordinary jeu de taquin rectification.
"""

from bisect import bisect_left, bisect_right
from collections import Counter
from functools import cache
from math import prod

from .ports import bridge, lengths
from .geometry import decode, profile, put, record, star, swap
from .seams import seam_move


def rsk(word):
    p, q = [], []
    for label, x in enumerate(word, 1):
        for i, row in enumerate(p):
            j = bisect_right(row, x)
            if j == len(row):
                row.append(x)
                q[i].append(label)
                break
            x, row[j] = row[j], x
        else:
            p.append([x])
            q.append([label])
    return tuple(map(tuple, p)), tuple(map(tuple, q))


def unrsk(p, q):
    p = list(map(list, p))
    at = [None]*sum(map(len, q))
    for i, row in enumerate(q):
        for label in row:
            at[label-1] = i
    for k in reversed(range(len(at))):
        r = at[k]
        x = p[r].pop()
        for i in reversed(range(r)):
            j = bisect_left(p[i], x)-1
            assert j >= 0
            x, p[i][j] = p[i][j], x
        at[k] = x
    return tuple(at)


def read_rows(p):
    return tuple(x for row in reversed(p) for x in row)


def first_collision(y, word):
    pos = list(y)
    for a in word:
        pos[a] += 1
        if a+1 < len(pos) and pos[a] == pos[a+1]:
            return a
    return None


def content(p, h):
    counts = Counter(read_rows(p))
    return tuple(counts[i] for i in range(h))


def string_reflection(word, a, protected=0):
    """Change just the affected positions of the straight tableau's row word."""
    low, high = [], []
    for j, x in enumerate(word):
        if x == a:
            if high:
                high.pop()
            else:
                low.append(j)
        elif x == a+1:
            high.append(j)
    assert protected <= len(low)
    n = len(low)-protected
    if n > len(high):
        for j in low[protected+len(high):]:
            word[j] = a+1
    elif n < len(high):
        for j in high[:len(high)-n]:
            word[j] = a


@cache
def order_steps(values):
    vals = list(values)
    steps = []
    for j in range(1, len(vals)):
        while j > 0 and vals[j] < vals[j-1]:
            vals[j], vals[j-1] = vals[j-1], vals[j]
            j -= 1
            steps.append(j)
    return tuple(steps)


@cache
def recolor_steps(a, b):
    x, y = order_steps(a), order_steps(b)
    j, k = len(x), len(y)
    while j and k and x[j-1] == y[k-1]:
        j -= 1
        k -= 1
    return x[:j] + y[:k][::-1]


def turn_p(p, height):
    return rsk(height-1-i for i in reversed(read_rows(p)))[0]


def across(kernel, p, stats=None):
    """Alternate the routing and wall involutions, on straight P only."""
    s = 0
    y, z = kernel.yx[s]
    word = list(read_rows(p))
    assert content(p, len(y)) == lengths(y, z) and first_collision(y, word) is None
    steps = 0
    while True:
        src = lengths(y, z)
        s, z = kernel.pair(s, z)
        y = kernel.yx[s][0]
        for j in recolor_steps(src, lengths(y, z)):
            string_reflection(word, j)
        a = first_collision(y, word)
        steps += 1
        if a is None:
            assert s == 1 and z == kernel.yx[s][1]
            if stats is not None:
                stats['runs'] += 1
                stats['longest wall path'] = max(stats['longest wall path'], steps)
            pos = len(word)
            result = []
            for row in p:
                result.append(tuple(word[pos-len(row):pos]))
                pos -= len(row)
            result = tuple(result)
            assert rsk(word)[0] == result and content(result, len(y)) == lengths(y, z)
            return result
        string_reflection(word, a, y[a+1]-y[a])
        z = z[:a] + (z[a+1], z[a]) + z[a+2:]
        if stats is not None:
            stats['wall switches'] += 1


def transpose_word(f, word):
    """Relabel a standard filling by bottom-up row index after transposition."""
    y, _ = profile(f)
    col = [u-i for i, u in enumerate(y)]
    width = len(f)-len(y)
    result = []
    for a in word:
        result.append(width-1-col[a])
        col[a] += 1
    return tuple(result)


def via_ports(f, dest, pitch, p, stats):
    # Use the shorter axis; for a square use the smaller quadratic defect.
    h = len(profile(f)[0])
    rows = 2*h <= len(f)
    if 2*h == len(f):
        rd = sum(len(line)**2 for line in p) - sum(x*x for x in lengths(*profile(f)))
        cd = sum((2*i+1)*len(line) for i, line in enumerate(p)) - sum(x*x for x in lengths(*profile(swap(f))))
        rows = rd <= cd
    if rows:
        kernel = bridge(f, pitch)
        assert kernel.shapes == (f, dest)
        return across(kernel, p, stats)
    ft, gt = swap(star(f)), swap(star(dest))
    kernel = bridge(ft, pitch)
    assert kernel.shapes == (ft, gt)
    q, rec = rsk(transpose_word(f, read_rows(p)))
    q1 = across(kernel, q, stats)
    return rsk(transpose_word(gt, unrsk(q1, rec)))[0]


class Cube:
    """Use prefix turns in a deterministic tree, the full turn always last."""

    def __init__(self, f):
        self.factors = tuple((q, min(e, star(e))) for q, e in record(f))
        active = [i for i, (_, e) in enumerate(self.factors) if e != star(e)]
        self.rank = len(active)
        self.cuts = {j+1: prod(p for p, _ in self.factors[i+1:]) for j, i in enumerate(active[:-1])}
        self.shapes = {}
        self.maps = {}
        self.stats = Counter()

    def shape(self, v):
        if v not in self.shapes:
            mask = v
            f = None
            for q, e in self.factors:
                if e != star(e):
                    if mask & 1:
                        e = star(e)
                    mask >>= 1
                f = put(f, e, q) if q else e
            assert mask == 0
            self.shapes[v] = f
        return self.shapes[v]

    def route(self, v):
        delta = v ^ (v >> 1)
        return tuple(i+1 for i in range(self.rank) if (delta >> i) & 1)

    def prefix(self, v, k, p):
        key = (v, k, p)
        if key not in self.maps:
            f = self.shape(v)
            dest = self.shape(v ^ ((1 << k)-1))
            if k == self.rank:
                assert star(f) == dest
                out = turn_p(p, len(profile(f)[0]))
            else:
                pitch = self.cuts[k]
                d, e = decode(f, pitch)
                if len(e) == pitch+1 and set(d[1:-1]) <= {1, 2}:
                    assert put(star(d), e, pitch) == dest
                    out = seam_move(f, pitch, p, self.stats)
                else:
                    out = via_ports(f, dest, pitch, p, self.stats)
            self.maps[key] = out
        return self.maps[key]

    def move_p(self, v, u, p):
        a, b = self.route(v), self.route(u)
        k = 0
        while k < min(len(a), len(b)) and a[k] == b[k]:
            k += 1
        for i in (*reversed(a[k:]), *b[k:]):
            p = self.prefix(v, i, p)
            v ^= (1 << i)-1
        assert u == v
        return p

    def move(self, v, u, word):
        p, q = rsk(word)
        return unrsk(self.move_p(v, u, p), q)
