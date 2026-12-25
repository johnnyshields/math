"""Signed row routings across a folded outer turn, by a walk involution.

A row routing z records absolute output addresses, in increasing input order.
Resident slots are indexed by their baseline pivot row.  The last incomplete
block has precisely the resident prefix of a full block.
"""

from collections import Counter
from functools import cache

from .geometry import decode, profile, put, slots, star


def parity(seq):
    return sum(a > b for i, a in enumerate(seq) for b in seq[i+1:]) % 2


def lengths(y, z):
    return tuple(v-u for u, v in zip(y, z, strict=True))


def distance(col, row):
    pos, kind = col
    assert pos <= row and (kind == 1 or pos == row)
    return row-pos


class PortWalk:
    """Two matchings on walks, with physical signed routings at their ends."""

    def __init__(self, f, pitch, audit=False):
        self.p = pitch
        self.m, w = divmod(len(f)-1, pitch)
        (a, ac), (b, bc) = slots(f, pitch)
        d, e = decode(f, pitch)
        g = put(star(d), e, pitch)
        assert f == put(d, e, pitch) and slots(f, pitch) == slots(g, pitch)
        self.shapes = f, g
        self.audit = audit
        self.metrics = Counter()
        self.memo = {}
        baseline = list(f)
        for j in range(self.m+1):
            baseline[j*pitch+a] &= ~ac
            baseline[j*pitch+b] |= bc
        by, bx = profile(baseline)
        self.res = [(i, 2) for i in range(len(f))]
        for u, v in zip(by, bx, strict=True):
            assert u <= v and u//pitch == v//pitch
            assert (u % pitch <= w) == (v % pitch <= w)
            self.res[v] = (u, 1)
        self.pivot = tuple(distance(c, i) for i, c in enumerate(self.res))
        resident_at = {c: i for i, c in enumerate(self.res)}
        self.lost, self.lostset, self.inputs = [], [], []
        self.starts, self.pos, self.yseats, self.yx = [], [], [], []
        self.offset = []
        for shape, outer in zip((f, g), (d, star(d))):
            ys, xs = profile(outer)
            self.starts.append(ys)
            self.pos.append({j: i for i, j in enumerate(ys)})
            lost = tuple(resident_at[j*pitch+b, bc] for j in xs)
            self.lost.append(lost)
            self.lostset.append(set(lost))
            inp = list(self.res)
            for r, j in zip(lost, ys, strict=True):
                inp[r] = (j*pitch+a, ac)
            self.inputs.append(inp)
            inv = {c: i for i, c in enumerate(inp)}
            y, x = profile(shape)
            self.yx.append((y, x))
            self.yseats.append(tuple(inv[u, 1] for u in y))
            rows = self.embed(len(self.offset), x)
            self.offset.append(parity(rows))
        assert self.offset[0] == self.offset[1]

    def embed(self, side, z):
        rows = [v for v, _ in self.inputs[side]]
        for i, output in zip(self.yseats[side], z, strict=True):
            rows[i] = output
        return rows

    def check(self, s, rows, walks, weight, sign):
        """Independently recover the Laurent multiset and sign on a walk state."""
        assert sorted(rows) == list(range(len(rows)))
        cols = list(self.res)
        delta = Counter()
        for seat, walk in zip(self.lost[s], walks, strict=True):
            c = self.inputs[s][seat]
            for j, v in enumerate(walk):
                assert j == 0 or walk[j-1] != v
                delta[distance(c, v)] += 1
                delta[self.pivot[v]] -= 1
                c = self.res[v]
            cols[seat] = c
        for c, r in zip(cols, rows, strict=True):
            delta[distance(c, r)] += 1
        assert delta == weight
        assert (s + parity(rows) + sum(len(v)-1 for v in walks)) % 2 == sign

    def pair(self, side, z):
        """Follow from a physical endpoint to its mate; the reverse run retraces it."""
        key = side, z
        if key in self.memo:
            return self.memo[key]
        s = side
        rows = self.embed(s, z)
        walks = [[rows[r]] for r in self.lost[s]]
        steps = 0
        if self.audit:
            wt = Counter(lengths(self.yx[s][0], z))
            wt[0] += len(rows)-len(z)
            sign = (s + parity(rows)) % 2
            self.check(s, rows, walks, wt, sign)
        while True:
            # Second matching: repeated resident column, or translate every walk.
            seen = {}
            for r, path in zip(self.lost[s], walks, strict=True):
                v = path[-1]
                other = seen.get(v) if v in self.lostset[s] else v
                if other is not None:
                    rows[r], rows[other] = rows[other], rows[r]
                    if self.audit:
                        distance(self.res[v], rows[r])
                        distance(self.res[v], rows[other])
                    self.metrics['duplicate walks' if v in seen else 'retained resident'] += 1
                    break
                seen[v] = r
            else:
                other = 1-s
                full = list(rows)
                for v, seat in seen.items():
                    full[v] = rows[seat]
                rows = list(full)
                translated = [None]*len(walks)
                for j, path in zip(self.starts[s], walks, strict=True):
                    k = path[-1]//self.p
                    new_j = self.m-k
                    index = self.pos[other][new_j]
                    shift = self.p*(new_j-j)
                    moved = [v+shift for v in path]
                    assert translated[index] is None and moved[-1] in self.lostset[other]
                    rows[self.lost[other][index]] = full[moved[-1]]
                    translated[index] = moved
                walks = translated
                s = other
                self.metrics['crossings'] += 1
                if self.audit:
                    self.check(s, rows, walks, wt, 1-sign)
            steps += 1
            # First matching: append or contract at the first unfinished seat.
            for r, path in zip(self.lost[s], walks, strict=True):
                if path[-1] != rows[r]:
                    path.append(rows[r])
                    self.metrics['extensions'] += 1
                    self.metrics['longest walk'] = max(self.metrics['longest walk'], len(path))
                    break
                if len(path) > 1:
                    path.pop()
                    self.metrics['contractions'] += 1
                    break
            else:
                zout = tuple(rows[i] for i in self.yseats[s])
                assert sorted(zout) == list(self.yx[s][1])
                assert parity(zout) ^ s ^ parity(z) ^ side == 1
                assert sorted(lengths(self.yx[s][0], zout)) == sorted(lengths(self.yx[side][0], z))
                self.metrics['same side' if s == side else 'opposite sides'] += 1
                self.metrics['longest pairing'] = max(self.metrics['longest pairing'], steps)
                self.memo[key] = (s, zout)
                return self.memo[key]
            if self.audit:
                distance(self.res[path[-1]], rows[r])
                if self.audit == 'full':
                    self.check(s, rows, walks, wt, sign)


@cache
def bridge(f, pitch):
    return PortWalk(f, pitch)
