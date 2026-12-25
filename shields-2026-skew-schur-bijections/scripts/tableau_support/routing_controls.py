"""Validate the path matching on small signed routings, independent of RSK."""

from collections import Counter

from .ports import PortWalk, lengths, parity
from .geometry import L, decode, marks, move, physical, pitches, place, profile, put, slots, star, swap, words


TIE = (3, 1, 3, 0, 3, 1, 0, 0), 4
SPLIT = (3, 1, 3, 1, 0, 3, 1, 1, 0, 0), 5


def routings(f):
    y, x = profile(f)
    out = [-1]*len(x)

    def add(i):
        if i == len(x):
            yield tuple(out)
            return
        for j, u in enumerate(y):
            if u > x[i]:
                break
            if out[j] == -1:
                out[j] = x[i]
                yield from add(i+1)
                out[j] = -1
    yield from add(0)


def mark_data(e, p, tag):
    (u, v), hi = marks(e, p)[tag]
    lo = move(hi, (-u, -v))
    middle = physical(e) - hi - lo
    neighbors = set().union(*(move(middle, direction) for direction in ((1,0),(-1,0),(0,1),(0,-1))))
    return len(lo), len(lo & neighbors), len(hi & neighbors)


def thick_examples():
    """Find positives with a thick overlap and with both attachments nonsingle."""
    chosen = {}
    for n in range(6, 11):
        for e in words(n):
            for p in range(n//2+1, n-1):
                if len(slots(e, p)) != 2 or e == star(e):
                    continue
                for tag in marks(e, p):
                    area, left, right = mark_data(e, p, tag)
                    if area > n-p and 'thick' not in chosen:
                        chosen['thick'] = e, p, tag
                    if tag[0] == tag[1] and min(left, right) >= 2 and 'multi' not in chosen:
                        chosen['multi'] = e, p, tag
                    if len(chosen) == 2:
                        return chosen
    return chosen


def add_stats(total, stats):
    for key, val in stats.items():
        total[key] = max(total[key], val) if key.startswith('longest') else total[key]+val


def check_pair(f, p, audit=True):
    k = PortWalk(f, p, audit=audit)
    endpoints = {(s, z) for s, shape in enumerate(k.shapes) for z in routings(shape)}
    for key in sorted(endpoints):
        other = k.pair(*key)
        assert key != other and other in endpoints and key == k.pair(*other)
    assert len(k.memo) == len(endpoints)
    return k.metrics


def small():
    totals = Counter()
    for n in range(4, 10):
        for f in words(n):
            for p in pitches(f):
                outer, inner = decode(f, p)
                g = put(star(outer), inner, p)
                if f > g:
                    continue
                totals['templates'] += 1
                totals['nontrivial'] += f != g
                add_stats(totals, check_pair(f, p))
    assert totals['extensions'] == totals['contractions'] > 0
    print('all folded charts through span 9:', dict(totals), flush=True)


def signed_examples():
    examples = thick_examples()
    for name, (e, p) in (('tie', TIE), ('split', SPLIT), ('MvW', (examples['thick'][0], 5))):
        assert set(marks(e, p)) == {'HH', 'VV'}
        assert place(L, e, p, 'HH') == place(swap(L), e, p, 'VV')
        examples[name] = e, p, 'HH'
    assert {'thick', 'multi'} <= examples.keys()
    seen = set()
    for name, (e, p, tag) in examples.items():
        f = place(L, e, p, tag)
        assert f in (put(L, e, p), put(swap(L), e, p))
        print('positive', name, e, p, tag, 'overlap area and attachments', mark_data(e,p,tag),
              'span', len(f)-1, 'cells', len(physical(f)), 'pitches', pitches(f), flush=True)
        if name == 'split':
            f = swap(star(f))
            print('using both transposed diagrams for the split chart')
        signature = min(f, PortWalk(f, p).shapes[1]), p
        if signature not in seen:
            seen.add(signature)
            print('signed', name, dict(check_pair(f, p, 'full' if name == 'thick' else True)), flush=True)
        else:
            print('signed', name, 'same two physical endpoints as above')


def foil():
    # Two ribbons with the same sorted row lengths but different signed profiles.
    a = (3, 2, 2, 1, 2, 1, 2, 0)
    b = (3, 2, 1, 2, 2, 1, 2, 0)
    assert sorted(lengths(*profile(a))) == sorted(lengths(*profile(b)))
    def signed(f):
        out = Counter()
        for z in routings(f):
            out[tuple(sorted(lengths(profile(f)[0], z)))] += (-1)**parity(z)
        return out
    assert signed(a) != signed(b)
    print('unrelated ribbon profiles distinguish:', dict(signed(a)-signed(b)), dict(signed(b)-signed(a)))
