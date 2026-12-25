"""Cell-poset checks for the tableau action.  No symmetric-function input."""

from collections import Counter
from functools import cache
from random import Random

from .tableau import Cube, rsk, unrsk
from .routing_controls import TIE, SPLIT, mark_data
from .geometry import L, decode, marks, physical, pitches, place, profile, put, slots, star, swap


THICK = (3, 3, 0, 1, 2, 3, 0, 0), 4


@cache
def rows(f):
    cells = physical(f)
    return tuple(tuple(sorted(y for i, y in cells if i == -r)) for r in range(len(profile(f)[0])))


def enum(f, rng=None, mode=0):
    lines = rows(f)
    n = sum(map(len, lines))
    shape = set(physical(f))
    used = set()
    taken = [0]*len(lines)
    word = []

    def rec():
        if len(word) == n:
            yield tuple(word)
            return
        legal = []
        for i, row in enumerate(lines):
            if taken[i] < len(row):
                y = row[taken[i]]
                above = (-i-1, y)
                if above not in shape or above in used:
                    legal.append(i)
        assert legal
        if rng is not None:
            legal = [legal[0] if mode == 1 else legal[-1] if mode == 2 else rng.choice(legal)]
        for i in legal:
            cell = (-i, lines[i][taken[i]])
            word.append(i)
            used.add(cell)
            taken[i] += 1
            yield from rec()
            taken[i] -= 1
            used.remove(cell)
            word.pop()
    yield from rec()


def sample(f, number):
    rng = Random(7551)
    return sorted({next(enum(f, rng, mode)) for mode in range(1, number+1)})


def filling(f, w):
    lines = rows(f)
    answer = {}
    taken = [0]*len(lines)
    for label, i in enumerate(w, 1):
        answer[-i, lines[i][taken[i]]] = label
        taken[i] += 1
    assert tuple(taken) == tuple(map(len, lines))
    for (i, j), a in answer.items():
        assert answer.get((i-1,j), 0) < a and answer.get((i,j-1), 0) < a
    return answer


def reading(w):
    return tuple(sorted(range(1, len(w)+1), key=lambda x: w[x-1]))


def dual(w, i):
    # i is a label, not a row or a Python index.
    a, b, c = sorted((i-1, i, i+1), key=lambda j: (w[j-1], j))
    if i == b:
        return w
    v = list(w)
    v[a-1], v[c-1] = v[c-1], v[a-1]
    return tuple(v)


def desc(w):
    return tuple(i+1 for i, (a,b) in enumerate(zip(w, w[1:])) if a > b)


def rc(f, word):
    h = len(rows(f))
    return tuple(h-1-i for i in reversed(word))


def verify_word(cube, root, w, all_dual=True):
    f = cube.shape(root)
    p, q = rsk(w)
    assert rsk(reading(w))[0] == q and unrsk(p, q) == w
    count = 1 << cube.rank
    images = []
    for u in range(count):
        p1 = cube.move_p(root, u, p)
        w1 = unrsk(p1, q)
        assert rsk(w1) == (p1, q)
        filling(cube.shape(u), w1)
        assert desc(w) == desc(w1) and rsk(reading(w1))[0] == q
        if all_dual:
            for i in range(2, len(w)):
                a = dual(w, i)
                b = dual(w1, i)
                assert rsk(a)[0] == p and rsk(b) == (p1, rsk(a)[1])
                assert cube.move(root, u, a) == b
        images.append((p1, w1))
    assert images[root] == (p, w)
    for u, (p1, w1) in enumerate(images):
        assert cube.move(u, u ^ (count-1), w1) == unrsk(rsk(rc(cube.shape(u), w1))[0], q)
        for v, (p2, w2) in enumerate(images):
            assert cube.move_p(u, v, p1) == p2
            assert cube.move(u ^ (count-1), v ^ (count-1), rc(cube.shape(u), w1)) == rc(cube.shape(v), w2)
    return images


def full_square(pitch):
    cube = Cube(put(L, L, pitch))
    assert cube.rank == 2
    originals = [set(enum(cube.shape(v))) for v in range(4)]
    produced = [set() for _ in range(4)]
    multiplicities = Counter()
    for w in sorted(originals[0]):
        images = verify_word(cube, 0, w)
        multiplicities[rsk(w)[1]] += 1
        for v, (_, w1) in enumerate(images):
            assert w1 not in produced[v]
            produced[v].add(w1)
    assert produced == originals
    assert cube.stats['wall switches' if pitch == 2 else 'seam toggles'] > 0
    print('two-corner square p', pitch, 'vertices', 4, 'SYT per vertex', len(originals[0]),
          'max rectification fiber', max(multiplicities.values()), 'cumulative', dict(cube.stats), flush=True)
    return cube, originals


def witness(cube, originals):
    # Pick a case in a multiplicity space, not a forced singleton match.
    groups = {}
    for w in sorted(originals[0]):
        groups.setdefault(rsk(w)[1], []).append(w)
    def fmt(w):
        return ''.join(str(v+1) for v in w)
    for q, block in groups.items():
        if len(block) < 2:
            continue
        this = [cube.move(0, 1, w) for w in block]
        if this != sorted(this):
            print('not lexicographic within rectification', q, 'rows bottom=1',
                  [(fmt(w), fmt(u)) for w, u in zip(block, this)][:6], flush=True)
            break
    else:
        print('no lex mismatch detected for this edge', flush=True)
    w = next(w for w in sorted(originals[0]) if desc(w) != desc(rc(cube.shape(0), w)))
    print('example bottom=1', [fmt(cube.move(0, v, w)) for v in range(4)], 'Des', desc(w),
          'raw turn', fmt(rc(cube.shape(0), w)), desc(rc(cube.shape(0), w)), flush=True)


def check_marks():
    for name, (e, p) in (('tie', TIE), ('split', SPLIT), ('thick', THICK), ('MvW', (THICK[0], 5))):
        if len(argv) > 1 and name not in argv[1:]:
            continue
        tags = marks(e, p)
        t = slots(e, p)
        f = put(L, e, p)
        cube = Cube(f)
        assert cube.rank == 2 and pitches(f)[0] == p
        if name == 'thick':
            assert mark_data(e, p, 'VH')[0] > len(e)-1-p
        else:
            assert set(tags) == {'HH', 'VV'}
            assert (t[0][0] == t[1][0]) == (name != 'split')
            if name == 'MvW':
                assert mark_data(e, p, 'HH') == (2, 2, 2)
        for v in range(4):
            g = cube.shape(v)
            d, inner = decode(g, p)
            for tag in marks(inner, p):
                rev = tag == ('HH' if slots(inner, p)[0][1] == 2 else 'VV')
                outer = swap(d) if rev else d
                assert place(outer, inner, p, tag) == g
                assert place(star(outer), inner, p, tag) == cube.shape(v^1)
                assert place(outer, star(inner), p, tag[::-1]) == cube.shape(v^2)
        probes = sample(cube.shape(0), 10)
        for w in probes:
            verify_word(cube, 0, w)
        print(name, 'tags', sorted(tags), 'sample SYT', len(probes), 'cells', len(probes[0]),
              'four vertices', dict(cube.stats), flush=True)


def near_rows(f):
    """One rectification carrier per admissible adjacent row transfer."""
    lines = rows(f)
    w = tuple(i for i in reversed(range(len(lines))) for _ in lines[i])
    yield w
    for a, (low, high) in enumerate(zip(lines, lines[1:])):
        split = sum(len(row) for row in lines[a+1:])
        leave = max(len(low), len(high))+1-len(low)
        if leave <= len(high) and high[-leave] > low[-1]:
            result = w[:split-leave] + (a,)*len(low) + (a+1,)*leave + w[split+len(low):]
            filling(f, result)
            assert rsk(w)[0] != rsk(result)[0]
            yield result


def many_axes():
    a = put(L, L, 2)
    for name, f in (('mixed cube', put(a, L, 2)),
                    ('empty cube', put(put(L, L, 3), L, 3)),
                    ('trailing self-turn', put(a, (3,3,0,2,3,0,0), 4)),
                    ('row tail', put(a, (3,2,0), 2)),
                    ('noncorner', put((3,3,0,2,0), L, 2)),
                    ('empty thick', put(L, (3,3,0,2,0), 4))):
        if len(argv) > 1 and name not in argv[1:]:
            continue
        cube = Cube(f)
        assert cube.rank == (3 if 'cube' in name else 2)
        if name == 'trailing self-turn' and 'stress' not in argv:
            probes = list(near_rows(cube.shape(0)))
            assert len(probes) > 1
        else:
            probes = sample(cube.shape(0), 8)
        for w in probes:
            verify_word(cube, 0, w, all_dual=False)
        print(name, 'axes', cube.rank, 'folded pitches', cube.cuts, 'sample SYT', len(probes),
              'cells', len(probes[0]), dict(cube.stats), flush=True)
