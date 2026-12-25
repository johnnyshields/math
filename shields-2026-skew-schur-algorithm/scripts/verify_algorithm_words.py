"""Boundary examples in Decoding a connected Schur class (`sec:decode`),
Depth and turns in a connected class (`sec:depth`), and Two changing boundary
words (`sec:changing`).
"""
from itertools import product


def bits(digit):
    return digit//2, digit%2


def digits(word):
    return tuple(map(int, word))


def turn(word):
    turn_digit = (3,1,2,0)
    return tuple(turn_digit[x] for x in reversed(word))


def height(word):
    h = 0
    for digit in word:
        h += sum(bits(digit))-1
        yield h


def connected(word):
    heights = tuple(height(word))
    return bool(heights and heights[-1] == 0 and all(h > 0 for h in heights[:-1]))


def partitions(word):
    starts = [i for i,d in reversed(list(enumerate(word))) if d//2]
    ends = [i for i,d in reversed(list(enumerate(word))) if not d%2]
    h = len(starts)
    return (tuple(v+i+1-h for i,v in enumerate(ends)),
            tuple(u+i+1-h for i,u in enumerate(starts) if u+i+1-h))


def slots(word, pitch):
    return [(r,label) for r in range(pitch) for label in range(2)
            if len({bits(d)[label] for d in word[r::pitch]}) > 1]


def first_pitch(word):
    return min((p for p in range(2, (len(word)-1)//2+1) if len(slots(word,p)) == 2),
               key=lambda p: ((len(word)-1)%p,p), default=None)


def insert(outer, inner, p):
    head, tail = inner[:p], inner[p:]
    template = [list(bits(d)) for d in head*(len(outer)-1)+tail]
    positions = [(r,k) for r in range(len(tail)) for k in range(2)
                 if bits(head[r])[k] != bits(tail[r])[k]]
    assert len(positions) == 2 and all(bits(head[r])[k] > bits(tail[r])[k] for r,k in positions)
    for j,d in enumerate(outer):
        for b,(r,k) in zip(bits(d),positions):
            template[j*p+r][k] = b
    return tuple(2*y+z for y,z in template)


def check_normal_forms():
    corner = digits('3210')
    mate = turn(corner)
    assert min(corner,mate) == digits('3120')
    assert (partitions(corner),partitions(mate)) == (((2,1),()), ((2,2),(1,)))
    assert min(partitions(corner),partitions(mate)) == partitions(corner)
    for n in (2,3):
        shapes = {word for middle in product(range(4),repeat=n-1)
                  if connected(word := (3,*middle,0))}
        symmetric = {word for word in shapes if turn(word) == word}
        assert len(shapes) == (2 if n==2 else 5)
        assert shapes - symmetric == (set() if n==2 else {corner,mate})


def check_corner_tower():
    corner = digits('3210')
    inputs = (corner,turn(corner))
    outputs = {insert(a,b,2) for a,b in product(inputs,repeat=2)}
    assert len(outputs) == 4 and all(connected(w) and first_pitch(w)==2 for w in outputs)
    f,g = map(digits,('31213020','31302120'))
    assert {f,g} <= outputs and f != g != turn(f)
    for w in outputs:
        distances = [sum(sum(a != b for a,b in zip(bits(i),bits(j))) for i,j in zip(w,v))
                     for v in outputs if w != v]
        assert sorted(distances) == [4,8,8]


def check_pitch_change():
    first, second = map(digits,('311121210','311211210'))
    assert sorted(first) == sorted(second) and all(connected(w) for w in (first,second))
    indices = [i for i,(a,b) in enumerate(zip(first,second)) if a != b]
    assert indices[1] == indices[0]+1
    assert (first_pitch(first),first_pitch(second)) == (2,3)


if __name__ == '__main__':
    check_normal_forms()
    check_corner_tower()
    check_pitch_change()
    print('ALL PASS')
