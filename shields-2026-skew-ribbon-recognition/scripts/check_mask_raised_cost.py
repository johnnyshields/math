"""Raised-entry weight against available cost (the normalized mask budget).

With the doubled potential pot(x) = 2 (x // r) + [x % r > v], pivot weight pw(m) = 2 (m // r) on
the letter h_m with m % r == v, m > v (zero on every other letter), and Q = M r + v - w with
0 <= w < v < r, the raised entry h_{Q + x - y} satisfies

    pw(Q + x - y) <= max(0, 2 M + pot(x) - pot(y))                     (always)
    pw(Q + x - y) <= 2 M + pot(x) - pot(y)                             (only when that cost is >= 0)

and the literal statement "the pivot weight does not exceed the available cost" fails exactly when
the cost is negative: the entry is then a nonzero letter of weight zero.
"""


def pot(r, v, x):
    return 2 * (x // r) + (0 if x % r <= v else 1)


def pw(r, v, m):
    return 2 * (m // r) if (m % r == v and m > v) else 0


def main():
    negative = 0
    for r in range(2, 8):
        for v in range(r):
            for w in range(v):
                for M in range(1, 4):
                    Q = M * r + v - w
                    for x in range(r * (2 * M + 3)):
                        for y in range(r * (2 * M + 3)):
                            m = Q + x - y
                            if m < 1:
                                continue
                            cost = 2 * M + pot(r, v, x) - pot(r, v, y)
                            assert pw(r, v, m) <= max(0, cost), (r, v, w, M, x, y)
                            if cost < 0:
                                negative += 1
                            else:
                                assert pw(r, v, m) <= cost
    assert negative > 0
    r, v, w, M, x, y = 3, 2, 0, 1, 2, 6
    assert M * r + v - w + x - y == 1 and 2 * M + pot(r, v, x) - pot(r, v, y) == -2
    # Actual native lists and ports: marked blocks 0..M (residues 0..v), private blocks 0..M-1
    # (residues v+1..r-1), ports r x + s, r y + t with 0 <= x, y <= M and 0 <= s, t <= v.  These
    # supersets of the real index sets contain no pair of negative available cost.
    pairs = 0
    for r in range(2, 9):
        for v in range(r):
            for w in range(v):
                for M in range(1, 4):
                    Q = M * r + v - w
                    nat = [r * j + b for j in range(M + 1) for b in range(v + 1)]
                    nat += [r * j + b for j in range(M) for b in range(v + 1, r)]
                    ports = [r * x + s for x in range(M + 1) for s in range(v + 1)]
                    labs = sorted(set(nat + ports))
                    for x in labs:
                        for y in labs:
                            if Q + x - y < 0:
                                continue
                            pairs += 1
                            assert 2 * M + pot(r, v, x) - pot(r, v, y) >= 0, (r, v, w, M, x, y)
                            assert pw(r, v, Q + x - y) <= 2 * M + pot(r, v, x) - pot(r, v, y)
    print("mask raised cost: corrected bound holds; negative-cost entries:", negative,
          "; native/port pairs checked:", pairs, "(none negative)")


if __name__ == "__main__":
    main()
