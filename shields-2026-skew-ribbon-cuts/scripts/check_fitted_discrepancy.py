r"""Paper section `sec:insertion` (Insertion into a marked gap).

Check `prop:obstruction` and `ex:seat` by enumerating distinct orders, not
named permutations.  Compare the full counts with the two window counts
in `eq:insertion` using exact integers.
"""

from itertools import accumulate, permutations


def orders(cuts, lengths, start=0):
    return {order for order in permutations(lengths)
            if all(start + x in cuts for x in accumulate(order[:-1]))}


def check():
    # The two samples are 10 and 01, so the first birth is t = 1 with
    # exterior {1} and positive sign. Each row has its first internal cut.
    d, n = 5, 3
    for r in (2, 3):
        internal = {1, 6, 11, r, d * n - r}
        f, g = internal | {d}, internal | {2 * d}
        colors = (0, 1, 0, 0, -1)
        # The profile has least period five since five is prime and it is nonconstant.
        for i in range(1, d * n):
            if i % d:
                assert (i in f) == (i in g)
                assert (i in f) - (d * n - i in f) == colors[i % d]
        differences = [(i in f) - (i + d in f) for i in (r, r + d)]
        assert differences == [1, 0]
        # Reflection puts the opposite difference in the complementary column.
        assert [(i in f) - (i + d in f) for i in (d - r, 2 * d - r)] == [0, -1]

        # A singleton insertion is a grid part. The whole orders are
        # precisely the scaled sampled orders, one on each ribbon.
        singleton = (2 * d,)
        assert orders(internal, singleton) == orders(internal, singleton, start=d) == {singleton}
        assert orders(f, (d, *singleton)) == {(d, 2 * d)}
        assert orders(g, (d, *singleton)) == {(2 * d, d)}

        # eq:fitted at the first lift with colored residue v = 1.
        triple = (r, d + 1, d - r - 1)
        assert colors[r] == 0 and colors[1] != colors[r + 1]
        assert sum(triple) == 2 * d and all(x % d for x in triple)
        initial = orders(internal, triple)
        terminal = orders(internal, triple, start=d)
        full_f, full_g = orders(f, (d, *triple)), orders(g, (d, *triple))
        difference = len(full_f) - len(full_g)
        assert difference == len(terminal) - len(initial)
        assert difference == (1 if r == 2 else 2)
        if r == 2:
            assert full_f == {(6, 5, 2, 2), (5, 6, 2, 2)}
            assert full_g == {(6, 5, 2, 2)}
    print('PASS: fitted whole-count differences 1 and 2, including the repeated pair')


if __name__ == '__main__':
    check()
