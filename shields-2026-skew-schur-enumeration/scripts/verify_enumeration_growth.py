"""Exact enclosures in Growth at fixed span (`sec:classes-by-span`) and
Growth at fixed area (`sec:classes-by-area`).
"""
from fractions import Fraction
from math import comb


def return_value(t, weighted):
    x, y = (t * t, t) if weighted else (t, Fraction(1))
    tail_ratio = 4 * x**14
    assert tail_ratio < 1
    lower, upper = Fraction(0), tail_ratio / (1 - tail_ratio)
    for k in range(12, 0, -1):
        base = x ** (k + 1)
        lower_denominator = 1 - base * (1 + y + lower)
        upper_denominator = 1 - base * (1 + y + upper)
        assert lower_denominator >= upper_denominator > 0
        lower = base * y / lower_denominator
        upper = base * y / upper_denominator
    return x * (1 + y + lower), x * (1 + y + upper)


def check_area_roots():
    scale = 10**9
    for weighted, lower in ((False, 2309138593), (True, 1420090487)):
        assert return_value(Fraction(scale, lower), weighted)[0] > 1
        assert return_value(Fraction(scale, lower + 1), weighted)[1] < 1


def check_span_floors():
    floors = (4734200413, 6774239859, 4784785425, 6821805528, 14981493320)
    small = ((2, 4), (2, 4, 12))
    scale = 10**9
    cutoff = 30
    expected = iter(floors)
    for k, short_counts in enumerate(small, 2):
        for residue, start in enumerate(short_counts):
            lower = Fraction(start)
            for i in range(cutoff):
                w = residue + k * i
                lower += Fraction((w + 1) * comb(2 * w, w) + 4**w, 4 ** (w + i))
            err = Fraction(4 * (3 * (residue + cutoff * k + 2) + k), 9 * 4**cutoff)
            upper = lower + err
            a = next(expected)
            assert a < scale * lower < scale * upper < a + 1


if __name__ == '__main__':
    check_span_floors()
    check_area_roots()
    print('ALL PASS')
