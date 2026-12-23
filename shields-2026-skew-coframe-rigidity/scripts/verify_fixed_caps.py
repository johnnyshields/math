r"""Paper section `sec:fixed-caps` (Cap rigidity and coframe comparison).

Targets `sc:splice-flags`, `sc:splice-identity`, `sc:fixed-cap`,
`ex:same-cell-cap`, and `fig:cell-splice`.  SymPy rebuilds actual splices
from complete flags and compares their determinants with the two-coframe
coefficient formula.  The 00-splice sweep uses children through span four
and caps consisting of a cell, a two-cell row, or a two-cell column.
Additional checks cover the unit and positive-span cofaces in
`sc:fcp-numerator-flags` and `sc:11-normalized-cofactor`, `sc:11-product`,
the limits of `sc:11-two-cap`, the differentiated prefix equations,
and `sc:last-cut-difference` on explicit flag fixtures.
The finite sweep corroborates the mechanism, not the uniform induction.
"""

from collections import defaultdict
from itertools import combinations

import sympy as sp

from _coframes import (
    z, letter, determinant, corner, right_coframe, left_coframe, clock, matrix,
    coefficient, zero, connected, connected_boards, rotate, splice, cells,
    raw,
)

CELL = ((1,), (0,))
HOOK = ((3, 1), (1, 0))
MATE = ((3, 2), (2, 0))
MIXED = ((7, 5, 4, 3, 1), (5, 4, 2, 1, 0))


def check_splice_identity():
    caps = (CELL, ((2,), (0,)), ((2, 1), (1, 0)))
    groups = defaultdict(list)
    for span in range(1, 5):
        for child in connected_boards(span):
            groups[(span, determinant(child, unit=1))].append(child)
            for cap in caps:
                joined = splice(cap, child)
                assert connected(cap) and connected(child) and connected(joined)
                assert joined[0][0] == span + cap[0][0]
                assert len(cells(joined)) == len(cells(cap)) + len(cells(child))
                g = right_coframe(child, unit=1)
                c = left_coframe(cap, unit=1)
                rhs = corner(cap, unit=1) * corner(child, unit=1) * coefficient(
                    clock(span + cap[0][0], unit=1) * c * g, span + cap[0][0])
                assert zero(determinant(joined, unit=1) - rhs)
    pairs = 0
    for boards in groups.values():
        for first, second in combinations(boards, 2):
            pairs += 1
            assert first != second
            for cap in caps:
                assert not zero(determinant(splice(cap, first), unit=1)
                                - determinant(splice(cap, second), unit=1))
    assert pairs > 0
    print("PASS: actual 00-splice lists, areas, full coframe identity, and fixed-cap separation")


def check_cell_illustration():
    assert rotate(HOOK) == MATE
    assert zero(determinant(HOOK, unit=1) - determinant(MATE, unit=1))
    first, second = splice(CELL, HOOK), splice(CELL, MATE)
    assert first == ((4, 1), (1, 0))
    assert second == ((4, 2), (2, 0))
    assert cells(HOOK) == frozenset({(1, 1), (1, 2), (2, 1)})
    assert cells(MATE) == frozenset({(1, 2), (2, 1), (2, 2)})
    assert cells(first) == cells(HOOK) | {(1, 3)}
    assert cells(second) == cells(MATE) | {(1, 3)}
    assert len(first[0]) == len(HOOK[0]) and len(second[0]) == len(MATE[0])
    assert set(first[0]) & set(first[1]) == {1}
    assert set(second[0]) & set(second[1]) == {2}
    assert zero(determinant(first, unit=1) - (letter(1) * letter(3) - letter(4)))
    assert zero(determinant(second, unit=1) - (letter(2) ** 2 - letter(4)))
    assert not zero(determinant(first, unit=1) - determinant(second, unit=1))
    # Equal cap FUNCTIONS do not meet the same-literal-cap hypothesis.
    assert HOOK != MATE
    assert zero(determinant(splice(HOOK, HOOK), unit=1)
                - determinant(splice(MATE, MATE), unit=1))
    print("PASS: figure cells and determinants; replacing a literal cap by an equal-function cap fails")


def check_fixed_cap_cofaces():
    rows, cols = MIXED
    span = rows[0]
    whole = matrix(rows, cols, unit=1)
    pivot = corner(MIXED, unit=1)
    for t, y in ((3, 2), (4, 4)):
        higher_rows = tuple(x for x in rows[1:] if x > t)
        higher_cols = tuple(j for j in cols[:-1] if j > t)
        cap = (tuple(x - t for x in (span, *higher_rows)),
               (*(j - t for j in higher_cols), 0))
        assert connected(cap)
        numerator = ((span, *higher_rows), (*higher_cols, y))
        normalized = tuple(tuple(j - y for j in flags) for flags in numerator)
        assert normalized == (cap if t == y else splice(cap, ((t - y,), (0,))))
        higher = matrix(higher_rows, higher_cols, unit=1).det()
        block = raw(t - y, unit=1)
        expected = (-1)**(len(higher_rows) + 1) * determinant(numerator, unit=1) / (higher * block)
        actual = whole.cofactor(rows.index(t), cols.index(0)) / pivot
        assert not zero(expected) and zero(actual - expected)
    print("PASS: fixed-cap cofaces at a unit and a positive-span block")


def check_11_splice_observations():
    # The larger child has a positive-span component between unit blocks.
    for child in (HOOK, MATE, MIXED):
        rows, cols = child
        span = rows[0]
        child_proper = matrix(rows[1:], cols[:-1], unit=1)
        child_word = right_coframe(child, unit=1)
        for terminal, cap_cols, proper_rows in (
            (span + 2, (span,), (span + 1,)),
            (span + 4, (span + 1, span), (span + 3, span + 2)),
            (span + 3, (span + 1,), (span + 2,)),
            (span + 1, (), ()),
        ):
            cap_rows = (terminal, *proper_rows)
            joined = ((*cap_rows, *rows[1:]), (*cap_cols, *cols))
            assert connected(child) and connected(joined)
            assert joined[0][0] == terminal and span not in joined[0]
            cap_proper = matrix(proper_rows, cap_cols, unit=1)
            cap_word = 1
            if cap_cols:
                cap_weights = -matrix((terminal,), cap_cols, unit=1) * cap_proper.inv()
                cap_word += sum(w * z**(terminal - x) for w, x in zip(cap_weights, proper_rows))
            n, k = len(rows) - 1, len(cap_cols)
            pivot = (-1)**(n + k) * child_proper.det() * cap_proper.det()
            heat = clock(terminal, unit=1) * cap_word
            assert zero(determinant(joined, unit=1) - pivot * coefficient(heat * child_word, terminal))
            if child != MIXED:
                continue

            # Test a positive-span component and a unit, with different numbers of higher rows.
            joined_matrix = matrix(*joined, unit=1)
            for t, y in ((3, 2), (4, 4)):
                higher_rows = tuple(x for x in rows[1:] if x > t)
                higher_cols = tuple(i for i in cols[:-1] if i > t)
                assert len(higher_rows) == len(higher_cols)
                higher = matrix(higher_rows, higher_cols, unit=1)
                block = matrix((t,), (y,), unit=1).det()
                numerator_flags = ((*cap_rows, *higher_rows), (*cap_cols, *higher_cols, y))
                ratio = (-1)**(len(higher_rows) + k + 1) * determinant(numerator_flags, unit=1) / (
                    cap_proper.det() * higher.det() * block
                )
                direct = joined_matrix.cofactor(joined[0].index(t), joined[1].index(0)) / pivot
                column = -child_proper.inv()[:, rows[1:].index(t)]
                response = sum(w * z**i for w, i in zip(column, cols[:-1]))
                assert zero(ratio - direct)
                assert zero(coefficient(heat * response, terminal) - direct)
    print("PASS: signed 11-splice observations and normalized cofactors (unit and positive span)")

def check_two_cap_limits():
    def observe(board, terminal):
        rows, cols = board
        return determinant(((terminal, terminal - 1, *rows[1:]), (5, *cols)), unit=1)

    a, b = ((5, 4, 2), (4, 1, 0)), ((5, 3, 2), (3, 1, 0))
    assert a != b and all(connected(board) for board in (a, b))
    h1, h2, h3, h4, h5, h6, h7 = map(letter, range(1, 8))
    common = ((h2**2 - h1*h3)*(h2*h3 - h1*h4)
              - h2*(h2*h5 - h1*h6) + h1*(h2*h6 - h1*h7))
    assert all(zero(observe(board, 7) - common) for board in (a, b))
    assert not zero(observe(a, 8) - observe(b, 8))

    a, b = ((5, 3, 2), (4, 2, 0)), ((5, 3, 1), (4, 1, 0))
    assert a != b and all(not connected(board) for board in (a, b))
    for terminal in (7, 8):
        j = terminal - 5
        common = (h1*h2 - h3) * (letter(j)**2 - letter(j - 1)*letter(j + 1))
        assert all(zero(observe(board, terminal) - common) for board in (a, b))
    print("PASS: one-cap collision and disconnected two-cap collision")


def check_prefix_derivative():
    # The shared high row has both a proper-matrix letter and a crossing
    # letter above the remaining rows.  Neither derivative may be dropped.
    boards = (((8, 7, 2), (4, 1, 0)), ((8, 7, 3), (4, 1, 0)))
    assert all(connected(board) for board in boards)
    q = right_coframe(boards[0], unit=1) - right_coframe(boards[1], unit=1)
    for degree in (3, 4, 6):
        derivative = q.diff(letter(degree))
        for row in (2, 3):
            board = next(board for board in boards if row in board[0])
            coframe = right_coframe(board, unit=1)
            assert zero(coefficient(clock(7, unit=1) * coframe.diff(letter(degree)), row)
                        + coefficient(coframe, row - degree))
        inhomogeneous = coefficient(q, 7 - degree)
        assert zero(inhomogeneous) == (degree == 4)
        assert zero(sum(raw(7 - col, unit=1) * coefficient(derivative, col) for col in (1, 4))
                    + inhomogeneous)
    print("PASS: differentiated coframe equations at a remaining row and above it")


def check_shifted_cap_valuation():
    def ratio(board, shift):
        rows, cols = board
        return determinant((rows, (*cols[:-1], -shift)), unit=1) / determinant(board, unit=1)

    def cost(poly):
        letters = sorted(poly.free_symbols, key=lambda sym: int(sym.name[1:]))
        if not letters:
            return 0
        weights = [int(sym.name[1:])**2 for sym in letters]
        return min(sum(w * p for w, p in zip(weights, monomial))
                   for monomial in sp.Poly(poly, *letters).monoms())

    for a, b, alpha, offset in (
        (((0,), (0,)), CELL, 0, 0),
        (CELL, ((2,), (0,)), 1, 0),
        (HOOK, ((4, 1), (1, 0)), 1, 4),
    ):
        for shift in (1, 2, 4):
            num, den = sp.fraction(sp.cancel(ratio(a, shift) - ratio(b, shift)))
            assert num != 0
            assert cost(num) - cost(den) == shift**2 + 2*alpha*shift + offset
    print("PASS: shifted cap separation for units, unequal first lengths and equal first lengths")


def check_last_cut_difference():
    fixtures = (
        (((5, 2, 1), (2, 1, 0)), ((5, 3, 1), (2, 1, 0))),
        (((5, 2), (2, 0)), ((5, 3), (2, 0))),
        (((5, 2), (2, 0)), ((5, 3), (3, 0))),
    )

    def height(board, k):
        x, y = board
        return sum(j <= k for j in y) - sum(j <= k for j in x)

    def first_block(board, first):
        rows, cols = board
        end = next(k for k in range(first, rows[0]) if height(board, k) == 1)
        return (tuple(x for x in rows if first <= x <= end),
                tuple(y for y in cols if first <= y <= end))

    def cap_ratio(block, j):
        rows, cols = block
        # Move the first absolute column from the block's start to j.
        return determinant((rows, (*cols[:-1], j)), unit=1) / determinant(block, unit=1)

    for a, b in fixtures:
        assert connected(a) and connected(b) and a[0][0] == b[0][0]
        first_change = min((set(a[0]) ^ set(b[0])) | (set(a[1]) ^ set(b[1])))
        cut = max(i for i in range(first_change) if height(a, i) == 1)
        first_a, first_b = (min(y for y in board[1] if y > cut) for board in (a, b))
        first = min(first_a, first_b)
        assert cut == first - 1
        u_a, u_b = (right_coframe(board, unit=1) for board in (a, b))
        difference = u_a - u_b
        assert all(zero(coefficient(difference, j)) for j in range(first))
        assert not zero(coefficient(difference, first))
        if first_a == first_b:
            prefix = tuple(j for j in a[1] if j < first)
            e_a, e_b = (first_block(board, first) for board in (a, b))
            expected = -sum(coefficient(u_a, j) * (cap_ratio(e_a, j) - cap_ratio(e_b, j))
                            for j in prefix)
            assert zero(coefficient(difference, first) - expected)
    print("PASS: last common cut and coframe coefficient on three distinct flag pairs")


if __name__ == "__main__":
    check_splice_identity()
    check_cell_illustration()
    check_fixed_cap_cofaces()
    check_11_splice_observations()
    check_two_cap_limits()
    check_prefix_derivative()
    check_shifted_cap_valuation()
    check_last_cut_difference()
    print("ALL PASS")
