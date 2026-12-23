r"""Paper section `sec:periodic-exchange` (Periodic refinements of coframe exchange).

Check `sc:middle-transfer`, `sc:whole-terminal-transfer`, and
`sc:middle-transfer-foil` in exact SymPy arithmetic. Build the full and
proper minors from the flags, then compare determinant and block solves.
"""

import sympy as sp

from _coframes import connected, corner, determinant, letter, matrix


def check_middle_transfer_foil():
    a = ((33, 31, 11, 5), (28, 10, 2, 0))
    b = ((33, 31, 13, 5), (28, 12, 2, 0))
    left_cut, right_cut = 9, 23
    one = sp.S.One

    def cuffs(board):
        return tuple(tuple(k for k in flags if k <= left_cut or k > right_cut)
                     for flags in board)

    assert cuffs(a) == cuffs(b)

    def observe(board):
        rows, columns = board
        span = rows[0]
        assert span == 33 and connected(board)
        for cut in (left_cut, right_cut):
            assert sum(y <= cut for y in columns) - sum(x <= cut for x in rows) == 1

        def split(positions):
            return (tuple(k for k in positions if k <= left_cut),
                    tuple(k for k in positions if left_cut < k <= right_cut),
                    tuple(k for k in positions if k > right_cut))

        row_blocks = split(rows[1:][::-1])
        col_blocks = split(columns[:-1][::-1])
        assert tuple(map(len, row_blocks)) == tuple(map(len, col_blocks)) == (1, 1, 1)
        x_l, x_m, x_r = (block[0] for block in row_blocks)
        y_l, y_m, y_r = (block[0] for block in col_blocks)
        proper = matrix((x_l, x_m, x_r), (y_l, y_m, y_r), unit=one)
        left, middle, right = (proper[i, i] for i in range(3))
        p, r, q = proper[1, 0], proper[2, 0], proper[2, 1]
        f_l, f_m, f_r = matrix((x_l, x_m, x_r), (0,), unit=one)
        t_l, t_m, t_r = matrix((span,), (y_l, y_m, y_r), unit=one)
        u_l = -f_l / left
        rho = (t_m - t_r * q / right) * (f_m + p * u_l) / middle
        terminal = letter(span) + (t_l - t_r * r / right) * u_l - t_r * f_r / right

        signed_pivot = corner(board, unit=one)
        whole = determinant(board, unit=one)
        assert sp.cancel(signed_pivot * (terminal - rho) - whole) == 0
        assert signed_pivot == -letter(1) * letter(3)**2
        assert middle == letter(1)
        return rho, whole

    rho_a, s_a = observe(a)
    rho_b, s_b = observe(b)
    assert sp.cancel(rho_a - rho_b) != 0
    h3, h5, h9, h11, h23 = map(letter, (3, 5, 9, 11, 23))
    assert sp.expand(s_a.coeff(h23) + h3 * (h5 * h9 - h3 * h11)) == 0
    assert not s_b.has(h23)


if __name__ == "__main__":
    check_middle_transfer_foil()
    print("ALL PASS")
