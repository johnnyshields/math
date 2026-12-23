"""The boards fed to `hdetK` by `fixed_solution_gen` at the neutral top letter, with nonempty
private bands (ph:zero-matrix, app:cofaces).

Finer lists as in check_mixed_baseline_det.py: X_J = X_W u B_- u (r + X_W),
Y_J = (Y_W u {s}) u C_- u (r + (Y_W \\ t)).  The consumed boards are rows X_J u (r + B_-) and
columns {r+s} u (Y_J \\ n) u (r + C_-), for n in {t, 0}.  Each must be nonzero at the neutral
top letter h_N* (the root of det JT(X_J, Y_J), linear in h_N), and for n = 0 the determinant
must not involve h_N at all.  Exact rationals at random points; asserts both.
"""

import random

import sympy as sp

CONFIGS = [  # r, v, s, X_W, Y_W, B_-, C_-
    (7, 3, 2, [3, 2], [1, 0], [5], [4]),
    (7, 3, 2, [3, 2], [1, 0], [6], [5]),
    (7, 3, 2, [3, 2], [1, 0], [4, 6], [5, 6]),
    (7, 3, 1, [3, 1], [2, 0], [4], [6]),
    (6, 3, 2, [3, 2], [1, 0], [4, 5], [4, 5]),
]


def run(cfg, t, rng):
    r, v, s, XW, YW, B, C = cfg
    if t not in YW:
        return None
    letters = sp.symbols('h0:%d' % (2 * r + 2))
    N = r + v

    def h(i):
        return letters[i] if i >= 0 else sp.S.Zero

    def mat(rows, cols):
        return sp.Matrix([[h(x - y) for y in cols] for x in rows])

    X = sorted(XW + B + [r + x for x in XW], reverse=True)
    Y = sorted(set(YW) | {s} | set(C) | {r + y for y in YW if y != t}, reverse=True)
    if len(X) != len(Y) or any(Y[i] > X[i] for i in range(len(X))):
        return None
    det1 = sp.Poly(sp.expand(mat(X, Y).det()), letters[N])
    if det1.degree() != 1:
        return None
    a, b = det1.all_coeffs()
    star = -b / a
    rows = sorted(set(X) | {r + x for x in B}, reverse=True)
    out = []
    for n in sorted({t, 0}):
        cols = sorted({r + s} | (set(Y) - {n}) | {r + c for c in C}, reverse=True)
        if len(rows) != len(cols):
            return None
        d = sp.Poly(sp.expand(mat(rows, cols).det()), letters[N])
        if n == 0:
            assert d.degree() <= 0, 'h_N occurs in the n=0 board'
        pt = {letters[i]: sp.Rational(rng.randint(2, 50), rng.randint(1, 9))
              for i in range(len(letters)) if i != N}
        val = d.as_expr().subs({**pt, letters[N]: star.subs(pt)})
        assert val != 0, (cfg, t, n)
        out.append((n, d.degree()))
    return X, Y, rows, out


if __name__ == '__main__':
    rng = random.Random(11)
    tested = 0
    for cfg in CONFIGS:
        for t in cfg[4]:
            res = run(cfg, t, rng)
            if res is None:
                continue
            tested += 1
            print(f'cfg={cfg} t={t}: X_J={res[0]} Y_J={res[1]} rows={res[2]} '
                  f'(n, deg_hN)={res[3]}: nonzero at h_N*')
    assert tested >= 4
    print('consumed boards nonzero at the neutral top letter:', tested, 'cases')
