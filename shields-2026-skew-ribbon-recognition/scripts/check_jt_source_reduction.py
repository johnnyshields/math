r"""The Jacobi-Trudi half of the source reduction (rt:principal-star, "The actual source blocks
and endpoint records").

Paper section `app:endpoints`, proof of rt:principal-star.  Over exact rationals, for a small
marked source (period r, width v, marked sets Bp, Cp in [0, v], private sets Bm, Cm in
(v, r-1]) and a random weight function h (h_n = 0 for n < 0), the script asserts, in the
ascending convention of the Lean files `SourceReductionJT*.lean`:

* det N = B^(M+1) C^M for the native Jacobi-Trudi matrix N of I_M, C_M;
* the sorted determinant of I_M + {r x + s}, C_M + {r y + t} equals G_{x-y} (BC)^(M-x+y)
  for y <= x <= M and 0 for x < y;
* the bordered determinant carries the sign (-1)^(a_s + a_t + (x+y) n0), where a_s = #{b in Bp,
  b < s}, and equals the sorted one times that sign;
* the Schur complement Z = H - P N^{-1} Q0 has entries eta rho_x f_{x-y} sigma_y.
"""
import itertools
import random

from sympy import Matrix, Rational

random.seed(20260101)


def jt(h, rows, cols):
    rows, cols = sorted(rows), sorted(cols)
    assert len(rows) == len(cols)
    return Matrix(len(rows), len(cols), lambda i, j: h(rows[i] - cols[j])).det() if rows else 1


def run(r, v, Bp, Bm, Cp, Cm, s, t, M, ports):
    vals = {n: Rational(random.randint(1, 9), random.randint(1, 9)) for n in range(0, 400)}

    def h(n):
        return vals[n] if n >= 0 else Rational(0)

    def block(a, S, T):
        return [r * (a // 2) + b for b in (S if a % 2 == 0 else T)]

    I = sorted(x for a in range(2 * M + 1) for x in block(a, Bp, Bm))
    C = sorted(x for a in range(2 * M + 1) for x in block(a, Cp, Cm))
    B = jt(h, Bp, Cp)
    Cc = jt(h, Bm, Cm)
    n0 = len(Bp) + len(Bm)
    N = Matrix(len(I), len(I), lambda i, j: h(I[i] - C[j]))
    assert N.det() == B ** (M + 1) * Cc ** M
    A = jt(h, Bp + [s], Cp + [t])
    assert B != 0 and Cc != 0 and A != 0
    for x, y in itertools.product(range(M + 1), repeat=2):
        d = jt(h, I + [r * x + s], C + [r * y + t])
        if x < y:
            assert d == 0
        else:
            Gj = jt(h, [b for a in range(2 * (x - y) + 1) for b in block(a, Bp, Bm)] + [r * (x - y) + s],
                    [c for a in range(2 * (x - y) + 1) for c in block(a, Cp, Cm)] + [t])
            assert d == Gj * (B * Cc) ** (M - x + y)
    # Schur complement over the ports
    xs, ys = ports
    Q0 = Matrix(len(I), len(ys), lambda i, b: h(I[i] - (r * ys[b] + t)))
    P = Matrix(len(xs), len(I), lambda a, j: h(r * xs[a] + s - C[j]))
    H = Matrix(len(xs), len(ys), lambda a, b: h(r * xs[a] + s - (r * ys[b] + t)))
    Z = H - P * N.inv() * Q0
    alpha_s = sum(1 for b in Bp if b < s)
    alpha_t = sum(1 for c in Cp if c < t)
    eta = (-1) ** (alpha_s + alpha_t) * A / B

    def G(j):
        return jt(h, [b for a in range(2 * j + 1) for b in block(a, Bp, Bm)] + [r * j + s],
                  [c for a in range(2 * j + 1) for c in block(a, Cp, Cm)] + [t])

    assert G(0) == A
    for a, x in enumerate(xs):
        for b, y in enumerate(ys):
            f = Rational(0) if x < y else G(x - y) / A
            rho = (-1) ** (x * n0) * (B * Cc) ** (-x)
            sig = (-1) ** (y * n0) * (B * Cc) ** y
            assert Z[a, b] == eta * rho * f * sig, (x, y)


# r = 4, v = 1: marked sets in [0, 1], private sets in {2, 3}
run(4, 1, [1], [3], [0], [2], 0, 1, 2, ([0, 1, 2], [0, 1, 2]))
run(4, 1, [1], [3, 2], [0], [2, 1 + 2], 0, 1, 2, ([0, 2], [0, 1]))
run(5, 2, [2, 1], [4], [0, 1], [3], 0, 2, 3, ([1, 3], [0, 2, 3]))
run(5, 2, [2], [4, 3], [1], [3, 4], 0, 0, 2, ([0, 1, 2], [0, 1, 2]))
print("ALL PASS")
