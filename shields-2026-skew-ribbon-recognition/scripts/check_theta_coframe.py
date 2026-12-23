r"""The first-order residual of an ordinary finer is the left coframe paired with the letters.

Paper section `sec:comparison` (Finite comparisons on actual composition charts), labels
ph:first-response, ph:P-borders; appendix `app:cofaces`, ph:coface-data.

With the finers, letters and notation of `check_row_record_coframe.py`, put
Theta_d(u) = H_{s-d}(u) - L(u) H_{B_0-d}(u), and let cf be the left coframe of J (the left null
vector of the proper Jacobi-Trudi matrix with cf_N = 1).  The check asserts, for every d > v,

    [u^1] Theta_d = (sum_{x in X} cf_x h_{x-d}) / cf_{r+s},

the form of the paper's F_{1,G_j} = P*'_{N_J+delta-j} with d = j - delta, and asserts the same
value as P*'_{N-d} with P*' = [H G*']_{<N} and G*' the right coframe of the half-turn J*
normalized at t* = v - s.  It also asserts [u^0] Theta_d = P*'_{v-d} for d >= 0, and that
[u^0] L_b = -cf_{r+b}/cf_{r+s} on the mark rows b <= v of B_0 and 0 on the private rows.
"""
import sympy as sp

import check_row_record_coframe as C

h = C.h


def records(r, v, s, t, X, Y):
    n = r + v
    b0 = [x for x in X if 0 < x < r]
    c0 = [y for y in Y if 0 <= y < r and y != t]
    k = len(b0)
    H = lambda d, m: h(m * r + d)
    d0 = sp.Matrix(k, k, lambda i, j: H(b0[i] - c0[j], 0))
    d1 = sp.Matrix(k, k, lambda i, j: H(b0[i] - c0[j], 1))
    di = d0.inv()
    hs0 = sp.Matrix([[H(s - c, 0) for c in c0]])
    hs1 = sp.Matrix([[H(s - c, 1) for c in c0]])
    l0 = hs0 * di
    l1 = hs1 * di - hs0 * di * d1 * di

    def theta(d):
        t0 = H(s - d, 0) - sum(l0[i] * H(b0[i] - d, 0) for i in range(k))
        t1 = H(s - d, 1) - sum(l0[i] * H(b0[i] - d, 1) + l1[i] * H(b0[i] - d, 0) for i in range(k))
        return t0, t1

    return b0, l0, theta


def main():
    checked = 0
    cases = 0
    zero_rows = 0
    for r, v, s, t, X, Y in C.instances():
        if C.row_record_vs_coframe(r, v, s, t, X, Y) is None:
            continue
        n = r + v
        rows = [x for x in X if x != n]
        cols = [y for y in Y if y != 0]
        left = sp.Matrix([[h(x - y) for x in rows] for y in cols]).solve(
            sp.Matrix([-h(n - y) for y in cols]))
        cf = dict(zip(rows, left))
        cf[n] = sp.Integer(1)
        gs = C.star_coframe(r, v, s, X, Y)
        if gs is None or cf[r + s] == 0:
            continue
        checked += 1
        pstar = lambda m: sum(g * h(m - y) for y, g in gs.items()) if 0 <= m < n else sp.Integer(0)
        b0, l0, theta = records(r, v, s, t, X, Y)
        for i, b in enumerate(b0):
            want = -cf[r + b] / cf[r + s] if b <= v else sp.Integer(0)
            assert sp.simplify(l0[i] - want) == 0, (r, v, s, t, X, Y, b)
            zero_rows += 1
        for d in range(v + 1, 2 * r + 2):
            t0, t1 = theta(d)
            cfsum = sum(cf[x] * h(x - d) for x in X) / cf[r + s]
            assert sp.simplify(t1 - cfsum) == 0, (r, v, s, t, X, Y, d)
            assert sp.simplify(t1 - pstar(n - d)) == 0, (r, v, s, t, X, Y, d)
            cases += 1
        for d in range(0, 2 * r + 2):
            t0, _ = theta(d)
            assert sp.simplify(t0 - pstar(v - d)) == 0, (r, v, s, t, X, Y, d)
    assert checked > 100 and cases > 500 and zero_rows > 200
    print(f"[u^1] Theta_d = (sum cf_x h_(x-d))/cf_(r+s) = P*'_(N-d) at {cases} (finer, d) pairs "
          f"over {checked} finers; order-zero record at {zero_rows} rows")


if __name__ == "__main__":
    main()
    print("PASS")
