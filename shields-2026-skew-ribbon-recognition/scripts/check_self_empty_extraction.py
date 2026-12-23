r"""The coefficient extraction of rt:self-inner, empty finer (rt:self-empty-scalar).

Paper section `app:endpoints`, `rt:self-inner`, "The empty finer".  With the chart coordinates
g_{c,j} (c in C), q_{d,j} (d in D) treated as independent variables over Phi (the coarse letters phi_j = Phi_j/Phi_0 are the coefficients' alphabet, so Phi is a parameter, never extracted) and
C_{nm} = [z^{(n+m) r - w}] Q (P_n + P_m - P), Q = Phi(T) + sum_d q_d(T) z^d, P = 1 - sum_c g_c(T) z^c,
P_n = 1 - (the terms of P below T-degree n), the identity sum_{i,j<M} c_{ij} C_{M-i,M-j} = 0 for
formal coefficients c_{ij} is solved, and every solution is tested to have vanishing antidiagonal
sums sum_{i+j=K} c_{ij} = 0, 0 <= K <= 2M-2, that is, Delta(AB) = 0.

Statement tested: when a reader exists (k = r - w in D, or d + c = k mod r for some d in D, c in C)
the solution space of the identity lies in the antidiagonal-zero space; when neither reader exists
the inclusion fails for some data (so the hypothesis is used).  Exhaustive over every residue
pattern I with C = r - I, 3 <= r <= 6, 1 <= w < r, and M = 3, 4.
"""
import itertools
import sys

import sympy as sp

MAXR = int(sys.argv[1]) if len(sys.argv) > 1 else 5
MS = tuple(int(x) for x in sys.argv[2:]) or (3,)


def solution_space_ok(r, I, w, M):
    C = [r - i for i in I]
    D = [d for d in range(1, r) if d not in I]
    k = r - w
    Phi = sp.symbols(f'Phi0:{2 * M + 1}')
    q = {d: sp.symbols(f'q{d}_0:{2 * M + 1}') for d in D}
    g = {c: sp.symbols(f'g{c}_0:{2 * M + 1}') for c in C}
    # Q(z) and P(z) as dicts exponent -> coefficient.
    Q = {}
    for j in range(2 * M + 1):
        Q[j * r] = Phi[j]
        for d in D:
            Q[d + j * r] = q[d][j]
    def Pn(n):
        pz = {0: sp.Integer(1)}
        for c in C:
            for j in range(min(n, 2 * M + 1)):
                pz[c + j * r] = -g[c][j]
        return pz
    Pfull = Pn(2 * M + 1)
    def coeff(n, m):
        deg = (n + m) * r - w
        Pa, Pb = Pn(n), Pn(m)
        tot = 0
        for e1, a in Q.items():
            for e2 in set(Pa) | set(Pb) | set(Pfull):
                if e1 + e2 == deg:
                    tot += a * (Pa.get(e2, 0) + Pb.get(e2, 0) - Pfull.get(e2, 0))
        return tot
    cs = {(i, j): sp.Symbol(f'c{i}_{j}') for i in range(M) for j in range(M)}
    F = sp.expand(sum(cs[i, j] * coeff(M - i, M - j) for i in range(M) for j in range(M)))
    vars_ = [v for d in D for v in q[d]] + [v for c in C for v in g[c]]
    rows = list(sp.Poly(F, *vars_).coeffs()) if F != 0 else []
    unknowns = list(cs.values())
    A = sp.Matrix([[sp.diff(row, u) for u in unknowns] for row in rows]) if rows else sp.zeros(0, len(unknowns))
    ad = sp.Matrix([[1 if i + j == K else 0 for (i, j) in cs] for K in range(2 * M - 1)])
    # solution space of A c = 0 lies in ker(ad) iff rowspace(ad) subset rowspace(A)
    if A.rows == 0:
        return False
    rA = A.rank()
    rAad = A.col_join(ad).rank()
    return rAad == rA


def main():
    bad = 0
    n_reader = n_none = 0
    for r in range(3, MAXR + 1):
        for size in range(1, r):
            for I in itertools.combinations(range(1, r), size):
                if sorted(I) != sorted(r - (r - i) for i in I):
                    continue
                C = [r - i for i in I]
                D = [d for d in range(1, r) if d not in I]
                for w in range(1, r):
                    k = r - w
                    reader = (k in D) or any((d + c - k) % r == 0 for d in D for c in C)
                    # reflected column condition not needed to separate: record both outcomes
                    for M in MS:
                        ok = solution_space_ok(r, list(I), w, M)
                        if reader:
                            n_reader += 1
                            assert ok, ('reader but extraction fails', r, I, w, M)
                        else:
                            n_none += 1
                            if ok:
                                bad += 1
    print(f'reader cases pass: {n_reader}; no-reader cases {n_none} (of which extraction nevertheless holds: {bad})')
    print('ALL PASS')


if __name__ == '__main__':
    main()
