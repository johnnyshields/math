"""Interior components of composed marked diagrams have irreducible Schur functions.

A selected interior block of a profile is one whose Jacobi--Trudi determinant is divisible by the
selected prime \\(\\pi\\).  When the block is itself a connected skew diagram with irreducible Schur
function, divisibility by the irreducible \\(\\pi\\) forces the block function to equal \\(\\pi\\), so
every selected block is a complete placed copy of \\(\\pi\\).  The proof uses the irreducibility of
connected skew Schur functions in the ring of symmetric functions; this script is the instance
check of that input on the diagrams the argument reads.

For every connected inner shape \\(E\\) of at most `MAX_E` cells, every legal mark \\((E,W,v)\\) of
\\(E\\) (found by the literal I--IV search, all four attachment cases) and every connected outer
shape \\(D\\) of at most `MAX_D` cells, the script composes \\(D\\) with the mark, takes the edge
components of the diagonal interior, and for each component of between 2 and `MAX_C` cells
factors its Jacobi--Trudi polynomial in the algebraically independent elementary generators
\\(e_1, e_2, \\dots\\) of the ring of symmetric functions.  Each must be irreducible.  The ring
matters: a symmetric polynomial can split into non-symmetric factors in the variables
\\(x_1, \\dots, x_n\\) (for example \\(e_2 = x_1 x_2\\) in two variables), and the control below
shows the factorization test does detect a reducible element of the correct ring.

Paper section: `a25mixed:full-identities` (connected positive Schur functions are irreducible) and
`rs:two-window-cutoff` (the placed components behind the source start lists).  The scope is the
searched range only: this is evidence for the diagrams searched, and the irreducibility used in the
formalization is the general theorem for connected skew diagrams.  No Lean data is read.
"""
import sys
from collections import Counter
from functools import lru_cache

import sympy as sp

from check_slot_residual_cut import shapes, marks, compose, norm, shift

MAX_E = 8
MAX_D = 4
MAX_C = 12
E = sp.symbols('e1:20')


def transpose(S):
    return norm(frozenset((j, i) for i, j in S))


def dual_jt(S):
    """Signed permutation expansion of the dual Jacobi--Trudi determinant in the e_k."""
    T = transpose(S)
    rows = sorted({i for i, j in T})
    lam = [max(j for k, j in T if k == i) + 1 for i in rows]
    mu = [min(j for k, j in T if k == i) for i in rows]
    n = len(rows)

    @lru_cache(maxsize=None)
    def subdet(available):
        i = n - available.bit_count()
        if not available:
            return {(): 1}
        out = Counter()
        jj = 0
        for j in range(n):
            if not available >> j & 1:
                continue
            k = lam[i] - mu[j] - i + j
            sgn = -1 if jj % 2 else 1
            jj += 1
            if k < 0:
                continue
            for tail, value in subdet(available ^ (1 << j)).items():
                out[tuple(sorted(tail + (k,))) if k else tail] += sgn * value
        return {k: v for k, v in out.items() if v}
    return subdet((1 << n) - 1)


def poly(S):
    tot = 0
    for key, c in dual_jt(S).items():
        t = c
        for k in key:
            t *= E[k - 1]
        tot += t
    return sp.expand(tot)


def n_factors(S):
    _, fl = sp.factor_list(poly(S))
    return sum(m for _, m in fl)


def components(S):
    """Edge-connected components of the diagonal interior {x in S : x + (1,1) in S}."""
    inter = {x for x in S if (x[0] + 1, x[1] + 1) in S}
    seen = set()
    comps = []
    for x in sorted(inter):
        if x in seen:
            continue
        comp = {x}
        todo = [x]
        seen.add(x)
        for (i, j) in todo:
            for q in ((i - 1, j), (i + 1, j), (i, j - 1), (i, j + 1)):
                if q in inter and q not in seen:
                    seen.add(q)
                    comp.add(q)
                    todo.append(q)
        comps.append(norm(frozenset(comp)))
    return comps


def control():
    """The factorization test sees a reducible element of the ring of symmetric functions."""
    assert sum(m for _, m in sp.factor_list(E[0] * E[1])[1]) == 2
    assert sum(m for _, m in sp.factor_list(E[1])[1]) == 1


def main():
    control()
    seen = set()
    for n in range(2, MAX_E + 1):
        for inner in shapes(n):
            for m in marks(inner):
                for dn in range(1, MAX_D + 1):
                    for D in shapes(dn):
                        F = compose(D, m)
                        for C in components(F):
                            if not 2 <= len(C) <= MAX_C or C in seen:
                                continue
                            seen.add(C)
                            assert n_factors(C) == 1, ('reducible component', sorted(C))
    assert len(seen) >= 20, len(seen)
    print(f'{len(seen)} distinct interior components of composed marks, all irreducible '
          f'(E <= {MAX_E} cells, D <= {MAX_D} cells, components of 2..{MAX_C} cells)')
    print('PASS')


if __name__ == '__main__':
    main()
