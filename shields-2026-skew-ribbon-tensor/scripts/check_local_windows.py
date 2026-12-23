r"""Paper section `sec:local` (End blocks of one column).

Check the leading-diagonal mechanism in `thm:local` and `lem:rank-windows`.
Enumerate binary masks and single supported shifts.  These matrix tests
exercise the implication after triangular factorization; they do not assert
that every mask arises from a pair of equal ribbon Schur functions.
"""
from collections import Counter
from itertools import product

from sympy import Matrix, diag, eye, zeros

from check_pinned_compression import local_stencil


def mechanism():
    cases = Counter()
    for m in range(3, 10):
        for col in product((0, 1), repeat=m):
            positions = list(local_stencil(col))
            assert len(positions) <= 2*m-4 < m*(m-1)//2
            for k in range(1, m):
                differences = [b-a for a, b in zip(col, col[k:])]
                selected = {differences[j] for t, j in positions if t == k}
                if k < m-1:
                    assert selected == {min(differences), max(differences)}
                if len(selected) > 1:
                    cases['rejected'] += 1
                    continue
                assert len(set(differences)) == 1
                if not differences[0]:
                    cases['preserved'] += 1
                    continue
                s = m-k
                assert 2*s <= m and col[:s] == (col[0],)*s
                assert col[-s:] == (1-col[0],)*s
                cases['terminal' if s == 1 else 'positive'] += 1
    assert all(cases[k] for k in ('rejected', 'preserved', 'positive', 'terminal'))
    print('PASS binary overlaps and singleton last displacement:', dict(cases))


def triangular_example():
    # A positive rank with extra lower diagonals and a nonzero scalar defect
    # at the last displacement.  The sparse equalities need not test it.
    m, k = 7, 4
    shift = Matrix(m, m, lambda i, j: int(i == j+1))
    I = eye(m)
    col = (0, 0, 0, 1, 1, 1, 1)
    A = diag(*col)
    M = I + shift**k
    T = A*M - M*A
    D = M.inv()*T
    assert T.rank() == m-k and D**2 == T**2 == zeros(m)
    assert D*M == M*D
    for j in (0, 1, 2):
        projection = M**(-j)*A*M**j
        assert projection == A+j*D and projection**2 == projection
    Z = 2*I + shift
    Y = 2*shift**k + shift**(k+1) + shift**(m-1)
    outside = I + 3*shift
    J = -outside*(T*Z-Y)*(I-shift).inv()
    assert J[m-1, 0] != 0 and all(J[t+j, j] == 0 for t, j in local_stencil(col))
    earlier = J + outside*shift**(k-1)*(I-shift).inv()
    assert any(earlier[t+j, j] != 0 for t, j in local_stencil(col))
    print('PASS triangular factors and earlier-order negative control')


if __name__ == '__main__':
    mechanism()
    triangular_example()
    print('ALL PASS')
