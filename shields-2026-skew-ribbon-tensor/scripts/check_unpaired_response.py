r"""Paper section `sec:pinned` (The pinned multiplication tensor).

Test the two-arrow expansion of `lem:mixed` when only the grid inventory
is supplied.  Compare exact SymPy matrices with direct coarsening counts.
These examples violate the paired-count hypothesis of `lem:responses`.
"""
from collections import Counter
from math import factorial, prod

from sympy import eye, zeros

from check_pinned_matrix import boundary, multiplication, projection
from check_pinned_test import choices, inventory, profile, reverse


def count_matrix(n, d, triple, sign, counts):
    u, v, r = triple
    m = n // d
    J = zeros(m)
    for ell in range(m):
        for j in range(ell+1):
            gaps = tuple(sorted((u, v+d*j, n-r-d*ell)))
            factor = prod(factorial(k) for k in Counter(gaps).values())
            J[ell, j] = sign * factor * counts[gaps]
    return J


def check(d, active):
    m, n = 9, 9*d
    P, Q = {1, 3, 4, 7}, {2, 3, 5, 8}
    assert inventory(m, P) == inventory(m, Q) and reverse(m, P) != Q
    base = set(range(active, n, d)) | {4*d+2, 5*d-2}
    F, G = (base | {d*j for j in cuts} for cuts in (P, Q))
    G, _, gamma, _, varying = profile(n, F, G)
    assert len(gamma) == d and varying == {2, d-2}
    h = [1, 7, 13, 19, 23, 29, 31, 37, 41]
    H = multiplication(h)
    X = H.inv()[:, 0]
    R = boundary(G, d, h) * boundary(F, d, h).inv()
    delta = inventory(n, F)
    delta.subtract(inventory(n, G))
    counts = Counter()
    for parts, difference in delta.items():
        if difference:
            off = tuple(i for i in parts if i % d)
            counts[off] += (-1)**(len(parts)-1)*difference*prod(h[i//d] for i in parts if not i % d)
    assert any(len(gaps) == 2 and value for gaps, value in counts.items())
    (options,) = choices(gamma, varying)
    for triple in options:
        u, v, r = triple
        sign = gamma[v]
        a, b = F, reverse(n, G)
        if sign < 0:
            a, b = b, a
        U, V = boundary(a, d, h), boundary(b, d, h)
        assert R*V == boundary(reverse(n, a), d, h)
        P_u, P_r = (projection(a, d, i, U, H*U) for i in (u, r))
        B_u, B_r = (projection(b, d, i, V, H*V) for i in (u, r))
        T_u, T_r, bar_u, bar_r = (D*R - R*D for D in (P_u, P_r, B_u, B_r))
        assert T_r != bar_r
        # Differentiate the source product as well as the two quotients.
        I = eye(m)
        first = T_r*multiplication((I+P_u)*X) - (I-P_r)*multiplication(T_u*X)
        second = bar_r*multiplication(B_u*X) + B_r*multiplication(bar_u*X)
        product_term = multiplication((T_u-bar_u)*X)
        J = count_matrix(n, d, triple, sign, counts)
        assert J == -U*V*(first - second + product_term)*H.inv()
        assert J != zeros(m)
        if u in varying:
            assert product_term != zeros(m)
            assert J != -U*V*(first-second)*H.inv()
    return len(options)


if __name__ == '__main__':
    cases = sum(check(d, active) for d in (4, 5) for active in (1, d-1))
    assert cases == 6
    print(f'PASS {cases} mixed matrices with unequal first responses, both tilt signs')
    print('ALL PASS')
