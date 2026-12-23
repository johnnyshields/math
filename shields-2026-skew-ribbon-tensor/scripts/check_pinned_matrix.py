r"""Paper section `sec:local` (End blocks of one column).

Check `prop:pinned` by differentiating the signed inventory independently
of the projection formula.  Compare the two corrections in `eq:slice`
and the vanishing conditions in `eq:pinned` and `eq:division`.  Also check
the paired response in `lem:responses` and the mask in `lem:mask`, and
`prop:cutoff`, `lem:joins` in `sec:repetition` (Repetition of the cuts).
All matrix operations use exact SymPy arithmetic.
"""
from sympy import Matrix, diag, diff, expand, eye, prod, symbols, zeros

from check_pinned_test import choices, family, inventory, profile, reverse


def multiplication(y):
    m = len(y)
    return Matrix(m, m, lambda i, j: y[i-j] if i >= j else 0)


def boundary(cuts, d, h):
    # The coefficient of H U at a cut vanishes; U vanishes at noncuts.
    u = [1]
    for j in range(1, len(h)):
        u.append(-sum(h[j-i] * u[i] for i in range(j)) if d*j in cuts else 0)
    return multiplication(u)


def projection(cuts, d, i, U, V):
    m = U.rows
    A = diag(*(int(i + d*j in cuts) for j in range(m)))
    first = U.inv() * A
    N = first + V.inv() * (eye(m) - A)
    return (first * N.inv()).expand()


def check(n, F, G, u, v, expected_equal):
    G, p, gamma, columns, varying = profile(n, F, G)
    d = len(gamma)
    m, r = n // d, u + v
    assert any((u, v, r) in options for options in choices(gamma, varying))
    left, right = inventory(n, F), inventory(n, G)
    delta = {k: left[k] - right[k] for k in left.keys() | right.keys() if left[k] != right[k]}
    # The local operator theorem, unlike recognition, assumes paired counts.
    for parts in delta:
        off = [i % d for i in parts if i % d]
        assert off and not (len(off) == 2 and all(i in varying for i in off))
    selected = family(d, m, u, v, r)
    agree = not any(tuple(i for i in k if i % d) in selected for k in delta)
    assert agree == expected_equal

    # Differentiate before specializing, including repeated generators.
    gen = symbols(f'h0:{n+1}')
    sign = gamma[v]
    signed = sign * sum((-1)**(len(k)-1) * value * prod(gen[i] for i in k)
                        for k, value in delta.items())
    off_grid = {gen[i]: 0 for i in range(1, n+1) if i % d}
    J = Matrix(m, m, lambda ell, j: diff(signed, gen[n-r-d*ell], gen[u], gen[v+d*j]).xreplace(off_grid))
    assert (J == zeros(m)) == agree

    source, target, opposite = F, G, reverse(n, G)
    if sign < 0:
        source, target, opposite = opposite, reverse(n, F), F
    grid = [1] + [gen[d*i] for i in range(1, m)]
    # The small cases retain all indeterminates.  The larger equal pair
    # exercises periodic columns at an exact specialization.
    h = grid if m == 3 else [1] + [2*i+1 for i in range(1, m)]
    H = multiplication(h)
    U, bar = (boundary(C, d, h) for C in (source, opposite))
    R = (boundary(target, d, h) * U.inv()).expand()
    assert (R * bar - boundary(reverse(n, source), d, h)).expand() == zeros(m)
    I = eye(m)
    T, E, P, B = {}, {}, {}, {}
    for i in range(1, d):
        P[i] = projection(source, d, i, U, H*U)
        B[i] = projection(opposite, d, i, bar, H*bar)
        E[i] = P[i] - B[i]
        T[i] = (P[i]*R - R*P[i]).expand()
        assert T[i] == (B[i]*R - R*B[i]).expand()
        if i not in varying:
            assert T[i] == zeros(m)
    assert P[v] == I and B[v] == zeros(m)
    X = H.inv()[:, 0]
    Z, Y = (I + E[u])*X, T[u]*X
    assert Z[0] == 1 + abs(gamma[u])
    MZ, MY = multiplication(Z), multiplication(Y)
    mixed = T[r]*MZ - (I - E[r])*MY
    first = T[r]*multiplication(P[u]*X) - (I-P[r])*MY
    second = -T[r]*multiplication((I-B[u])*X) + B[r]*MY
    assert (first - second - mixed).expand() == zeros(m)
    assert (J + U*bar*mixed*multiplication(X)).expand() == zeros(m)
    division = (T[r] - (I-E[r])*MY*MZ.inv()).expand()
    assert (division == zeros(m)) == agree
    if agree:
        D = R.inv()*T[r]
        assert (D*R - R*D).expand() == zeros(m)
        assert (R.inv()**2*P[r]*R**2 - P[r] - 2*D).expand() == zeros(m)
        assert (D**2).expand() == (T[r]**2).expand() == zeros(m)
    else:
        assert (J - U*bar*mixed*multiplication(X)).expand() != zeros(m)

    # The switch coefficient can be read one generator at a time: at
    # degree i the only contributing term with h_i nonzero alone is linear.
    switches = {i for i in range(1, m) if (d*i in F) != (d*i in G)}
    assert switches and 3*(p//d) <= m
    for i in range(1, m):
        unit = [int(j in (0, i)) for j in range(m)]
        ratio = boundary(G, d, unit) * boundary(F, d, unit).inv()
        assert ratio[i, 0] == int(d*i in F) - int(d*i in G)
        assert (ratio[i, 0] != 0) == (i in switches)
    if not delta:
        L = next(k for k in range(1, m+1) if all(c[k:]+c[:k] == c for c in columns.values()))
        assert (p//d) % L == 0
        for k in range(1, m):
            if k <= m-L and k % L:
                assert R[k, 0] == 0
            series = U if d*k not in target else H*U
            assert expand(R[k, 0] + series[k, 0] + sum(R[i, 0]*series[k-i, 0] for i in range(1, k))) == 0


if __name__ == '__main__':
    for d, neutral, u in [(4, {6}, 1), (5, {2, 13}, 2), (6, {9}, 2)]:
        for active in (1, d-1):
            base = {active + j*d for j in range(3)} | neutral
            check(3*d, base | {d}, base | {2*d}, u, 1, False)
    base = {i + j for i in (3, 6, 7, 11) for j in (0, 12, 24)}
    check(36, base | {12}, base | {24}, 1, 1, True)
    print('PASS signed derivatives, both comparison orders, repeated lengths and unit division')
    print('PASS scalar responses, switch coefficients, cutoff and join recurrence')
    print('ALL PASS')
