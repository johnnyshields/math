r"""Paper section `app:first-column` (Recognition from the first columns).

Check both reductions of `eq:transfer-cubic` in `lem:six-slots`, including
`eq:last-edge`, by exact polynomial arithmetic in SymPy.

Use the original four solves, normalize each by its own prefix, and multiply
by the direct target prefix.  Each residual is a polynomial in formal mask
parameters.  Division by the listed relations checks membership by a zero
remainder; no root-finding or point evaluation is involved.
"""
from sympy import expand, reduced, symbols

# 1, x, Y, x^2, xY, x^2 Y
ONE = (1, 0, 0, 0, 0, 0)
FULL = (1,) * 6
PREV = ((), (0,), (0,), (1,), (1, 2), (3, 4))
# Positive first factor in a product, in marker order.
PAIRS = ((), ((1, 0),), ((2, 0),), ((1, 1), (3, 0)),
         ((1, 2), (2, 1), (4, 0)),
         ((1, 4), (2, 3), (3, 2), (4, 1), (5, 0)))


def solve(mask, src):
    out = []
    for i, incoming in enumerate(PREV):
        out.append(mask[i] * (src[i] + sum(out[j] for j in incoming)))
    return out


def divide(src, pref):
    out = []
    for i, pairs in enumerate(PAIRS):
        out.append(src[i] - sum(pref[u] * out[v] for u, v in pairs))
    return out


def plus(x, y):
    return [a + b for a, b in zip(x, y)]


def original(A, B, P, Q, Pb, Qb):
    U, V, Ub, Vb = (solve(M, ONE) for M in (P, Q, Pb, Qb))
    assert all(expand(x - y) == 0 for x, y in zip(divide(V, U), divide(Vb, Ub)))

    def phi(T):
        return divide(solve(B, plus(solve(FULL, T), solve(A, T))), T)

    def psi(T):
        S = solve(A, T)
        return divide(plus(solve(FULL, S), solve(B, S)), T)

    diff = [x - y - z + w for x, y, z, w in zip(phi(V), phi(U), psi(Vb), psi(Ub))]
    return expand(diff[5] + sum(V[i] * diff[j] for i, j in PAIRS[5]))


def certify(name, difference, relations, generators):
    poly = expand(difference)
    coefficients, remainder = reduced(poly, relations, *generators)
    assert remainder == 0, remainder
    assert expand(poly - sum(c * r for c, r in zip(coefficients, relations))) == 0
    print(name + ': zero residual modulo the stated relations')


def middle():
    a, b, d, f, h, k, e, p, r, t, g = symbols('a b d f h k e p r t g')
    # h = A_{j+s} - a, k = B_{j+s} - b, g = A_{2s} - a.
    A, B = (a, a, a + d, a + g, a + h, a + f), (b, b, b + d, b, b + k, b + f)
    P, Q = (1, 0, 1, r, p, 0), (1, 1, 0, t, p, 1)
    Pb, Qb = (1, 0, 1, r, p + e, 0), (1, 1, 0, t, p + e, 1)
    psi_k = (a + h) * (1 + b + k) - a * (1 + b)
    psi_last = (a + f) * (1 + b + f) - a * (1 + b)
    rho_k = (1 + b) * k - a * h + p * (k - h) - e * psi_k
    C = (1 + 2 * b) * k - a * h
    expected = (b + t) * f + (2 + b - t) * d - 2 * C + f - rho_k - e * psi_last
    certify('Middle discrepancy', original(A, B, P, Q, Pb, Qb) - expected,
            [a * g, t * g, (a - b) * d, (a - b) * f, d * (h - k), a**2 - a, b**2 - b],
            [a, h, g, b, d, f, k, t, e, p, r])


def negative():
    z, v, w, W, theta, p, q, r, t, n, m, i, g = symbols('z v w W theta p q r t n m i g')
    # i and g allow invisible changes of the A bits at j and 2s.
    A, B = (z, z, v + i, z + g, w, W - theta), (z, z, v, z, w, W)
    P, Q = (1, 0, p, r, 1, n), (1, 1, q, t, 0, m)
    u = q - p
    expected = (2 * (1 + z) * (W - w) + (t - p + (1 + w) * u + w - z) * (W - v)
                + theta * ((n + z) * (t - p) + z * (2 + v * u)))
    certify('Negative middle switch', original(A, B, P, Q, P, Q) - expected,
            [g * z, g * t, i * z, i * p, i * q, theta * (m - n), theta * (w - z), z**2 - z],
            [m, w, z, n, theta, v, W, p, q, g, i, t, r])


if __name__ == '__main__':
    middle()
    negative()
    print('ALL PASS')
