r"""Paper section `app:first-column` (Recognition from the first columns).

Check `lem:rigidity` at the exceptional input and target.  Extract the
quadratic and cubic coefficients of `eq:prefix-test` by exact integer
convolution and compare them with the two coarse transition tables.
"""

from collections import Counter
from itertools import product

BITS = (0, 1)
STATES = tuple(product(BITS, repeat=3))


def monomials(bounds):
    slots = tuple(product(*(range(k + 1) for k in bounds)))
    splits = []
    for powers in slots:
        splits.append(
            tuple(
                (i, slots.index(tuple(p - q for p, q in zip(powers, ex))))
                for i, ex in enumerate(slots)
                if i and all(p >= q for p, q in zip(powers, ex))
            )
        )
    variables = tuple(sum(ex) == 1 for ex in slots)
    one = (1,) + (0,) * (len(slots) - 1)
    full = (1,) * len(slots)

    def solve(mask, rhs):
        out = []
        for bit, value, edges in zip(mask, rhs, splits):
            out.append(bit * (value + sum(out[j] for i, j in edges if variables[i])))
        return tuple(out)

    def div(num, den):
        assert den[0] == 1
        out = []
        for value, edges in zip(num, splits):
            out.append(value - sum(den[i] * out[j] for i, j in edges))
        return tuple(out)

    def add(a, b):
        return tuple(x + y for x, y in zip(a, b))

    def coeff(src, a, b, direct):
        u = solve(src, one)
        v = solve(a, u)
        if direct:
            num = solve(b, add(solve(full, u), v))
        else:
            num = add(solve(full, v), solve(b, v))
        return div(num, u)[-1]

    def diff(rows, a, b, active=False):
        p, q, w, z = rows
        left = coeff(q, a, b, True) - coeff(p, a, b, True)
        if active:
            return left
        return left - coeff(z, a, b, False) + coeff(w, a, b, False)

    def ratio(a, b):
        return div(solve(b, one), solve(a, one))

    return diff, ratio


def phi(a, b, s):
    u, v, p = s
    return v * (1 + b + p) - u * (a + p) + (a - b) * p - a


def active_phi(b, s):
    _, v, p = s
    return 2 * (v * (1 + b + p) - b * p)


def label(s, t):
    a, b, p = s
    c, d, q = t
    return (d * (1 + b) - a * (1 + c) + 2) * (1 + p) + (d - c + 1) * (1 + q * p)


def switch_quadratic():
    """Compare `eq:switch-quadratic` with the two independently marked generators."""
    diff, _ = monomials((1, 1))
    samples = [row for row in product(BITS, repeat=4) if row[1] - row[0] == row[3] - row[2]]
    correction_seen = False
    for a, b in product(BITS, repeat=2):
        allowed = []
        for (p, q, w, z), (u, v) in product(samples, product(BITS, repeat=2)):
            if p != q and v - u != b - a:
                continue
            f = v * (1 + u) - b * (1 + a)
            ell = u * (1 + v) - a * (1 + b)
            rho = (1 + b) * (v - b) - a * (u - a) + p * f - w * ell
            allowed.append((p, q, w, z, u, v, q - p, rho, (q - p) * (v - b), (q - p) * f))
        for triple in product(allowed, repeat=3):
            p, q, w, z, u, v, sign, rho, jump, e = zip(*triple)
            rows = [(1,) + r for r in (p, q, w, z)]
            raw = diff(rows, (a,) + u, (b,) + v)
            ordinary = sum(sign[i] * (rho[2] - rho[1 - i]) for i in (0, 1))
            ordinary -= (jump[0] + jump[1]) * (1 - v[2] + u[2])
            correction = sum((e[i] - e[2]) * (p[1 - i] - w[1 - i]) for i in (0, 1))
            assert raw == ordinary - correction
            correction_seen |= correction != 0
    assert correction_seen
    print('PASS polarized switch equation, including reflected-source discrepancies')


def quadratic():
    # Monomials 1, x, y, xy; x is the switched coarse variable.
    diff, _ = monomials((1, 1))
    count = 0
    for a, b, switch in product(BITS, repeat=3):
        for s, t in product(STATES, repeat=2):
            u, v, p = s
            c, d, q = t
            p0 = (1, switch, p, q)
            q0 = (1, 1 - switch, p, q)
            rows = (p0, q0, p0, q0)
            bmask = (b, b, v, d)
            delta = diff(rows, (a, a, u, c), bmask)
            assert delta == (1 - 2 * switch) * (phi(a, b, t) - phi(a, b, s))
            if (a, b) != (1, 0) and phi(a, b, t) == phi(a, b, s):
                assert v == d
            if a == 1:
                active = diff(rows, (1,) * 4, bmask, active=True)
                assert active == (1 - 2 * switch) * (active_phi(b, t) - active_phi(b, s))
                if active == 0:
                    assert v == d
            count += 1
    return count


def labels():
    groups = {}
    for s in STATES:
        groups.setdefault(phi(1, 0, s) + 2, []).append(s)
    assert set(groups) == {0, 1, 2, 4}
    exception = ((0, 0, 1), (1, 1, 1), (0, 1, 0))
    for k, group in sorted(groups.items()):
        print('D', k, 'states', group, 'L', [[label(s, t) for t in group] for s in group])
        if k in (0, 4):
            assert len({s[1] for s in group}) == 1
            continue
        changes = [
            triple
            for triple in product(group, repeat=3)
            if len(set(triple)) > 1 and label(*triple[:2]) == label(*triple[1:])
        ]
        assert changes == ([exception] if k == 2 else [])
        for x in group:
            assert label(x, exception[0]) != label(*exception[:2]) or k != 2
            assert label(exception[-1], x) != label(*exception[:2]) or k != 2
    return groups


def cubic(groups, same):
    # Slots are the coarse monomials (1,x,x^2) or (1,x_h,x_1,x_1 x_h),
    # followed by the same monomials times one noncoarse perturbation y.
    bounds = (1, 2) if same else (1, 1, 1)
    diff, _ = monomials(bounds)
    _, ratio = monomials(bounds[1:])
    n = 3 if same else 4
    count = Counter()
    for switch, start, p, q, w, z in product(BITS, repeat=6):
        if same and start:
            continue
        rows = tuple(
            (1, h) + (() if same else (start,)) + (last,)
            for h, last in zip((switch, 1 - switch, switch, 1 - switch), (p, q, w, z))
        )
        if ratio(*rows[:2]) != ratio(*rows[2:]):
            continue
        for k, group in groups.items():
            for sequence in product(group, repeat=n):
                u, v, sample = map(tuple, zip(*sequence))
                lifted = tuple(row + sample for row in rows)
                raw = diff(lifted, (1,) * n + u, (0,) * n + v)
                left = label(sequence[0], sequence[-2])
                right = label(sequence[1], sequence[-1])
                assert raw == (1 - 2 * switch) * (right - left), (rows, sequence, raw, left, right)
                count[k] += 1
    return count


if __name__ == '__main__':
    switch_quadratic()
    assert quadratic() == 512
    groups = labels()
    repeated, distinct = cubic(groups, True), cubic(groups, False)
    assert repeated == {1: 128, 2: 432, 4: 16, 0: 128}
    assert distinct == {1: 384, 2: 1944, 4: 24, 0: 384}
    print('PASS quadratic and cubic coefficients, repeated and distinct coarse variables')
    print('ALL PASS')
