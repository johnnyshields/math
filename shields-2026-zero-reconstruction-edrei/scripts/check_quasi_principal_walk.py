#!/usr/bin/env python3
"""The quasi-principal walk, and what separates it from the near-diagonal criterion.

Checks the constructions behind the `QuasiPrincipal` section of
`EdreiRecon.OscillationSpectrum`, which derives oscillation from positivity of the
quasi-principal minors alone.

Sections
  (i)   the one-index-per-run step preserves strict monotonicity, and each consecutive
        pair of index systems along the walk is quasi-principal: every coordinate moves
        by at most one, and the two systems interleave strictly
  (ii)  the walk terminates at its target, the truncated distance drops by at least one
        per step until it does, and the distance never exceeds n*n -- so a chain of
        length n*n + 1 always suffices, padded because the step fixes the target
  (iii) chainWitness has positive quasi-principal minors of every order, while its
        rows {0,1} against columns {1,2} give a vanishing minor: that pair is
        near-diagonal but not separated, so QuasiPrincipalPos is strictly weaker than
        NearDiagPos and the witness satisfies the first and not the second
  (iv)  the resulting chain is explicit: every consecutive submatrix determinant along
        the walk on chainWitness is positive
  (v)   the order-one case of the classical step: a totally nonnegative matrix whose
        sub- and super-diagonal entries are positive has a positive diagonal, and the
        2x2 principal minor on an adjacent pair is what forces it
  (vi)  general Sylvester's identity for bordered minors, which is what the classical
        step consumes at higher order: bordering an invertible leading block P of an
        (a+b)x(a+b) matrix one row and one column at a time gives a bxb matrix of
        minors whose determinant is det(P)^(b-1) times the determinant of the whole --
        the exponent checked against b, not assumed

Exact arithmetic throughout (fractions.Fraction); no floating point.
"""

import itertools
import sys
from fractions import Fraction as F

NMAX = 7

CHAIN_WITNESS = [
    [F(2), F(1), F(1)],
    [F(1), F(1), F(1)],
    [F(0), F(1), F(2)],
]


def det(rows):
    """Leibniz determinant of a small square matrix of Fractions."""
    m = len(rows)
    if m == 0:
        return F(1)
    total = F(0)
    for perm in itertools.permutations(range(m)):
        sign = 1
        seen = list(perm)
        for a in range(m):
            for b in range(a + 1, m):
                if seen[a] > seen[b]:
                    sign = -sign
        term = F(1)
        for a in range(m):
            term *= rows[a][perm[a]]
        total += sign * term
    return total


def minor(mat, rowsel, colsel):
    return det([[mat[i][j] for j in colsel] for i in rowsel])


def selections(r, n):
    return list(itertools.combinations(range(n), r))


def qp_step(K, J, n):
    """One stage of the walk: the last index of each positive run rises, the first
    index of each negative run falls, and everything else stays."""
    r = len(K)
    out = []
    for a in range(r):
        if K[a] < J[a] and not (a + 1 < r and K[a + 1] < J[a + 1]):
            out.append(K[a] + 1)
        elif J[a] < K[a] and not (a >= 1 and J[a - 1] < K[a - 1]):
            out.append(K[a] - 1)
        else:
            out.append(K[a])
    return tuple(out)


def strict_mono(K):
    return all(K[a] < K[a + 1] for a in range(len(K) - 1))


def near_diag(I, J):
    return all(abs(I[a] - J[a]) <= 1 for a in range(len(I)))


def separated(I, J):
    return all(max(I[a], J[a]) < min(I[a + 1], J[a + 1]) for a in range(len(I) - 1))


def quasi_principal(I, J):
    return near_diag(I, J) and separated(I, J)


def qp_dist(K, J):
    return sum(abs(K[a] - J[a]) for a in range(len(K)))


# ---------------------------------------------------------------- (i) and (ii)

def check_walk():
    tested = 0
    worst_steps = 0
    worst_dist = 0
    for n in range(1, NMAX + 1):
        bound = n * n + 1
        for r in range(0, n + 1):
            for I in selections(r, n):
                for J in selections(r, n):
                    K = I
                    worst_dist = max(worst_dist, qp_dist(I, J))
                    assert qp_dist(I, J) <= n * n, (n, I, J)
                    steps = None
                    for t in range(bound + 1):
                        if K == J:
                            if steps is None:
                                steps = t
                            # the step fixes its own target
                            assert qp_step(K, J, n) == J, (n, I, J, t)
                        nxt = qp_step(K, J, n)
                        assert strict_mono(nxt), ("monotone", n, I, J, t, K, nxt)
                        assert quasi_principal(K, nxt), ("quasi", n, I, J, t, K, nxt)
                        if K != J:
                            assert qp_dist(nxt, J) < qp_dist(K, J), \
                                ("distance", n, I, J, t, K, nxt)
                        K = nxt
                    assert steps is not None and steps <= bound, (n, I, J, steps)
                    worst_steps = max(worst_steps, steps)
                    tested += 1
    print(f"(i)-(ii)  {tested} index-system pairs, n <= {NMAX}: "
          f"walk stays strictly monotone and quasi-principal, "
          f"longest walk {worst_steps} steps, largest distance {worst_dist}")


# ------------------------------------------------------------------- (iii)

def check_chain_witness():
    n = 3
    positive = 0
    for r in range(1, n + 1):
        for I in selections(r, n):
            for J in selections(r, n):
                if quasi_principal(I, J):
                    d = minor(CHAIN_WITNESS, I, J)
                    assert d > 0, ("quasi-principal minor not positive", I, J, d)
                    positive += 1
    # every minor is nonnegative, so the witness is totally nonnegative
    for r in range(1, n + 1):
        for I in selections(r, n):
            for J in selections(r, n):
                assert minor(CHAIN_WITNESS, I, J) >= 0, (I, J)
    # the near-diagonal criterion fails, and it fails exactly on a pair that is
    # near-diagonal but not separated
    bad = [(I, J) for r in range(1, n + 1)
           for I in selections(r, n) for J in selections(r, n)
           if near_diag(I, J) and minor(CHAIN_WITNESS, I, J) <= 0]
    assert bad == [((0, 1), (1, 2))], bad
    I, J = bad[0]
    assert minor(CHAIN_WITNESS, I, J) == 0
    assert near_diag(I, J) and not separated(I, J)
    assert max(I[0], J[0]) == 1 and min(I[1], J[1]) == 1
    print(f"(iii)     chainWitness: {positive} quasi-principal minors, all positive; "
          f"totally nonnegative; the only failing near-diagonal pair is "
          f"rows {I} against columns {J}, where max{(I[0], J[0])} = 1 "
          f"is not below min{(I[1], J[1])} = 1")


# -------------------------------------------------------------------- (iv)

def check_explicit_chain():
    n = 3
    checked = 0
    for r in range(1, n + 1):
        for I in selections(r, n):
            for J in selections(r, n):
                K = I
                for _ in range(n * n + 1):
                    nxt = qp_step(K, J, n)
                    d = minor(CHAIN_WITNESS, K, nxt)
                    assert d > 0, ("chain determinant not positive", I, J, K, nxt, d)
                    K = nxt
                    checked += 1
                assert K == J
    print(f"(iv)      {checked} consecutive determinants along the walk on "
          f"chainWitness, all positive")


# --------------------------------------------------------------------- (v)

def check_order_one():
    """A totally nonnegative matrix with positive adjacent off-diagonal entries has a
    positive diagonal, and the 2x2 principal minor on an adjacent pair is the reason:
    a zero diagonal entry makes that minor equal -a_{i,i+1} a_{i+1,i} < 0."""
    n = 3
    # exhaustive over small nonnegative integer matrices: the implication holds
    values = [F(0), F(1), F(2)]
    tested = 0
    witnesses = 0
    for flat in itertools.product(values, repeat=n * n):
        mat = [list(flat[i * n:(i + 1) * n]) for i in range(n)]
        tn = all(minor(mat, I, J) >= 0
                 for r in range(1, n + 1)
                 for I in selections(r, n) for J in selections(r, n))
        if not tn:
            continue
        tested += 1
        offdiag = all(mat[i][i + 1] > 0 and mat[i + 1][i] > 0 for i in range(n - 1))
        if offdiag:
            witnesses += 1
            assert all(mat[i][i] > 0 for i in range(n)), mat
    assert witnesses > 0
    # and the 2x2 minor is what carries it: with a_{ii} = 0 the adjacent principal
    # minor is exactly minus the product of the two off-diagonal entries
    for a, b, c in itertools.product([F(1), F(3), F(7)], repeat=3):
        pair = [[F(0), a], [b, c]]
        assert det(pair) == -a * b < 0
    # at size one the diagonal entry IS the determinant, so nonsingularity does it
    assert det([[F(5)]]) == F(5)
    print(f"(v)       {tested} totally nonnegative 3x3 matrices over {{0,1,2}}, "
          f"{witnesses} with positive adjacent off-diagonals: every one has a "
          f"positive diagonal")


def check_sylvester():
    """Bordering an invertible leading block one row and one column at a time."""
    import random
    rng = random.Random(20260817)
    tested = 0
    for a in range(1, 4):
        for b in range(1, 4):
            n = a + b
            for _ in range(40):
                mat = [[F(rng.randint(-4, 4)) for _ in range(n)] for _ in range(n)]
                P = [row[:a] for row in mat[:a]]
                dP = det(P)
                if dP == 0:
                    continue
                D = [[minor(mat, list(range(a)) + [a + i], list(range(a)) + [a + k])
                      for k in range(b)] for i in range(b)]
                assert det(D) == dP ** (b - 1) * det(mat), (a, b, mat)
                # the exponent is b - 1 and nothing else
                if dP not in (F(1), F(-1)) and det(mat) != 0 and b >= 2:
                    assert det(D) != dP ** b * det(mat)
                tested += 1
    assert tested > 0
    print(f"(vi)      {tested} bordered-minor instances: "
          f"det D = det(P)^(b-1) det A exactly, and the exponent is not b")


def main():
    check_walk()
    check_chain_witness()
    check_explicit_chain()
    check_order_one()
    check_sylvester()
    print("ALL PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
