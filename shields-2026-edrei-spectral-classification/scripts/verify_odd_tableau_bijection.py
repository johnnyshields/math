"""Independent cross-check of the correspondence proved in
`EdreiClass/LGVOddTableau.lean` (`nonMeetingIsSkewSchurTranspose`,
`elemDet_two_column`).

Two checks, both independent of the Lean development:

  (1) `elemDet_two_column`: the 2x2 Jacobi--Trudi determinant over the odd
      alphabet on the column lam = (1,1) is a COMPLETE homogeneous polynomial,
      e_1^2 - e_2 e_0 = h_2.  A transposed-the-wrong-way correspondence would
      return e_2 here, so this pins the direction.

  (2) The bijection itself, cell by cell: for a non-meeting pair of odd paths,
      the word of path 0 is COLUMN 0 of lam'/nu' and the word of path 1 is
      COLUMN 1, and the resulting filling is exactly a semistandard tableau of
      lam'/nu'.  Checked as a bijection (both directions, weight-preserving) on
      several shape pairs, not merely as an equality of generating functions.
"""

import itertools

import sympy as sp


def part(lam, u):
    return lam[u] if u < len(lam) else 0


def conj(lam, width):
    return tuple(sum(1 for x in lam if x > j) for j in range(width))


def e_paths(a, s, e):
    """Odd profiles q_0..q_a: q_0 = s, q_a = e, monotone, unit steps."""
    out = []
    for steps in itertools.product([0, 1], repeat=a):
        q = [s]
        for st in steps:
            q.append(q[-1] + st)
        if q[-1] == e:
            out.append(tuple(q))
    return out


def e_meets(a, q, r):
    return any(q[i] == r[i] for i in range(a + 1))


def path_letter(a, s, q, j):
    return sum(1 for i in range(a) if q[i + 1] <= s + j)


def path_weight(q, a, alpha):
    w = sp.Integer(1)
    for i in range(a):
        w *= alpha[i] ** (q[i + 1] - q[i])
    return w


def skew_ssyt_transpose(lam, nu, a):
    """SSYT of lam'/nu' with entries < a, as dicts keyed by (j, i)."""
    cells = [(j, i) for i in range(2)
             for j in range(part(nu, i), part(lam, i))]
    cells.sort()
    out = []

    def ok(T, c, v):
        j, i = c
        if (j, i - 1) in T and T[(j, i - 1)] > v:   # row of lam' weakly increases
            return False
        if (j - 1, i) in T and T[(j - 1, i)] >= v:  # column of lam' strictly increases
            return False
        return True

    def rec(idx, T):
        if idx == len(cells):
            out.append(dict(T))
            return
        c = cells[idx]
        for v in range(a):
            if ok(T, c, v):
                T[c] = v
                rec(idx + 1, T)
                del T[c]

    rec(0, {})
    return out


def check1():
    """e_1^2 - e_2 e_0 = h_2 in a variables."""
    for a in range(1, 5):
        alpha = sp.symbols(f"a0:{a}", positive=True)
        e = [sp.Integer(1)] + [sp.Poly(sp.prod([1 + x * sp.Symbol("t") for x in alpha]),
                                       sp.Symbol("t")).all_coeffs()[::-1][k]
                               if k <= a else sp.Integer(0) for k in range(1, 3)]
        h2 = sum(alpha[i] * alpha[j] for i in range(a) for j in range(i, a))
        det = sp.expand(e[1] ** 2 - e[2] * e[0])
        assert sp.expand(det - h2) == 0, (a, det, h2)
    print("  (1) elemDet_two_column: e_1^2 - e_2 e_0 = h_2  ...  PASS (a = 1..4)")


def check2():
    """The correspondence, cell by cell and as a bijection."""
    npairs = 0
    nwitness = 0
    for a in range(1, 4):
        alpha = sp.symbols(f"a0:{a}", positive=True)
        for l0 in range(4):
            for l1 in range(l0 + 1):
                for n0 in range(l0 + 1):
                    for n1 in range(min(n0, l1) + 1):
                        lam, nu = (l0, l1), (n0, n1)
                        npairs += 1
                        pairs = [(q, r)
                                 for q in e_paths(a, n0 + 1, l0 + 1)
                                 for r in e_paths(a, n1, l1)
                                 if not e_meets(a, q, r)]
                        # forward: read the two words off as the two COLUMNS
                        built = []
                        for q, r in pairs:
                            T = {}
                            for j in range(n0, l0):
                                T[(j, 0)] = path_letter(a, n0 + 1, q, j - n0)
                            for j in range(n1, l1):
                                T[(j, 1)] = path_letter(a, n1, r, j - n1)
                            built.append(T)
                        tabs = skew_ssyt_transpose(lam, nu, a)
                        # every built filling is a genuine tableau of lam'/nu'
                        keyed = sorted(tuple(sorted(T.items())) for T in built)
                        target = sorted(tuple(sorted(T.items())) for T in tabs)
                        assert keyed == target, (a, lam, nu, keyed, target)
                        # injective, hence a bijection
                        assert len(set(keyed)) == len(keyed), (a, lam, nu)
                        # weight preserving
                        for (q, r), T in zip(pairs, built):
                            w = sp.expand(path_weight(q, a, alpha)
                                          * path_weight(r, a, alpha))
                            w2 = sp.expand(sp.prod([alpha[v] for v in T.values()]))
                            assert sp.expand(w - w2) == 0, (a, lam, nu, q, r)
                        if pairs:
                            nwitness += 1
    print(f"  (2) column-wise bijection onto SSYT(lam'/nu')  ...  PASS "
          f"({npairs} shape pairs, {nwitness} with a nonempty index set)")


def main():
    print("check_odd_tableau_bijection: EdreiClass/LGVOddTableau.lean")
    check1()
    check2()
    print("check_odd_tableau_bijection: PASS")


if __name__ == "__main__":
    main()
