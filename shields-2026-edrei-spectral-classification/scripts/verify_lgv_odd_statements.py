#!/usr/bin/env python3
r"""Checks the exact statements of EdreiClass/LGVOdd.lean against sympy.

Every check below is a Lean declaration read literally: the same endpoints, the
same non-intersection predicate, the same weight.  The point is to catch a
convention error (an off-by-one in a source, a transposed shape) before the Lean
statement is trusted, and in particular to test the two statements carried as
hypotheses rather than proved -- a false hypothesis would discharge everything
downstream.

  (A) ePaths_sum_eq_elemHom
  (B) mixedPaths_sum_eq_superHom
  (C) mixedPaths_fiber_eq_branching_term  (one-row splice, fiber by summand)
  (D) sum_nonMeeting_mixed_split          (the family splice at two paths)
  (E) NonMeetingIsSkewSchurTranspose      (HYPOTHESIS -- must be true)
  (F) NonCrossingIsSkewSchur              (HYPOTHESIS of EdreiClass.LGV)
  (G) sum_nonMeeting_mixed_eq_superSkewSchur (the assembled two-row statement)
"""

import itertools

import sympy as sp

FAILS = []
COUNTS = {}


def check(name, cond, detail=""):
    COUNTS[name] = COUNTS.get(name, 0) + 1
    if not cond:
        FAILS.append(f"{name}: {detail}")


def part(lam, u):
    return lam[u] if u < len(lam) else 0


def conj(lam, width):
    return tuple(sum(1 for x in lam if x > j) for j in range(width))


def contains(lam, mu):
    return all(part(mu, u) <= part(lam, u) for u in range(max(len(lam), len(mu))))


def skew_cells(lam, mu, m):
    return [(u, j) for u in range(m) for j in range(part(mu, u), part(lam, u))]


def skew_ssyt(lam, mu, m, n):
    cells = skew_cells(lam, mu, m)
    out = []

    def ok(T, c, v):
        u, j = c
        if (u, j - 1) in T and T[(u, j - 1)] > v:
            return False
        if (u - 1, j) in T and T[(u - 1, j)] >= v:
            return False
        return True

    def rec(idx, T):
        if idx == len(cells):
            out.append(dict(T))
            return
        c = cells[idx]
        for v in range(n):
            if ok(T, c, v):
                T[c] = v
                rec(idx + 1, T)
                del T[c]

    rec(0, {})
    return out


def skew_schur(lam, mu, m, x):
    tot = sp.Integer(0)
    for T in skew_ssyt(lam, mu, m, len(x)):
        term = sp.Integer(1)
        for v in T.values():
            term *= x[v]
        tot += term
    return sp.expand(tot)


def h_sym(p, beta):
    if p < 0:
        return sp.Integer(0)
    tot = sp.Integer(0)
    for c in itertools.combinations_with_replacement(range(len(beta)), p):
        term = sp.Integer(1)
        for i in c:
            term *= beta[i]
        tot += term
    return sp.expand(tot)


def e_sym(q, alpha):
    if q < 0 or q > len(alpha):
        return sp.Integer(0)
    tot = sp.Integer(0)
    for c in itertools.combinations(range(len(alpha)), q):
        term = sp.Integer(1)
        for i in c:
            term *= alpha[i]
        tot += term
    return sp.expand(tot)


def d_sym(m, beta, alpha):
    if m < 0:
        return sp.Integer(0)
    return sp.expand(sum(h_sym(p, beta) * e_sym(m - p, alpha) for p in range(m + 1)))


def super_skew_schur(lam, mu, m, beta, alpha):
    """superSkewSchur: eq:app-super-branching over mu <= nu <= lam."""
    width = max([part(lam, u) for u in range(m)] + [0])
    tot = sp.Integer(0)
    ranges = [range(part(mu, u), part(lam, u) + 1) for u in range(m)]
    for nu in itertools.product(*ranges):
        if any(nu[u] < nu[u + 1] for u in range(m - 1)):
            continue
        tot += skew_schur(nu, mu, m, beta) * skew_schur(
            conj(lam, width), conj(nu, width), width, alpha
        )
    return sp.expand(tot)


# --------------------------------------------------------------------------
# the three path models, as the Lean definitions state them
# --------------------------------------------------------------------------


def h_paths(b, s, e):
    """hPaths b s e: monotone profiles p[0..b], p[0] = s, p[b] = e."""
    if e < s:
        return []
    out = []

    def rec(i, p):
        if i == b:
            if p[-1] == e:
                out.append(tuple(p))
            return
        for x in range(p[-1], e + 1):
            p.append(x)
            rec(i + 1, p)
            p.pop()

    rec(0, [s])
    return out


def e_paths(a, s, e):
    """ePaths a s e: the same with unit steps."""
    if e < s:
        return []
    out = []

    def rec(i, p):
        if i == a:
            if p[-1] == e:
                out.append(tuple(p))
            return
        for c in (0, 1):
            if p[-1] + c <= e:
                p.append(p[-1] + c)
                rec(i + 1, p)
                p.pop()

    rec(0, [s])
    return out


def mixed_paths(b, a, s, e):
    """mixedPaths b a s e: free steps below height b, unit steps above."""
    if e < s:
        return []
    out = []

    def rec(i, p):
        if i == b + a:
            if p[-1] == e:
                out.append(tuple(p))
            return
        steps = range(0, e - p[-1] + 1) if i < b else (0, 1)
        for c in steps:
            if p[-1] + c <= e:
                p.append(p[-1] + c)
                rec(i + 1, p)
                p.pop()

    rec(0, [s])
    return out


def path_weight(p, n, x):
    """pathWeight n x q = prod_{i<n} x_i ^ (q(i+1) - q(i))."""
    w = sp.Integer(1)
    for i in range(n):
        w *= x[i] ** (p[i + 1] - p[i])
    return w


def mixed_weight(p, b, a, beta, alpha):
    """mixedWeight = pathWeight b beta q * pathWeight a alpha (shiftAt b q)."""
    w = sp.Integer(1)
    for i in range(b):
        w *= beta[i] ** (p[i + 1] - p[i])
    for i in range(a):
        w *= alpha[i] ** (p[b + i + 1] - p[b + i])
    return w


def crosses(b, q, r):
    """Crosses b q r: the intervals swept at some height i < b meet."""
    return any(q[i] <= r[i + 1] and r[i] <= q[i + 1] for i in range(b))


def e_meets(a, q, r):
    """EMeets a q r: the points occupied at some height i <= a coincide."""
    return any(q[i] == r[i] for i in range(a + 1))


def mixed_meets(b, a, q, r):
    """MixedMeets b a q r = Crosses b q r or EMeets a (shiftAt b q) (shiftAt b r)."""
    return crosses(b, q, r) or e_meets(a, q[b:], r[b:])


# --------------------------------------------------------------------------
# checks
# --------------------------------------------------------------------------


def checkA(alpha):
    """ePaths_sum_eq_elemHom."""
    a = len(alpha)
    for s in range(3):
        for m in range(a + 3):
            tot = sp.expand(sum(path_weight(p, a, alpha) for p in e_paths(a, s, s + m)))
            check("(A) ePaths_sum_eq_elemHom", sp.expand(tot - e_sym(m, alpha)) == 0,
                  f"a={a} s={s} m={m}: {tot} vs {e_sym(m, alpha)}")


def checkB(beta, alpha):
    """mixedPaths_sum_eq_superHom."""
    b, a = len(beta), len(alpha)
    for s in range(3):
        for m in range(5):
            tot = sp.expand(sum(mixed_weight(p, b, a, beta, alpha)
                                for p in mixed_paths(b, a, s, s + m)))
            check("(B) mixedPaths_sum_eq_superHom",
                  sp.expand(tot - d_sym(m, beta, alpha)) == 0,
                  f"b={b} a={a} s={s} m={m}")


def checkC(beta, alpha):
    """mixedPaths_fiber_eq_branching_term, and its sum over the fibers."""
    b, a = len(beta), len(alpha)
    width = 6
    for t in range(3):
        for l in range(t, t + 4):
            total = sp.Integer(0)
            for p in range(0, l - t + 1):
                fib = sp.expand(sum(mixed_weight(q, b, a, beta, alpha)
                                    for q in mixed_paths(b, a, t, l) if q[b] == t + p))
                lam, nu, mu = (l,), (t + p,), (t,)
                rhs = sp.expand(skew_schur(nu, mu, 1, beta)
                                * skew_schur(conj(lam, width), conj(nu, width), width, alpha))
                check("(C) fiber is the nu-summand", sp.expand(fib - rhs) == 0,
                      f"t={t} l={l} p={p}: {fib} vs {rhs}")
                total += fib
            check("(C) total is superSkewSchur of the row",
                  sp.expand(total - super_skew_schur((l,), (t,), 1, beta, alpha)) == 0,
                  f"t={t} l={l}")


def checkD(beta, alpha, box):
    """sum_nonMeeting_mixed_split: the family splice at two paths."""
    b, a = len(beta), len(alpha)
    for s1, s2, e1, e2 in itertools.product(range(box), repeat=4):
        for c1, c2 in itertools.product(range(box + 1), repeat=2):
            lhs = sp.Integer(0)
            for q in mixed_paths(b, a, s1, e1):
                for r in mixed_paths(b, a, s2, e2):
                    if q[b] == c1 and r[b] == c2 and not mixed_meets(b, a, q, r):
                        lhs += (mixed_weight(q, b, a, beta, alpha)
                                * mixed_weight(r, b, a, beta, alpha))
            even = sp.Integer(0)
            for q in h_paths(b, s1, c1):
                for r in h_paths(b, s2, c2):
                    if not crosses(b, q, r):
                        even += path_weight(q, b, beta) * path_weight(r, b, beta)
            odd = sp.Integer(0)
            for q in e_paths(a, c1, e1):
                for r in e_paths(a, c2, e2):
                    if not e_meets(a, q, r):
                        odd += path_weight(q, a, alpha) * path_weight(r, a, alpha)
            check("(D) sum_nonMeeting_mixed_split",
                  sp.expand(lhs - sp.expand(even * odd)) == 0,
                  f"s=({s1},{s2}) e=({e1},{e2}) c=({c1},{c2})")


def checkE(alpha, pairs):
    """NonMeetingIsSkewSchurTranspose -- carried as a hypothesis in Lean."""
    a = len(alpha)
    width = 8
    for lam, nu in pairs:
        lhs = sp.Integer(0)
        for q in e_paths(a, part(nu, 0) + 1, part(lam, 0) + 1):
            for r in e_paths(a, part(nu, 1), part(lam, 1)):
                if not e_meets(a, q, r):
                    lhs += path_weight(q, a, alpha) * path_weight(r, a, alpha)
        rhs = skew_schur(conj(lam, width), conj(nu, width), width, alpha)
        check("(E) NonMeetingIsSkewSchurTranspose", sp.expand(lhs - rhs) == 0,
              f"lam={lam} nu={nu}: {sp.expand(lhs)} vs {rhs}")


def checkF(beta, pairs):
    """NonCrossingIsSkewSchur -- carried as a hypothesis in EdreiClass.LGV."""
    b = len(beta)
    for lam, mu in pairs:
        lhs = sp.Integer(0)
        for q in h_paths(b, part(mu, 0) + 1, part(lam, 0) + 1):
            for r in h_paths(b, part(mu, 1), part(lam, 1)):
                if not crosses(b, q, r):
                    lhs += path_weight(q, b, beta) * path_weight(r, b, beta)
        rhs = skew_schur(lam, mu, 2, beta)
        check("(F) NonCrossingIsSkewSchur", sp.expand(lhs - rhs) == 0,
              f"lam={lam} mu={mu}: {sp.expand(lhs)} vs {rhs}")


def checkG(beta, alpha, pairs):
    """sum_nonMeeting_mixed_eq_superSkewSchur, the assembled two-row statement."""
    b, a = len(beta), len(alpha)
    for lam, mu in pairs:
        lhs = sp.Integer(0)
        for q in mixed_paths(b, a, part(mu, 0) + 1, part(lam, 0) + 1):
            for r in mixed_paths(b, a, part(mu, 1), part(lam, 1)):
                if not mixed_meets(b, a, q, r):
                    lhs += (mixed_weight(q, b, a, beta, alpha)
                            * mixed_weight(r, b, a, beta, alpha))
        rhs = super_skew_schur(lam, mu, 2, beta, alpha)
        check("(G) sum_nonMeeting_mixed_eq_superSkewSchur", sp.expand(lhs - rhs) == 0,
              f"lam={lam} mu={mu}: {sp.expand(lhs - rhs)}")


def two_row_pairs(maxpart):
    out = []
    for l0 in range(maxpart + 1):
        for l1 in range(l0 + 1):
            for m0 in range(l0 + 1):
                for m1 in range(min(m0, l1) + 1):
                    out.append(((l0, l1), (m0, m1)))
    return out


def main():
    b3 = sp.symbols("b0 b1 b2", positive=True)
    a3 = sp.symbols("a0 a1 a2", positive=True)

    print("verify_lgvodd_statements: EdreiClass/LGVOdd.lean against sympy")
    print()

    print("(A) the odd generating function ...")
    checkA(list(a3[:1]))
    checkA(list(a3[:2]))
    checkA(list(a3[:3]))

    print("(B) the mixed generating function ...")
    checkB(list(b3[:2]), list(a3[:2]))
    checkB(list(b3[:1]), list(a3[:3]))

    print("(C) the splice on a one-row skew shape ...")
    checkC(list(b3[:2]), list(a3[:2]))
    checkC(list(b3[:1]), list(a3[:2]))

    print("(D) the family splice at two paths ...")
    checkD(list(b3[:1]), list(a3[:2]), 3)
    checkD(list(b3[:2]), list(a3[:1]), 3)

    pairs = two_row_pairs(3)
    print(f"(E)(F)(G) the two hypotheses and the assembly, {len(pairs)} shape pairs ...")
    checkE(list(a3[:2]), [(lam, nu) for lam, nu in pairs])
    checkE(list(a3[:3]), [(lam, nu) for lam, nu in pairs])
    checkF(list(b3[:2]), pairs)
    checkF(list(b3[:3]), pairs)
    checkG(list(b3[:2]), list(a3[:2]), pairs)
    checkG(list(b3[:1]), list(a3[:2]), pairs)

    print()
    print("assertions, by claim:")
    for name in sorted(COUNTS):
        print(f"  {COUNTS[name]:7d}  {name}")
    print(f"  {sum(COUNTS.values()):7d}  total")
    print()
    if FAILS:
        print(f"{len(FAILS)} FAILURES")
        for f in FAILS[:20]:
            print("  " + f)
        raise SystemExit(1)
    print("verify_lgvodd_statements: PASS")


if __name__ == "__main__":
    main()
