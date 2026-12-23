#!/usr/bin/env python3
r"""The sign-reversing involution for the MIXED crossing predicate.

Re-derives, independently of scripts/verify_appB_lgv_paths.py, the statements
EdreiClass/LGVMixed.lean is written against.  A mixed path runs `b` even
(east/north) levels and then `a` odd (north/north-east) levels, so its occupancy
at height `i` is the interval `[q i, q (i+1)]` when `i < b` and the single point
`q i` when `b <= i <= b + a`.  Height `b` belongs to the odd half.

  (1) MMeets = MixedMeets: the unified meet set over heights `0 .. b+a` is the
      Lean disjunction `Crosses b q r or EMeets a (shiftAt b q) (shiftAt b r)`.
  (2) mixedMeets_of_lt: transposed endpoints force a meet.  Checked over a box,
      and the two-sided step bound the proof rests on is checked separately.
  (3) The four-fold selection (least height, least path index, least abscissa on
      that path, least later partner) is preserved by the splice --
      `select_mLgvFam` -- and the splice is therefore an involution, at
      ARBITRARY endpoints, arbitrary `m`, with the even and the odd geometry
      both present.
  (4) The splice preserves the product of the mixed weights and reverses the
      sign, so the signed sum over families collapses to the non-intersecting
      ones -- `sum_mFamWeight_eq_sum_nonIntersecting`, arbitrary endpoints.
  (5) The determinant statement `mixedJacobiTrudiDet_eq_sum_nonIntersecting`
      at the Jacobi-Trudi endpoints, and that non-intersecting forces the
      identity assignment.
  (6) The residue `NonIntersectingIsSuperSkewSchur`: that the non-intersecting
      families carry superSkewSchur lam mu b a beta alpha.  Lean proves this at
      m <= 2 and carries it as a hypothesis beyond, so it is checked here at
      m = 3 as well -- a false hypothesis would discharge everything downstream.

Every weight is an exact sympy polynomial in the beta and alpha.
"""

import itertools

import sympy as sp

COUNTS = {}
FAILS = []


def check(name, cond, detail=""):
    COUNTS[name] = COUNTS.get(name, 0) + 1
    if not cond:
        FAILS.append(f"{name}: {detail}")


# --------------------------------------------------------------------------
# shapes
# --------------------------------------------------------------------------


def part(lam, u):
    return lam[u] if u < len(lam) else 0


def conj(lam, width):
    return tuple(sum(1 for x in lam if x > j) for j in range(width))


def contains(lam, mu):
    return all(part(mu, u) <= part(lam, u) for u in range(max(len(lam), len(mu))))


def partitions_upto(maxrows, maxpart):
    out = []

    def rec(prefix, cap):
        if len(prefix) == maxrows:
            out.append(tuple(prefix))
            return
        for v in range(cap, -1, -1):
            rec(prefix + [v], v)

    rec([], maxpart)
    return out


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
# the mixed path model
# --------------------------------------------------------------------------


def mixed_paths(b, a, s, e):
    """mixedPaths b a s e: profiles p[0..b+a], free steps below b, unit above."""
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


def mixed_weight(p, b, a, beta, alpha):
    w = sp.Integer(1)
    for i in range(b):
        w *= beta[i] ** (p[i + 1] - p[i])
    for i in range(a):
        w *= alpha[i] ** (p[b + i + 1] - p[b + i])
    return w


def occ(b, i, p):
    """MOcc b i q: the inclusive range of abscissae occupied at height i."""
    return (p[i], p[i + 1]) if i < b else (p[i], p[i])


def meets_at(b, i, q, r):
    """MMeetsAt b i q r."""
    lq, rq = occ(b, i, q)
    lr, rr = occ(b, i, r)
    return not (rq < lr or rr < lq)


def m_meets(b, a, q, r):
    """MMeets b a q r: some height 0 <= i <= b + a carries a shared point."""
    return any(meets_at(b, i, q, r) for i in range(b + a + 1))


def crosses(b, q, r):
    """Lean Crosses b q r."""
    return any(q[i] <= r[i + 1] and r[i] <= q[i + 1] for i in range(b))


def e_meets(a, q, r):
    """Lean EMeets a q r."""
    return any(q[i] == r[i] for i in range(a + 1))


def mixed_meets(b, a, q, r):
    """Lean MixedMeets b a q r."""
    return crosses(b, q, r) or e_meets(a, q[b:], r[b:])


def m_intersects(fam, b, a):
    m = len(fam)
    return any(m_meets(b, a, fam[u], fam[v])
               for u in range(m) for v in range(u + 1, m))


# --------------------------------------------------------------------------
# the four-fold selection and the splice
# --------------------------------------------------------------------------


def select(fam, b, a):
    """(famHeight, famIndex, famAbscissa, famPartner), or None."""
    m = len(fam)
    for i in range(b + a + 1):
        best = None
        for u in range(m):
            lu, ru = occ(b, i, fam[u])
            for v in range(u + 1, m):
                lv, rv = occ(b, i, fam[v])
                lo, hi = max(lu, lv), min(ru, rv)
                for x in range(lo, hi + 1):
                    key = (u, x, v)
                    if best is None or key < best:
                        best = key
        if best is not None:
            u, x, v = best
            return (i, u, x, v)
    return None


def splice(fam, i, u, v, b):
    """mFamSplice: even heights cut at i+1, odd heights cut at i."""
    cut = i + 1 if i < b else i
    pu, pv = list(fam[u]), list(fam[v])
    out = list(fam)
    out[u] = tuple(pu[:cut] + pv[cut:])
    out[v] = tuple(pv[:cut] + pu[cut:])
    return tuple(out)


def swap_family(tau, fam, b, a):
    sel = select(fam, b, a)
    if sel is None:
        return None
    i, u, x, v = sel
    tau2 = list(tau)
    tau2[u], tau2[v] = tau[v], tau[u]
    return tuple(tau2), splice(fam, i, u, v, b)


def perm_sign(sigma):
    n = len(sigma)
    s = 1
    for i in range(n):
        for j in range(i + 1, n):
            if sigma[i] > sigma[j]:
                s = -s
    return s


def fam_weight(fam, b, a, beta, alpha):
    w = sp.Integer(1)
    for p in fam:
        w *= mixed_weight(p, b, a, beta, alpha)
    return w


def enum_families(S, C, m, b, a, tau):
    per = [mixed_paths(b, a, S[v], C[tau[v]]) for v in range(m)]
    return itertools.product(*per)


# --------------------------------------------------------------------------
# (1) the two readings of the predicate agree
# --------------------------------------------------------------------------


def check1(b, a, box):
    for s1, s2, e1, e2 in itertools.product(range(box), repeat=4):
        for q in mixed_paths(b, a, s1, e1):
            for r in mixed_paths(b, a, s2, e2):
                check("(1) MMeets = MixedMeets",
                      m_meets(b, a, q, r) == mixed_meets(b, a, q, r),
                      f"b={b} a={a} q={q} r={r}")


# --------------------------------------------------------------------------
# (2) transposed endpoints force a meet
# --------------------------------------------------------------------------


def check2(b, a, box):
    for s1, s2, e1, e2 in itertools.product(range(box), repeat=4):
        if not (s2 < s1 and e1 < e2):
            continue
        for q in mixed_paths(b, a, s1, e1):
            for r in mixed_paths(b, a, s2, e2):
                check("(2) mixedMeets_of_lt", m_meets(b, a, q, r),
                      f"b={b} a={a} q={q} r={r}")


def check2_step(b, a, box):
    """The step the proof uses: above height b a sign change of q - r without a
    shared value is impossible, because both steps are units."""
    for s1, s2, e1, e2 in itertools.product(range(box), repeat=4):
        for q in mixed_paths(b, a, s1, e1):
            for r in mixed_paths(b, a, s2, e2):
                for i in range(b, b + a):
                    bad = q[i] > r[i] and q[i + 1] < r[i + 1]
                    check("(2) no odd-height sign flip without a meet", not bad,
                          f"i={i} q={q} r={r}")


# --------------------------------------------------------------------------
# (3) the selection is its own fixed point, so the splice is an involution
# --------------------------------------------------------------------------


def all_families(S, C, m, b, a):
    for tau in itertools.permutations(range(m)):
        for fam in enum_families(S, C, m, b, a, tau):
            yield tau, fam


def check3(S, C, m, b, a, label):
    n = inter = 0
    for tau, fam in all_families(S, C, m, b, a):
        n += 1
        if not m_intersects(fam, b, a):
            continue
        inter += 1
        sel = select(fam, b, a)
        img = swap_family(tau, fam, b, a)
        tau2, fam2 = img
        sel2 = select(fam2, b, a)
        check("(3) select_mLgvFam: the four selectors are fixed", sel2 == sel,
              f"{label} fam={fam} sel={sel} sel2={sel2}")
        back = swap_family(tau2, fam2, b, a)
        check("(3) mLgvFam_mLgvFam: involutive", back == (tau, fam),
              f"{label} fam={fam} -> {fam2} -> {back}")
        check("(3) the swap moves the family", (tau2, fam2) != (tau, fam),
              f"{label} fam={fam}")
        # below and at the selected height nothing moved
        i = sel[0]
        for w in range(m):
            for k in range(i + 1):
                check("(3) nothing moves at or below the selected height",
                      fam2[w][k] == fam[w][k], f"{label} w={w} k={k} fam={fam}")
    return n, inter


def check4(S, C, m, b, a, beta, alpha, label):
    """Weight preserved, sign reversed, and the resulting cancellation."""
    signed = sp.Integer(0)
    nonint = sp.Integer(0)
    for tau, fam in all_families(S, C, m, b, a):
        w = fam_weight(fam, b, a, beta, alpha)
        signed += perm_sign(tau) * w
        if not m_intersects(fam, b, a):
            nonint += perm_sign(tau) * w
            continue
        tau2, fam2 = swap_family(tau, fam, b, a)
        check("(4) prod_mixedWeight_mLgvFam: weight preserved",
              sp.expand(fam_weight(fam2, b, a, beta, alpha) - w) == 0,
              f"{label} fam={fam}")
        check("(4) the swap reverses the sign",
              perm_sign(tau2) == -perm_sign(tau), f"{label} fam={fam}")
        check("(4) the swap stays intersecting", m_intersects(fam2, b, a),
              f"{label} fam={fam}")
    check("(4) sum_mFamWeight_eq_sum_nonIntersecting",
          sp.expand(signed - nonint) == 0, f"{label}: {sp.expand(signed - nonint)}")


# --------------------------------------------------------------------------
# (5)(6) the determinant, and the two-row identity
# --------------------------------------------------------------------------


def sources_sinks(lam, mu, m):
    S = [part(mu, v) + (m - 1 - v) for v in range(m)]
    C = [part(lam, u) + (m - 1 - u) for u in range(m)]
    return S, C


def det_exact(M):
    n = len(M)
    tot = sp.Integer(0)
    for sigma in itertools.permutations(range(n)):
        term = sp.Integer(perm_sign(sigma))
        for u in range(n):
            term *= M[u][sigma[u]]
        tot += term
    return sp.expand(tot)


def jt_det(lam, mu, m, beta, alpha):
    S, C = sources_sinks(lam, mu, m)
    M = [[d_sym(C[u] - S[v], beta, alpha) if C[u] >= S[v] else sp.Integer(0)
          for v in range(m)] for u in range(m)]
    return det_exact(M)


def check56(m, b, a, beta, alpha, maxpart):
    for lam in partitions_upto(m, maxpart):
        for mu in partitions_upto(m, maxpart):
            if not contains(lam, mu):
                continue
            S, C = sources_sinks(lam, mu, m)
            lhs = jt_det(lam, mu, m, beta, alpha)
            # the non-intersecting families with the identity assignment
            rhs = sp.Integer(0)
            for fam in enum_families(S, C, m, b, a, tuple(range(m))):
                if not m_intersects(fam, b, a):
                    rhs += fam_weight(fam, b, a, beta, alpha)
            check("(5) mixedJacobiTrudiDet_eq_sum_nonIntersecting",
                  sp.expand(lhs - rhs) == 0, f"lam={lam} mu={mu}")
            # non-intersecting forces the identity assignment
            for tau in itertools.permutations(range(m)):
                if tau == tuple(range(m)):
                    continue
                for fam in enum_families(S, C, m, b, a, tau):
                    check("(5) non-intersecting forces the identity",
                          m_intersects(fam, b, a), f"lam={lam} mu={mu} tau={tau}")
            # (6) the residue NonIntersectingIsSuperSkewSchur: proved in Lean at
            # m <= 2, carried as a hypothesis beyond, so it must be true there too
            check("(6) NonIntersectingIsSuperSkewSchur",
                  sp.expand(rhs - super_skew_schur(lam, mu, m, beta, alpha)) == 0,
                  f"m={m} lam={lam} mu={mu}")


def main():
    b3 = sp.symbols("b0 b1 b2", positive=True)
    a3 = sp.symbols("a0 a1 a2", positive=True)

    print("verify_mixed_involution: EdreiClass/LGVMixed.lean against sympy")
    print()

    print("(1) the unified meet set is the Lean disjunction ...")
    for b, a in [(1, 1), (2, 1), (1, 2), (0, 2), (2, 0)]:
        check1(b, a, 4)

    print("(2) transposed endpoints force a meet ...")
    for b, a in [(1, 1), (2, 1), (1, 2), (0, 2), (2, 0)]:
        check2(b, a, 4)
        check2_step(b, a, 4)

    print("(3) the selection is fixed by the splice, at ARBITRARY endpoints ...")
    sweeps = [(2, 1, 1, 4), (2, 2, 1, 3), (2, 1, 2, 3), (3, 1, 1, 3), (3, 2, 1, 2),
              (3, 1, 2, 2), (4, 1, 1, 2)]
    tot = 0
    for m, b, a, box in sweeps:
        sub = 0
        nfam = 0
        for S in itertools.product(range(box), repeat=m):
            for C in itertools.product(range(box), repeat=m):
                n, inter = check3(list(S), list(C), m, b, a,
                                  f"S={list(S)} C={list(C)} b={b} a={a}")
                nfam += n
                sub += inter
        tot += sub
        print(f"      m={m} b={b} a={a} endpoints in [0,{box}): "
              f"{nfam} families, {sub} intersecting")
    print(f"      {tot} intersecting families exercised")

    print("(4) the swap is weight-preserving and sign-reversing ...")
    for m, b, a, box in [(2, 1, 1, 3), (3, 1, 1, 2), (2, 2, 1, 3), (2, 1, 2, 3),
                         (3, 1, 2, 2)]:
        beta = list(b3[:b])
        alpha = list(a3[:a])
        for S in itertools.product(range(box), repeat=m):
            for C in itertools.product(range(box), repeat=m):
                check4(list(S), list(C), m, b, a, beta, alpha,
                       f"S={list(S)} C={list(C)} b={b} a={a}")

    print("(5)(6) the determinant, and the two-row identity ...")
    check56(2, 1, 1, list(b3[:1]), list(a3[:1]), 3)
    check56(2, 2, 1, list(b3[:2]), list(a3[:1]), 2)
    check56(2, 1, 2, list(b3[:1]), list(a3[:2]), 2)
    check56(3, 1, 1, list(b3[:1]), list(a3[:1]), 2)
    check56(3, 1, 2, list(b3[:1]), list(a3[:2]), 1)

    print()
    print("assertions, by claim:")
    for name in sorted(COUNTS):
        print(f"  {COUNTS[name]:8d}  {name}")
    print(f"  {sum(COUNTS.values()):8d}  total")
    print()
    if FAILS:
        print(f"{len(FAILS)} FAILURES")
        for f in FAILS[:20]:
            print("  " + f)
        raise SystemExit(1)
    print("verify_mixed_involution: PASS")


if __name__ == "__main__":
    main()
