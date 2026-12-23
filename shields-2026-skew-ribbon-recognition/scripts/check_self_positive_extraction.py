r"""Exact readers for `rt:self-reader-correction` in `app:endpoints`.

Expand the finite scalar `rt:self-positive-scalar` over the actual coordinate
field, with q_{0,0}=p_{0,0} and q_{s,l}=Phi_0 phi_l.  Compare its coefficients
with independently grouped antidiagonals.  Exhaustive small reflected residue
sets cover the carry bounds and the no-reader cycle fold; legal marked diagrams
provide a separate geometry sample.  No cap/pole linear solver is used.
"""
import argparse
import itertools
from math import gcd

import sympy as sp

from check_two_copy_flags import betas, diagrams, marks, phases
from _gluing_common import rotated_mark


def readers(r, v, w, B, s):
    """Return the fixed-column reader and every admissible mixed column."""
    tau, t = 2 * v - w, (v - s) % r
    C = {(v - b) % r for b in B}
    free = set(range(r)) - B
    direct = (tau - t) % r in free
    mixed = [c for c in sorted(C - {t}) if (tau - c) % r in free]
    return direct, mixed


def finite_scalar(r, v, w, B, s, M, mutation=None):
    """Construct truncated P_n separately, then multiply Q(P_n+P_m-P)."""
    tau, t = 2 * v - w, (v - s) % r
    C0, B0 = {(v - b) % r for b in B} - {t}, B - {s}
    limit = 2 * M * r + max(tau, 0)
    p = {t: sp.Integer(1)}
    for c in C0:
        for level in range(limit // r + 1):
            p[c + level * r] = sp.Symbol(f"p_{c}_{level}")
    phi0 = sp.Symbol("Phi0")
    q = {}
    for degree in range(limit + 1):
        d, level = degree % r, degree // r
        if d in B0:
            continue
        if d == s and mutation != "returned":
            q[degree] = phi0 * (sp.Symbol(f"phi_{level}") if level else 1)
        elif degree == 0:
            q[degree] = p[0]
        else:
            q[degree] = sp.Symbol(f"q_{d}_{level}")
    trunc = {}
    for n in range(1, M + 1):
        cutoff = n * r + (0 if mutation == "truncation" else v)
        trunc[n] = {k: a for k, a in p.items() if k < cutoff}
    # The cap has only marked low columns; its coefficients are functions of
    # h_{<v}, represented by neutral symbols.  The selected p never occurs here.
    cap = {c: sp.Symbol(f"Z_{c}") for c in C0 if c < v} if s < v else {}
    F = 0
    ab = {}
    for i, j in itertools.product(range(M), repeat=2):
        n, m = M - i, M - j
        ab[i, j] = sp.Symbol(f"D_{i}_{j}")
        target = (n + m) * r + tau
        combination = {k: trunc[n].get(k, 0) + trunc[m].get(k, 0) - a
                       for k, a in p.items()}
        if mutation == "sign":
            combination = {k: -a for k, a in combination.items()}
        F += ab[i, j] * sum(a * q.get(target - k, 0)
                            for k, a in combination.items())
    for i in range(M):
        target = (M - i) * r + tau
        F -= sp.Symbol("cV") * sp.Symbol(f"U_{i}") * sum(
            z * q.get(target - c, 0) for c, z in cap.items())
    return sp.expand(F), p, q, ab


def check_polynomial(r, v, w, B, s, M, mutation=None):
    F, p, q, ab = finite_scalar(r, v, w, B, s, M, mutation)
    tau, t = 2 * v - w, (v - s) % r
    direct, mixed = readers(r, v, w, B, s)
    diagonals = [sum(ab[i, K - i] for i in range(M) if 0 <= K - i < M)
                 for K in range(2 * M - 1)]
    if direct:
        d = (tau - t) % r
        carry = (tau - t - d) // r
        for K, diagonal in enumerate(diagonals):
            level = 2 * M + carry - K
            variable = sp.Symbol(f"q_{d}_{level}")
            assert sp.expand(F).coeff(variable) == diagonal
    for c in mixed:
        d = (tau - c) % r
        carry, u = (tau - c - d) // r, int(c < v)
        variable = p[c + u * r]
        expected = sum(diagonal * sp.Symbol(f"q_{d}_{2*M+carry-u-K}")
                       for K, diagonal in enumerate(diagonals))
        assert sp.expand(F.coeff(variable) - expected) == 0
        # Reconstruct H=Q/P through degree v-1.  Its low coefficients, hence
        # every rational cap coefficient, really are fixed by this variation.
        h = []
        for degree in range(v):
            h.append((q.get(degree, 0) - sum(
                p.get(k, 0) * h[degree-k] for k in range(1, degree+1))) / p[0])
            assert variable not in h[-1].free_symbols
    # Returned coordinates belong to the coarse field, not a second family of
    # independent q's.  This checks the constructed scalar, not just eligibility.
    forbidden = {sp.Symbol(f"q_{s}_{level}") for level in range(2*M+1)}
    assert not (F.free_symbols & forbidden)
    assert not (set().union(*(value.free_symbols for value in q.values())) & forbidden)


def check_residues(r, v, w, B, s):
    assert 0 < v < w < r and v in B and 0 not in B and s in B
    tau, t = 2*v-w, (v-s) % r
    C = {(v-b) % r for b in B}
    assert v not in C and t in C
    direct, mixed = readers(r, v, w, B, s)
    signatures = set()
    for c in mixed:
        d, u = (tau-c) % r, int(c < v)
        e = (tau-c-d) // r
        assert e >= (-1 if u else -2)
        # The lowest level occurs at n=m=1, independently of M.
        assert 2+e-u >= 0
        if 2+e-u == 0:
            assert d > v
        assert u*r+c < r+v
        signatures.add((u, e, 2+e-u == 0))
    if not direct and not mixed:
        shift = v-w
        assert {(b+shift) % r for b in B} == B
        assert {(c-shift) % r for c in C} == C
        g = gcd(r, abs(shift))
        assert 2 <= g < r and v % g
        assert all((b in B) == (b % g in B) for b in range(r))
    return direct, mixed, signatures


def mutation_checks():
    """Each defect must be rejected by the same coefficient-comparison checks."""
    # The mixed c=0,u=1 slot sits exactly at r, so truncating at nr
    # instead of nr+v loses it when n=1.
    case = (5, 2, 4, {1, 2}, 1, 2)
    for mutation in ("sign", "truncation", "returned"):
        try:
            check_polynomial(*case, mutation=mutation)
        except AssertionError:
            continue
        raise AssertionError(f"undetected mutation: {mutation}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("cells", nargs="?", type=int, default=8)
    parser.add_argument("M", nargs="?", type=int, default=2)
    args = parser.parse_args()
    assert args.M >= 1
    representatives, signatures = {}, set()
    counts = {"direct": 0, "mixed": 0, "fold": 0, "legal": 0}
    for r in range(3, 9):
        for v in range(1, r-1):
            optional = sorted(set(range(1, r)) - {v})
            for mask in range(1 << len(optional)):
                B = {v} | {b for k, b in enumerate(optional) if mask >> k & 1}
                for s in sorted(B & set(range(1, v+1))):
                    for w in range(v+1, r):
                        direct, mixed, kinds = check_residues(r, v, w, B, s)
                        counts["direct" if direct else "mixed" if mixed else "fold"] += 1
                        signatures |= kinds
                        for key in kinds | {("direct", direct)}:
                            representatives.setdefault(key, (r, v, w, B, s))
    assert {e for _, e, _ in signatures} >= {-1, -2}
    assert {u for u, _, zero in signatures if zero} == {0, 1}
    assert all(counts[k] > 0 for k in ("direct", "mixed", "fold"))
    for case in representatives.values():
        for M in sorted({1, 2, args.M}):
            check_polynomial(*case, M)
    for J in diagrams(args.cells):
        for mu in marks(J):
            if mu.case != "a" or not mu.lower or rotated_mark(mu) != mu:
                continue
            r, v = mu.period, mu.width
            s, t = phases(mu)
            X, Y = betas(J)
            B = {b for b in X if 0 < b < r} | {s}
            C = {c for c in Y if 0 <= c < r} | {t}
            if not 0 < v < r:
                continue
            assert C == {(v-b) % r for b in B}
            for w in range(v+1, r):
                check_residues(r, v, w, B, s)
                counts["legal"] += 1
    if args.cells >= 8:
        assert counts["legal"] > 0
    mutation_checks()
    print("PASS exact mixed/direct readers, private level zero, residue folds:", counts)
    print("PASS sign, truncation, and returned-coordinate mutations")


if __name__ == "__main__":
    main()
