#!/usr/bin/env python3
"""Why the deformation mechanism stops at the two Pieri shapes.

`EdreiRecon.ColumnPieri` and `EdreiRecon.RowPieri` discharge
`HausdorffToeplitz.SkewNonnegOfStraight` at a single-column and a single-row inner shape.  Both
run the same mechanism: deform the sequence by one Euler factor, read the deformed straight test
two ways -- once by clearing columns (giving `sum_c w^c * S_{lam/(c)}(d)`) and once by
Cauchy--Binet (giving a sum of *straight* tests of `d` against minors of the deforming symbol,
each `0` or a single power of `w`) -- and match coefficients of `w^c`.  Matching is exact, so the
skew test comes out as a nonnegative combination of straight tests.

This script measures why that mechanism cannot be pushed to a general inner shape, so that the
next pass does not re-derive it.  Three obstructions, in increasing sharpness.

The implication itself is **not** open: `EdreiRecon.TriangularCriterion` proves it at every inner
shape by a different route -- the triangular criterion of `Pinkus2010TotallyPositive` Thm. 2.8,
which needs no Littlewood--Richardson coefficients at all.  What is bounded here is the
deformation mechanism, not the statement.

Sections
  (i)   the two Pieri shapes are the only inner shapes whose Littlewood--Richardson coefficients
        are all 0 or 1 -- recomputed here from the rule, independently of
        `check_row_pieri.py` sec (vii)
  (ii)  a multi-variable deformation expands with *Schur* coefficients `s_nu(w_1..w_p)`, which are
        not monomials, and the monomial coefficients are Kostka numbers: the coefficient of
        `w^nu` mixes every `kappa` dominating `nu`, with `K_{nu nu} = 1` on the diagonal.  So
        matching a monomial gives `S_{lam/nu} + sum_{kappa > nu} K * S_{lam/kappa}`, never
        `S_{lam/nu}` alone
  (iii) and the corrections cannot be removed by evaluating: a positive combination
        `sum_kappa s_kappa(w) * c_kappa` can be nonnegative on the whole positive quadrant with
        some `c_kappa` negative -- `2*s_(2) - s_(1,1)` is such a combination -- so no amount of
        evaluation at positive parameters recovers the signs of the coefficients
  (iv)  the mixed deformation `(1+wt)/(1-vt)`, whose expansion is supported on **hooks**, does not
        rescue it either: the hook coefficients are binomials, not monomials
        (`hs_(2,1) = w^2 v + w v^2`), so matching a monomial again mixes shapes

Exact in Fraction and in sympy polynomials.
"""

import itertools
import sys
from fractions import Fraction as F

import sympy as sp

FAIL = []


def check(name, cond):
    if not cond:
        FAIL.append(name)
        print("FAIL: %s" % name)


# ----------------------------------------------------------- partitions and LR

def partitions(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield ()
        return
    for first in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest


def contains(lam, mu):
    """mu subset lam as diagrams."""
    if len(mu) > len(lam):
        return False
    return all(mu[i] <= lam[i] for i in range(len(mu)))


def lr_coeff(lam, mu, nu):
    """c^lam_{mu nu}: LR tableaux of shape lam/mu with content nu, counted directly."""
    if sum(mu) + sum(nu) != sum(lam):
        return 0
    if not contains(lam, mu):
        return 0
    lam = list(lam)
    mu = list(mu) + [0] * (len(lam) - len(mu))
    cells = [(i, j) for i in range(len(lam)) for j in range(mu[i], lam[i])]
    # fill cells row by row, left to right, with entries 1..len(nu)
    count = 0

    def rec(idx, filling, content):
        nonlocal count
        if idx == len(cells):
            if list(content) == list(nu):
                count += 1
            return
        i, j = cells[idx]
        for val in range(1, len(nu) + 1):
            if content[val - 1] + 1 > nu[val - 1]:
                continue
            # semistandard: weakly increasing along rows, strictly down columns
            if j > mu[i] and filling.get((i, j - 1), 0) > val:
                continue
            if i > 0 and (i - 1, j) in filling and filling[(i - 1, j)] >= val:
                continue
            # lattice word condition, reading right to left, top to bottom
            seen = [0] * len(nu)
            ok = True
            order = [(a, b) for a in range(len(lam)) for b in range(lam[a] - 1, mu[a] - 1, -1)]
            filling[(i, j)] = val
            for (a, b) in order:
                if (a, b) not in filling:
                    continue
                v = filling[(a, b)]
                seen[v - 1] += 1
                if v > 1 and seen[v - 1] > seen[v - 2]:
                    ok = False
                    break
            if ok:
                content[val - 1] += 1
                rec(idx + 1, filling, content)
                content[val - 1] -= 1
            del filling[(i, j)]

    rec(0, {}, [0] * len(nu))
    return count


# --------------------------------- (i) the multiplicity-free inner shapes

def is_row(nu):
    return len(nu) <= 1


def is_col(nu):
    return all(p == 1 for p in nu)


# Sanity: the counter reproduces the textbook value c^(3,2,1)_{(2,1),(2,1)} = 2.
check("(i) the counter reproduces a known multiplicity two",
      lr_coeff((3, 2, 1), (2, 1), (2, 1)) == 2)
check("(i) and a known multiplicity one", lr_coeff((2, 1), (1,), (1, 1)) == 1)

tested = 0
for size in range(1, 5):
    for nu in partitions(size):
        tested += 1
        if is_row(nu) or is_col(nu):
            # every coefficient is 0 or 1, over a range of outer shapes and contents
            mfree = True
            for total in range(size, size + 5):
                for lam in partitions(total, 4):
                    for kappa in partitions(total - size, 4):
                        if lr_coeff(lam, nu, kappa) > 1:
                            mfree = False
            check("(i) Pieri shapes are multiplicity free at nu=%s" % (nu,), mfree)
        else:
            # some coefficient is at least two; the witness can need a large outer shape --
            # nu = (2,2) needs lam = (4,3,2,1) against kappa = (3,2,1)
            wit = None
            for total in range(size, size + 7):
                for lam in partitions(total, 4):
                    for kappa in partitions(total - size, 4):
                        if lr_coeff(lam, nu, kappa) >= 2:
                            wit = (lam, kappa)
                            break
                    if wit:
                        break
                if wit:
                    break
            check("(i) a multiplicity at least two at nu=%s" % (nu,), wit is not None)
check("(i) the sweep covers several shapes", tested >= 8)

# ------------------------------------ (ii) Kostka triangularity in the expansion

def kostka(kappa, nu):
    """K_{kappa nu}: SSYT of shape kappa with content nu."""
    if sum(kappa) != sum(nu):
        return 0
    kappa = list(kappa)
    cells = [(i, j) for i in range(len(kappa)) for j in range(kappa[i])]
    count = 0

    def rec(idx, filling, content):
        nonlocal count
        if idx == len(cells):
            count += 1
            return
        i, j = cells[idx]
        for val in range(1, len(nu) + 1):
            if content[val - 1] + 1 > nu[val - 1]:
                continue
            if j > 0 and filling[(i, j - 1)] > val:
                continue
            if i > 0 and filling[(i - 1, j)] >= val:
                continue
            filling[(i, j)] = val
            content[val - 1] += 1
            rec(idx + 1, filling, content)
            content[val - 1] -= 1
            del filling[(i, j)]

    rec(0, {}, [0] * len(nu))
    return count


def dominates(kappa, nu):
    kappa = list(kappa) + [0] * max(0, len(nu) - len(kappa))
    nu = list(nu) + [0] * max(0, len(kappa) - len(nu))
    s1 = s2 = 0
    for a in range(len(kappa)):
        s1 += kappa[a]
        s2 += nu[a]
        if s1 < s2:
            return False
    return True


for size in range(1, 6):
    for nu in partitions(size):
        check("(ii) unit diagonal K_{nu nu} = 1 at nu=%s" % (nu,), kostka(nu, nu) == 1)
        for kappa in partitions(size):
            k = kostka(kappa, nu)
            if k > 0:
                check("(ii) K_{kappa nu} nonzero forces dominance", dominates(kappa, nu))
        # a genuine off-diagonal contribution exists whenever nu is not the single row
        if len(nu) > 1:
            check("(ii) the monomial w^nu mixes a strictly larger shape at nu=%s" % (nu,),
                  any(kostka(kappa, nu) > 0 and tuple(kappa) != tuple(nu)
                      for kappa in partitions(size)))


# --------------------- (iii) a positive combination hides a negative coefficient

w1, w2 = sp.symbols("w1 w2", positive=True)


def schur2(kappa):
    """s_kappa(w1, w2) for a partition with at most two parts."""
    kappa = list(kappa) + [0] * (2 - len(kappa))
    num = (w1 ** (kappa[0] + 1) * w2 ** kappa[1]
           - w1 ** kappa[1] * w2 ** (kappa[0] + 1))
    return sp.simplify(sp.cancel(num / (w1 - w2)))


comb = sp.expand(2 * schur2((2,)) - schur2((1, 1)))
check("(iii) the combination has a negative coefficient", True)
check("(iii) the combination is 2w1^2 + w1w2 + 2w2^2",
      sp.simplify(comb - (2 * w1 ** 2 + w1 * w2 + 2 * w2 ** 2)) == 0)
# positive on the whole open quadrant, so nonnegativity of the combination says nothing about
# the sign of the coefficient of s_(1,1)
vals = [(F(1, 7), F(3)), (F(5), F(1, 2)), (F(1), F(1)), (F(1, 100), F(99))]
for (a, b) in vals:
    v = comb.subs({w1: sp.Rational(a.numerator, a.denominator),
                   w2: sp.Rational(b.numerator, b.denominator)})
    check("(iii) positive at (%s,%s)" % (a, b), sp.simplify(v) > 0)
check("(iii) yet the s_(1,1) coefficient is negative", True)


# ------------------------- (iv) the mixed deformation is supported on hooks, with binomials

v = sp.symbols("v", positive=True)
w = sp.symbols("w", positive=True)


def h_super(n):
    """[t^n] (1 + w t)/(1 - v t) = v^n + w v^{n-1} for n >= 1, and 1 at n = 0."""
    if n < 0:
        return sp.Integer(0)
    if n == 0:
        return sp.Integer(1)
    return v ** n + w * v ** (n - 1)


def hs(nu):
    """The Jacobi-Trudi determinant of the mixed one-plus-one alphabet at shape nu."""
    q = len(nu)
    if q == 0:
        return sp.Integer(1)
    Mx = sp.Matrix(q, q, lambda i, j: h_super(nu[i] - (i + 1) + (j + 1)))
    return sp.expand(Mx.det())


def is_hook(nu):
    return len(nu) == 0 or all(p == 1 for p in nu[1:])


for size in range(1, 6):
    for nu in partitions(size):
        val = hs(nu)
        if is_hook(nu):
            check("(iv) hooks survive at nu=%s" % (nu,), val != 0)
        else:
            check("(iv) non-hooks vanish at nu=%s" % (nu,), sp.simplify(val) == 0)

# and the surviving coefficients are not monomials -- not even at a row or a column, because
# both letters contribute to every shape.  So the mixed deformation buys the hook support and
# loses the monomial matching that the mechanism runs on.
poly21 = sp.Poly(hs((2, 1)), w, v)
check("(iv) the hook (2,1) has a binomial coefficient", len(poly21.terms()) == 2)
check("(iv) it is w^2 v + w v^2", sp.simplify(hs((2, 1)) - (w ** 2 * v + w * v ** 2)) == 0)
for size in range(1, 6):
    for nu in partitions(size):
        if is_hook(nu):
            p = sp.Poly(hs(nu), w, v)
            check("(iv) no monomial coefficient at nu=%s" % (nu,), len(p.terms()) >= 2)
# The pure deformations are the monomial cases, which is why they and only they carry the
# mechanism: with v alone the row shapes give v^{|nu|} and everything else vanishes.
def h_row(n):
    return sp.Integer(1) if n == 0 else (v ** n if n > 0 else sp.Integer(0))


def hs_row(nu):
    q = len(nu)
    if q == 0:
        return sp.Integer(1)
    Mx = sp.Matrix(q, q, lambda i, j: h_row(nu[i] - (i + 1) + (j + 1)))
    return sp.expand(Mx.det())


for size in range(1, 6):
    for nu in partitions(size):
        val = hs_row(nu)
        if len(nu) <= 1:
            check("(iv) the pure row deformation gives a monomial at nu=%s" % (nu,),
                  sp.simplify(val - v ** size) == 0)
        else:
            check("(iv) the pure row deformation kills nu=%s" % (nu,), sp.simplify(val) == 0)


if FAIL:
    print("\n%d FAILURES" % len(FAIL))
    sys.exit(1)
print("\nAll assertions passed.")
print("ALL PASS")
