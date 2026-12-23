#!/usr/bin/env python3
"""The Edrei direction of the Aissen-Schoenberg-Whitney-Edrei classification at degree two.

Checks the arithmetic behind `Shields.minorsNonneg_quadCoeff_iff`, which proves the
converse -- total nonnegativity forces the product form -- for the symbol
1 + p t + q t^2.

Sections
  (i)    the reciprocal sequence: (1 - p t + q t^2) * sum_k c_k t^k = 1 exactly, where
         c_0 = 1, c_1 = p, c_{k+2} = p c_{k+1} - q c_k
  (ii)   c_k is the minor of the Toeplitz matrix on rows 1..k against columns 0..k-1, so
         nonnegativity of c is a consequence of total nonnegativity and not an extra
         hypothesis
  (iii)  the Casoratian identity c_{k+1}^2 - c_{k+2} c_k = q^{k+1}
  (iv)   the equivalence itself: over a grid of (p, q) with p, q >= 0, every c_k >= 0
         holds exactly when p^2 >= 4q
  (v)    the quantitative step the Lean proof runs on: when p^2 < 4q the ratios
         u_k = c_{k+1}/c_k drop by at least delta/p per step, delta = q - p^2/4, so a
         negative c_k appears by step ceil(p^2/delta) + 1
  (vi)   total nonnegativity of the Toeplitz truncations agrees with p^2 >= 4q directly,
         computed from the minors rather than through the reciprocal
  (vii)  the degree-two hypothesis is load-bearing: at degree three the reciprocal
         coefficients can all be nonnegative with a non-real zero pair present

Exact arithmetic throughout (fractions.Fraction); no floating point.
"""

import itertools
import math
import sys
from fractions import Fraction as F

KMAX = 40


def cheb(p, q, kmax):
    """c_0 = 1, c_1 = p, c_{k+2} = p c_{k+1} - q c_k."""
    c = [F(1), F(p)]
    for _ in range(kmax):
        c.append(F(p) * c[-1] - F(q) * c[-2])
    return c


def toeplitz_minor(a, rows, cols):
    """Exact determinant of the minor of [a_{i-j}] on the given row and column sets."""
    n = len(rows)
    m = [[(F(a[r - c]) if 0 <= r - c < len(a) else F(0)) for c in cols] for r in rows]
    # fraction-free Gaussian elimination is unnecessary; Fraction pivoting is exact
    det = F(1)
    for i in range(n):
        piv = None
        for r in range(i, n):
            if m[r][i] != 0:
                piv = r
                break
        if piv is None:
            return F(0)
        if piv != i:
            m[i], m[piv] = m[piv], m[i]
            det = -det
        det *= m[i][i]
        inv = F(1) / m[i][i]
        for r in range(i + 1, n):
            f = m[r][i] * inv
            if f != 0:
                for cidx in range(i, n):
                    m[r][cidx] -= f * m[i][cidx]
    return det


def minors_nonneg(a, n, kmax=None):
    """True when every minor of the n x n truncation of [a_{i-j}] is nonnegative."""
    idx = range(n)
    for k in range(1, (kmax or n) + 1):
        for rows in itertools.combinations(idx, k):
            for cols in itertools.combinations(idx, k):
                if toeplitz_minor(a, rows, cols) < 0:
                    return False
    return True


GRID = [F(n, 4) for n in range(0, 21)]
FAILURES = []


def report(section, ok, detail=""):
    print(f"  {'PASS' if ok else 'FAIL'}  {section}{(' -- ' + detail) if detail else ''}")
    if not ok:
        FAILURES.append(section)


print("(i) the reciprocal sequence")
worst = None
for p, q in itertools.product(GRID, GRID):
    c = cheb(p, q, KMAX)
    # coefficient of t^m in (1 - p t + q t^2) * sum c_k t^k
    for m in range(2, KMAX):
        val = c[m] - p * c[m - 1] + q * c[m - 2]
        if val != 0:
            worst = (p, q, m, val)
    if c[1] - p * c[0] != 0:
        worst = (p, q, 1, c[1] - p * c[0])
report("(i) (1 - p t + q t^2) * sum c_k t^k = 1 on the grid", worst is None, str(worst or ""))

print("(ii) c_k is the (rows 1..k, cols 0..k-1) minor of the Toeplitz matrix")
bad = None
for p, q in itertools.product(GRID[:9], GRID[:9]):
    a = [F(1), F(p), F(q)]
    c = cheb(p, q, 9)
    for k in range(1, 8):
        d = toeplitz_minor(a, list(range(1, k + 1)), list(range(0, k)))
        if d != c[k]:
            bad = (p, q, k, d, c[k])
report("(ii) minor identity c_k = det[a_{1+i-j}]", bad is None, str(bad or ""))

print("(iii) the Casoratian identity")
bad = None
for p, q in itertools.product(GRID, GRID):
    c = cheb(p, q, KMAX)
    for k in range(0, KMAX - 1):
        if c[k + 1] ** 2 - c[k + 2] * c[k] != F(q) ** (k + 1):
            bad = (p, q, k)
report("(iii) c_{k+1}^2 - c_{k+2} c_k = q^{k+1}", bad is None, str(bad or ""))

print("(iv) the equivalence, through the reciprocal")
bad = None
for p, q in itertools.product(GRID, GRID):
    c = cheb(p, q, 400)
    all_nonneg = all(x >= 0 for x in c)
    disc = p * p >= 4 * q
    if all_nonneg != disc:
        bad = (p, q, all_nonneg, disc)
report("(iv) (forall k, c_k >= 0) <-> p^2 >= 4q on the grid", bad is None, str(bad or ""))

print("(v) the quantitative drop")
bad = None
checked = 0
for p, q in itertools.product(GRID, GRID):
    if p * p >= 4 * q or p == 0:
        continue
    delta = F(q) - F(p) ** 2 / 4
    assert delta > 0
    c = cheb(p, q, 4000)
    # u_k = c_{k+1}/c_k while the c stay positive; the bound predicts a sign change by
    # step ceil(p^2/delta) + 1
    bound = math.ceil(F(p) ** 2 / delta) + 1
    first_neg = next(k for k, x in enumerate(c) if x < 0)
    if first_neg > bound + 1:
        bad = (p, q, first_neg, bound)
    # and the drop itself, on the positive stretch
    for k in range(0, min(first_neg, 60) - 1):
        if c[k] <= 0 or c[k + 1] <= 0:
            break
        u_k = c[k + 1] / c[k]
        u_next = c[k + 2] / c[k + 1]
        if not (u_k - u_next >= delta / p):
            bad = ("drop", p, q, k)
    checked += 1
report(f"(v) u_k - u_{{k+1}} >= delta/p, sign change by ceil(p^2/delta)+1 "
       f"({checked} parameter pairs)", bad is None, str(bad or ""))

print("(vi) total nonnegativity of the truncations, computed directly")
bad = None
for p, q in itertools.product(GRID[:9], GRID[:9]):
    a = [F(1), F(p), F(q)]
    tn = minors_nonneg(a, 7)
    disc = p * p >= 4 * q
    if tn != disc:
        bad = (p, q, tn, disc)
report("(vi) minors of the 7x7 truncation nonneg <-> p^2 >= 4q", bad is None, str(bad or ""))

print("(vii) degree three is genuinely harder")
# 1 + t + t^2 + t^3 = (1+t)(1+t^2): a non-real zero pair, yet its reciprocal at -t,
# 1/(1 - t + t^2 - t^3) = 1/((1-t)(1-t^2))... has nonnegative coefficients.
a3 = [F(1), F(1), F(1), F(1)]
# reciprocal of 1 - t + t^2 - t^3
c3 = [F(1)]
for m in range(1, 200):
    s = F(0)
    for j in range(1, min(m, 3) + 1):
        s += (-1) ** j * a3[j] * c3[m - j]
    c3.append(-s)
recip_nonneg = all(x >= 0 for x in c3)
tn3 = minors_nonneg(a3, 6)
report("(vii) 1+t+t^2+t^3 has nonneg reciprocal coefficients but is not totally nonneg",
       recip_nonneg and not tn3, f"recip_nonneg={recip_nonneg} tn={tn3}")

print()
if FAILURES:
    print("FAILURES:", FAILURES)
    sys.exit(1)
print("ALL PASS")
