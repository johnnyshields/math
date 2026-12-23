r"""Paper \S5 (`prop:degree-parity-new`) -- that its first conclusion needs \(n \ge k\).

The proposition assumes only \(\Delta_{n,k}>0\) and \(\Delta_{k,n}>0\) and concludes, among
other things, that \(\mathcal D_{n,k}\) is divisible by \(p^k\) and not by \(p^{k+1}\).  It
carries no range on \((n,k)\).  This script exhibits a symbol on which both hypotheses hold at
\(n<k\) and the divisibility conclusion fails, and then locates the boundary.

Everything the paper does with the proposition happens on the staircase domain \(n \ge k\), so
this is a missing hypothesis rather than a wrong theorem.  Three other statements of the same
fact already carry the range:

  * \eqref{eq:Pnk} in \S2 sets \(P_{n,k}=\mathcal D_{n,k}/p^k\) "for every \(n\ge k\)" and
    justifies exactness by "every entry of \eqref{eq:dualJT-main} has index at least
    \(n-k+1\ge1\)";
  * `check_pk_divisibility.py` sweeps `for k in range(1, n + 1)` in both of its routes;
  * `lean/EdreiClass/Parity.lean` threads `hkn : k <= n` through `staircaseReduced_eval_zero`,
    and `degree_parity_new_odd` carries it explicitly -- while `degree_parity_new_even`
    correctly does not, the even conclusion needing no range.

Exact rational arithmetic.
"""
from fractions import Fraction


def moments(alpha, beta, gamma, upto):
    """d_j for D(z) = e^{gamma z} prod (1 + alpha_i z) / prod (1 - beta_j z)."""
    d = [Fraction(0)] * (upto + 1)
    term = Fraction(1)
    for j in range(upto + 1):
        d[j] = term
        term = term * gamma / (j + 1)
    for a in alpha:
        d = [d[j] + (a * d[j - 1] if j else 0) for j in range(upto + 1)]
    for b in beta:
        out, acc = [Fraction(0)] * (upto + 1), Fraction(0)
        for j in range(upto + 1):
            acc = d[j] + b * acc
            out[j] = acc
        d = out
    return d


def det(mat):
    """Exact determinant by fraction-free Gaussian elimination."""
    m = [row[:] for row in mat]
    N = len(m)
    out = Fraction(1)
    for c in range(N):
        piv = next((r for r in range(c, N) if m[r][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            m[c], m[piv] = m[piv], m[c]
            out = -out
        out *= m[c][c]
        inv = 1 / m[c][c]
        m[c] = [x * inv for x in m[c]]
        for r in range(c + 1, N):
            if m[r][c] != 0:
                f = m[r][c]
                m[r] = [x - f * y for x, y in zip(m[r], m[c])]
    return out


def toeplitz(d, rows, shift):
    def e(i, j):
        idx = shift + j - i
        return d[idx] if 0 <= idx < len(d) else Fraction(0)
    return [[e(i, j) for j in range(rows)] for i in range(rows)]


def staircase_order(d, n, k):
    """The p-order of cD_{n,k}(p) = det[c_{k+j-i}(p)], c_0 = 1, c_m = p d_m for m >= 1.

    Each term of the Leibniz expansion contributes p^(number of nonzero-index entries), so
    the order is read off exactly by grouping terms by that count.  Returned as
    (order, leading coefficient); order is None when cD_{n,k} vanishes identically.
    """
    from itertools import permutations
    coeff = {}
    for sigma in permutations(range(n)):
        sign = 1
        seen, perm = [False] * n, list(sigma)
        for i in range(n):                      # permutation sign by cycle decomposition
            if seen[i]:
                continue
            j, ln = i, 0
            while not seen[j]:
                seen[j] = True
                j = perm[j]
                ln += 1
            if ln % 2 == 0:
                sign = -sign
        term, power, ok = Fraction(sign), 0, True
        for i in range(n):
            idx = k + sigma[i] - i
            if idx < 0:
                ok = False
                break
            if idx == 0:
                continue                        # c_0 = 1, contributes no p
            term *= d[idx]
            power += 1
        if ok and term != 0:
            coeff[power] = coeff.get(power, Fraction(0)) + term
    live = sorted(p for p, c in coeff.items() if c != 0)
    return (live[0], coeff[live[0]]) if live else (None, Fraction(0))


ALPHA = [Fraction(1, 2), Fraction(1, 5)]
BETA = [Fraction(1, 4), Fraction(1, 7), Fraction(1, 11)]
GAMMA = Fraction(1, 3)
d = moments(ALPHA, BETA, GAMMA, 30)

print("symbol: gamma=1/3, alpha={1/2,1/5}, beta={1/4,1/7,1/11}  (nonrational: gamma>0)")

print("\n(1) the counterexample at n=1, k=2")
n, k = 1, 2
D_nk = det(toeplitz(d, n, k))
D_kn = det(toeplitz(d, k, n))
order, lead = staircase_order(d, n, k)
print("    Delta_{1,2} = %s > 0 : %s" % (D_nk, D_nk > 0))
print("    Delta_{2,1} = %s > 0 : %s" % (D_kn, D_kn > 0))
print("    cD_{1,2}(p) = %s * p^%d" % (lead, order))
assert D_nk > 0 and D_kn > 0, "both hypotheses must hold"
assert order == 1 and order < k, (order, k)
print("    both hypotheses hold, yet the p-order is %d, not k = %d:" % (order, k))
print("    p^k does NOT divide cD_{n,k}, so the first conclusion fails as stated.")

print("\n(2) where the failure lives: sweep 1 <= n, k <= 6")
bad_below, bad_on = [], []
for n in range(1, 7):
    for k in range(1, 7):
        A, B = det(toeplitz(d, n, k)), det(toeplitz(d, k, n))
        if not (A > 0 and B > 0):
            continue
        order, _ = staircase_order(d, n, k)
        if order != k:
            (bad_on if n >= k else bad_below).append((n, k, order))
assert not bad_on, bad_on
assert bad_below, "expected failures below the staircase domain"
print("    on n >= k   : %d failures" % len(bad_on))
print("    on n <  k   : %d failures, e.g. (n,k,order) = %s"
      % (len(bad_below), bad_below[:4]))

print("\n(3) the even-k conclusion is unaffected: cD_{n,k}(p) > 0 on (0,1) for even k")
for n in range(1, 7):
    for k in range(2, 7, 2):
        A, B = det(toeplitz(d, n, k)), det(toeplitz(d, k, n))
        if not (A > 0 and B > 0):
            continue
        for num, den in [(1, 100), (1, 4), (1, 2), (3, 4), (99, 100)]:
            p = Fraction(num, den)
            cs = [[(Fraction(1) if k + j - i == 0 else
                    (p * d[k + j - i] if 0 <= k + j - i < len(d) else Fraction(0)))
                   for j in range(n)] for i in range(n)]
            assert det(cs) > 0, (n, k, p)
print("    checked at five interior parameters for every admissible (n,k) in the sweep")
print("    -- consistent with lean's degree_parity_new_even carrying no range hypothesis.")

print("\nALL PASS")
