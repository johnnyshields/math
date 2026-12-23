#!/usr/bin/env python3
"""The triangular criterion at an arbitrary column set, and the two hypotheses it discharges.

Checks the mathematics behind `lean/EdreiRecon/TriangularCriterion.lean`, which proves
`Pinkus2010TotallyPositive` Thm. 2.8 (the strict criterion) and `Fallat2011TotallyNonnegative`
Lem. 3.3.4 at a Toeplitz matrix (the nonnegative one), and with them discharges
`HausdorffToeplitz.SkewNonnegOfStraight` and `FiniteDepth.QuasiInitialCriterion` -- the two faces
of the Littlewood--Richardson input.

Sections
  (i)   the three-term minor identity, in the exact form the Lean proof uses: rows `I`, columns
        `J` one longer, the first row dropped in the small minors and an interior column dropped
        in the target
  (ii)  the block-triangular step: bordering both index sets with `0, …, i-1` factors an
        initial-block minor as the leading principal minor times the consecutive-column one
  (iii) the bookkeeping of the dispersion induction, including the one term that is only
        nonnegative: inserting into a gap gives `gamma_0 = C_0`, `gamma_last = C_last`, both
        end-deletions have smaller dispersion, `gamma_b <= S_b` and `gamma_{b+1} <= S_{b+1}` hold,
        and `gamma_{b+1} <= S_b` genuinely fails
  (iv)  the exponential rectangle in closed form,
        `det[g^{i+b-a}/(i+b-a)!] = g^{ik} * prod_{a<b<k}(b-a) / prod_{a<k}(i+a)!`, exactly
  (v)   the perturbation: convolving with the exponential makes every straight test strictly
        positive, with the Cauchy-Binet summand at the initial selection as the witness
  (vi)  the conclusion itself, which is Littlewood-Richardson positivity in inequality form:
        over random Toeplitz sequences with every straight test nonnegative, every skew test is
        nonnegative -- and the strict version fails without the perturbation, the identity
        dividing by a minor that can vanish

Exact in Fraction throughout.
"""

import itertools
import random
import sys
from fractions import Fraction as F
from math import factorial

FAIL = []


def check(name, cond):
    if not cond:
        FAIL.append(name)
        print("FAIL: %s" % name)


def det(M):
    n = len(M)
    if n == 0:
        return F(1)
    m = [row[:] for row in M]
    sign = F(1)
    d = F(1)
    for c in range(n):
        piv = None
        for r in range(c, n):
            if m[r][c] != 0:
                piv = r
                break
        if piv is None:
            return F(0)
        if piv != c:
            m[c], m[piv] = m[piv], m[c]
            sign = -sign
        d *= m[c][c]
        for r in range(c + 1, n):
            f = m[r][c] / m[c][c]
            for cc in range(c, n):
                m[r][cc] -= f * m[c][cc]
    return sign * d


def mnr(A, R, C):
    return det([[A[i][j] for j in C] for i in R])


# --------------------------------------------- (i) the three-term identity

random.seed(5)
tested = 0
for trial in range(3000):
    N = 7
    r = random.randint(2, 4)
    A = [[F(random.randint(-4, 6)) for _ in range(N)] for _ in range(N)]
    I = sorted(random.sample(range(N), r))
    J = sorted(random.sample(range(N), r + 1))
    for l in range(1, r):
        Jl = [J[t] for t in range(r + 1) if t != l]
        lhs = mnr(A, I, Jl) * mnr(A, I[1:], J[1:r])
        rhs = (mnr(A, I, J[1:]) * mnr(A, I[1:], [J[t] for t in range(r) if t != l])
               + mnr(A, I, J[:r]) * mnr(A, I[1:], [J[t] for t in range(1, r + 1) if t != l]))
        tested += 1
        check("(i) three-term identity", lhs == rhs)
check("(i) the identity sweep is large", tested > 5000)


# ------------------------------------- (ii) the block-triangular step

def toep(a, N):
    return [[a[i - j] if j <= i else F(0) for j in range(N)] for i in range(N)]


for trial in range(2000):
    N = 6
    a = [F(1)] + [F(random.randint(0, 4)) for _ in range(N)]
    A = toep(a, N)
    k = random.randint(1, 3)
    i = random.randint(0, N - k)
    S = sorted(random.sample(range(N), k))
    if not all(S[m] >= i + m for m in range(k)):
        continue
    lead = list(range(i))
    bordered = lead + S
    if len(set(bordered)) != len(bordered):
        continue
    bordered = sorted(bordered)
    lhs = mnr(A, bordered, list(range(i + k)))
    rhs = mnr(A, lead, lead) * mnr(A, S, list(range(i, i + k)))
    check("(ii) the bordered minor factors", lhs == rhs)


# ------------------------------ (iii) the dispersion induction's bookkeeping

def spread(C):
    return C[-1] - C[0] if C else 0


nonneg_only_seen = 0
for trial in range(4000):
    N = 9
    k = random.randint(2, 4)
    C = sorted(random.sample(range(N), k))
    S = sorted(random.sample(range(N), k))
    if not all(C[m] <= S[m] for m in range(k)):
        continue
    gaps = [j for j in range(k - 1) if C[j] + 1 < C[j + 1]]
    if not gaps:
        continue
    j = gaps[0]
    g = sorted(C + [C[j] + 1])
    l = g.index(C[j] + 1)
    check("(iii) the insertion recovers C", [g[t] for t in range(k + 1) if t != l] == C)
    check("(iii) the first entry is unchanged", g[0] == C[0])
    check("(iii) the last entry is unchanged", g[-1] == C[-1])
    check("(iii) dropping the last end lowers the dispersion", spread(g[:k]) < spread(C))
    check("(iii) dropping the first end lowers the dispersion", spread(g[1:]) < spread(C))
    check("(iii) gamma is dominated where it must be", all(g[m] <= S[m] for m in range(k)))
    check("(iii) and one place further along",
          all(g[m + 1] <= S[m + 1] for m in range(k - 1)))
    if not all(g[m + 1] <= S[m] for m in range(k)):
        nonneg_only_seen += 1
check("(iii) the shifted domination genuinely fails somewhere", nonneg_only_seen > 0)


# ------------------------------------------- (iv) the exponential rectangle

def exp_seq(g, n):
    return [F(g) ** m / factorial(m) for m in range(n + 1)]


for g in (F(1), F(3, 2), F(1, 5)):
    for i in range(0, 5):
        for k in range(1, 5):
            e = exp_seq(g, i + k + 2)
            M = [[e[i + b - a] if i + b - a >= 0 else F(0) for b in range(k)] for a in range(k)]
            lhs = det(M)
            num = F(1)
            for a in range(k):
                for b in range(a + 1, k):
                    num *= (b - a)
            den = F(1)
            for a in range(k):
                den *= factorial(i + a)
            rhs = g ** (i * k) * num / den
            check("(iv) the exponential rectangle closed form", lhs == rhs)
            check("(iv) and it is positive", lhs > 0)


# ------------------------------------------------- (v) the perturbation

def conv(e, a, n):
    return [sum(e[m] * a[j - m] for m in range(j + 1)) for j in range(n + 1)]


def straight_nonneg(a, N):
    """every minor on an arbitrary row set against an initial column block"""
    A = toep(a, N)
    for r in range(1, N + 1):
        for S in itertools.combinations(range(N), r):
            if mnr(A, list(S), list(range(r))) < 0:
                return False
    return True


def root_seq(x, n):
    return [F(1), F(x)] + [F(0)] * (n - 1)


def geom_seq(y, n):
    return [F(y) ** m for m in range(n + 1)]


def conv_all(seqs, n):
    out = [F(1)] + [F(0)] * n
    for sq in seqs:
        out = conv(out, sq, n)
    return out


# Genuinely Polya-frequency sequences: products of root and geometric factors, whose Toeplitz
# minors are all nonnegative by Cauchy-Binet.
nchecked = 0
for trial in range(60):
    N = 5
    pieces = []
    for _ in range(random.randint(1, 3)):
        if random.random() < 0.5:
            pieces.append(root_seq(F(random.randint(0, 3), random.randint(1, 3)), 2 * N))
        else:
            pieces.append(geom_seq(F(1, random.randint(2, 4)), 2 * N))
    a = conv_all(pieces, 2 * N)
    check("(v) the constructed sequence is normalized", a[0] == 1)
    check("(v) and has nonnegative straight tests", straight_nonneg(a, N))
    nchecked += 1
    g = F(1, 3)
    e = exp_seq(g, 2 * N)
    b = conv(e, a, 2 * N)
    B = toep(b, N)
    A = toep(a, N)
    E = toep(e, N)
    for r in range(1, N + 1):
        for S in itertools.combinations(range(N), r):
            v = mnr(B, list(S), list(range(r)))
            check("(v) the convolution has strictly positive straight tests", v > 0)
            wit = mnr(E, list(S), list(range(r))) * mnr(A, list(range(r)), list(range(r)))
            check("(v) the initial summand is positive", wit > 0)
            terms = [mnr(E, list(S), list(K)) * mnr(A, list(K), list(range(r)))
                     for K in itertools.combinations(range(N), r)]
            check("(v) Cauchy-Binet", sum(terms) == v)
            check("(v) every summand is nonnegative", all(t >= 0 for t in terms))
check("(v) the sweep is nonempty", nchecked >= 60)


# ---------------------------------- (vi) the conclusion, and why strictness is needed

viol = 0
strict_viol = 0
nseq = 0
for trial in range(4000):
    N = 5
    a = [F(1)] + [F(random.randint(0, 4)) for _ in range(N)]
    if not straight_nonneg(a, N):
        continue
    nseq += 1
    A = toep(a, N)
    for r in range(1, N + 1):
        for S in itertools.combinations(range(N), r):
            for C in itertools.combinations(range(N), r):
                v = mnr(A, list(S), list(C))
                if v < 0:
                    viol += 1
                if all(C[m] <= S[m] for m in range(r)) and v == 0:
                    strict_viol += 1
check("(vi) the sweep is large", nseq > 100)
check("(vi) every skew test is nonnegative", viol == 0)
check("(vi) but not strictly positive, so the strict criterion needs the perturbation",
      strict_viol > 0)


if FAIL:
    print("\n%d FAILURES" % len(FAIL))
    sys.exit(1)
print("\nAll assertions passed.")
print("ALL PASS")
