"""Last-column support and the strict cut of a weak board (rs:two-or-zero-starts, d < L paragraph).

Statement tested: let H be the lower Toeplitz matrix with generic letters h_0 = 1, h_1, h_2, ...
(entry (i, j) is h_{i-j} for i >= j), and let W = H[R, C] be a nonsingular square board on rows R
and columns C of {0, ..., w}.  If the column of W^{-1} for the input w vanishes at every output
b < s and is nonzero at the output s, then the board has a strict cut at s: the number of rows
below s equals the number of columns below s.  The paper reads this as: the terminal component
of the mate's board starts at the shared interval, so there is a genuine cut before it.

Second statement tested, under the same premise: the board has no strict cut at any c with
s < c <= w, that is, the number of rows below c differs from the number of columns below c.  The
paper reads this as: the nonzero corner makes the terminal component connected, a single block
between the cut at s and the end of the window.

Scope: every nonsingular board containing the row w, for w = 1, ..., 6, over the prime field
GF(10^9 + 7) with random letters; this is the scope of the check and of the implication.  It does
not prove the implication for all w, and it does not test the physical diagrams: the Lean tree
takes the placed terminal components as the named input of the case d < L.

Paper section: `rs:two-or-zero-starts`, the paragraph on the case m < L.
"""
import itertools
import random
import sys

P = 1000000007
W_MAX = 6


def inv_mod(a):
    return pow(a, P - 2, P)


def inverse(M):
    n = len(M)
    A = [row[:] + [1 if i == j else 0 for j in range(n)] for i, row in enumerate(M)]
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] % P), None)
        if piv is None:
            return None
        A[c], A[piv] = A[piv], A[c]
        iv = inv_mod(A[c][c])
        A[c] = [x * iv % P for x in A[c]]
        for r in range(n):
            if r != c and A[r][c]:
                f = A[r][c]
                A[r] = [(x - f * y) % P for x, y in zip(A[r], A[c])]
    return [row[n:] for row in A]


def check(w, rng):
    N = w + 1
    h = [1] + [rng.randrange(1, P) for _ in range(2 * N)]
    H = [[h[i - j] if i >= j else 0 for j in range(N)] for i in range(N)]
    hits = bad = boards = inner_bad = inner_tests = 0
    for k in range(1, N + 1):
        for R in itertools.combinations(range(N), k):
            if N - 1 not in R:
                continue
            for C in itertools.combinations(range(N), k):
                Wi = inverse([[H[r][c] for c in C] for r in R])
                if Wi is None:
                    continue
                boards += 1
                ri = R.index(N - 1)
                col = {C[i]: Wi[i][ri] for i in range(k)}
                for s in range(1, N):
                    if all(col.get(b, 0) == 0 for b in range(s)) and col.get(s, 0) != 0:
                        hits += 1
                        if sum(x < s for x in R) != sum(x < s for x in C):
                            bad += 1
                        for c in range(s + 1, N):
                            inner_tests += 1
                            if sum(x < c for x in R) == sum(x < c for x in C):
                                inner_bad += 1
    return boards, hits, bad, inner_bad, inner_tests


def main():
    rng = random.Random(1)
    total_hits = 0
    for w in range(1, W_MAX + 1):
        boards, hits, bad, inner_bad, inner_tests = check(w, rng)
        print(f"w={w}: nonsingular boards {boards}, premise hits {hits}, counterexamples {bad}, "
              f"inner cuts {inner_bad} of {inner_tests} tested")
        assert bad == 0, f"counterexample at w={w}"
        assert inner_bad == 0, f"inner cut at w={w}"
        assert hits > 0, f"vacuous at w={w}"
        assert w < 3 or inner_tests > 0, f"inner test vacuous at w={w}"
        total_hits += hits
    print(f"PASS ({total_hits} premise hits, no counterexample, no inner cut, w <= {W_MAX})")


if __name__ == "__main__":
    sys.exit(main())
