"""Cap recognition: equal first w+1 coframe coefficients force equal initial cap boards.

A cap board of window [0, w] is a pair (I, C) of equal-size sets of proper rows and columns in
{1, ..., w}.  Its coframe coefficients c_0, ..., c_w are the solution of the directional equations
c_0 = 1, c supported on {0} union C, [z^x] H(z) c(z) = 0 for x in I, i.e.
c_C = -A^{-1} (h_x)_{x in I},  A = (h_{x-y})_{x in I, y in C},  h_n = 0 for n < 0.

For every w <= W the script enumerates every board with det A not identically zero and checks, at
three independent exact rational points, that two different boards never give the same coefficient
vector.  The raws h_1, ..., h_w are independent variables, so agreement at generic rational points is
the test of equality as rational functions.  Run: python3 check_cap_recognition.py
"""
import itertools
import random

from sympy import Matrix, Rational

W = 6
POINTS = 3
random.seed(20260101)


def coefficients(I, C, h, w):
    c = [Rational(0)] * (w + 1)
    c[0] = Rational(1)
    if not I:
        return tuple(c)
    A = Matrix([[h(x - y) for y in C] for x in I])
    if A.det() == 0:
        return None
    b = Matrix([h(x) for x in I])
    sol = -(A.inv() * b)
    for y, v in zip(C, sol):
        c[y] = v
    return tuple(c)


def check(w):
    pts = []
    for _ in range(POINTS):
        vals = [Rational(1)] + [Rational(random.randint(2, 97), random.randint(1, 13)) for _ in range(w)]
        pts.append(lambda n, vals=vals: vals[n] if 0 <= n <= w else Rational(0))
    seen = {}
    boards = 0
    singular = 0
    for m in range(w + 1):
        for I in itertools.combinations(range(1, w + 1), m):
            for C in itertools.combinations(range(1, w + 1), m):
                cs = [coefficients(I, C, h, w) for h in pts]
                if all(c is None for c in cs):
                    singular += 1
                    continue
                assert all(c is not None for c in cs), (w, I, C)
                key = tuple(cs)
                assert key not in seen, ("collision", w, (I, C), seen[key])
                seen[key] = (I, C)
                boards += 1
    return boards, singular


for w in range(1, W + 1):
    boards, singular = check(w)
    print(f"w={w}: {boards} boards, {singular} identically singular, no two share coefficients")
print("ALL PASS")
