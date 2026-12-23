"""Variation diminution and the sector argument for finite Polya-frequency symbols.

Checks the mechanism of the finite Aissen-Schoenberg-Whitney necessity proof, on
the route through Schoenberg's variation-diminishing property rather than through
Whitney's reduction theorem:

  1. sign(sin t) = (-1)^floor(t/pi), the parity fact the sign count rests on.
  2. The alternating-sum identity  sum_u (-1)^u det(C without row u) (Cz)_u = 0
     for C of shape (s+1) x s.
  3. The core lemma: an m x s matrix with all s x s minors positive maps every
     vector to one with at most s-1 sign changes.
  4. Variation diminution S^-(Ax) <= S^-(x) on totally nonnegative matrices,
     including the singular ones the smoothing dichotomy has to cover.
  5. The band matrix A of a symbol P annihilates x_j = Im(e^{i phi} alpha^j)
     whenever P(1/alpha) = 0, and its square block on columns 0..N-m is upper
     triangular with determinant d_m^(N-m+1).
  6. The sign count S^-(x) <= floor((N psi + phi)/pi), and the contradiction
     N - m <= N psi/pi + 1, which fails for large N exactly when psi < pi.
  7. Why the argument has to range over every window size: 1 + 5z + 9z^2 has
     nonreal roots, yet every Toeplitz minor of size at most 4 is nonnegative in
     a 10 x 10 window.  A bounded-depth minor test would call it totally
     positive.

Run: python3 check_variation_diminution.py
"""

import random
from fractions import Fraction
from itertools import combinations

import mpmath as mp

mp.mp.dps = 30


# --------------------------------------------------------------------------
# sign changes
# --------------------------------------------------------------------------

def sign_changes(v):
    """S^-(v): sign changes in v after deleting zeros."""
    s = [1 if t > 0 else -1 for t in v if t != 0]
    return sum(1 for a, b in zip(s, s[1:]) if a != b)


def max_alternating_run(v):
    """Longest strictly alternating subsequence, minus one.  Equals S^-(v)."""
    best = 0
    cur = 0
    last = 0
    for t in v:
        if t == 0:
            continue
        if last != 0 and (t > 0) != (last > 0):
            cur += 1
            best = max(best, cur)
        last = t
    return best


def check_sign_change_defs():
    random.seed(11)
    for _ in range(500):
        n = random.randint(1, 9)
        v = [random.choice([-2, -1, 0, 0, 1, 3]) for _ in range(n)]
        assert sign_changes(v) == max_alternating_run(v), v
    print("  sign_changes equals the longest alternating run (500 random vectors)")


# --------------------------------------------------------------------------
# determinants
# --------------------------------------------------------------------------

def det_int(rows):
    """Bareiss fraction-free determinant on exact integers."""
    k = len(rows)
    if k == 0:
        return 1
    M = [list(r) for r in rows]
    sign = 1
    prev = 1
    for c in range(k - 1):
        if M[c][c] == 0:
            for r in range(c + 1, k):
                if M[r][c] != 0:
                    M[c], M[r] = M[r], M[c]
                    sign = -sign
                    break
            else:
                return 0
        for r in range(c + 1, k):
            for j in range(c + 1, k):
                M[r][j] = (M[r][j] * M[c][c] - M[r][c] * M[c][j]) // prev
            M[r][c] = 0
        prev = M[c][c]
    return sign * M[k - 1][k - 1]


def det_cofactor(rows):
    """Cofactor determinant over mpmath reals.  mpmath's LU refuses singular input."""
    k = len(rows)
    if k == 0:
        return mp.mpf(1)
    if k == 1:
        return rows[0][0]
    tot = mp.mpf(0)
    for j in range(k):
        if rows[0][j] == 0:
            continue
        sub = [[r[c] for c in range(k) if c != j] for r in rows[1:]]
        tot += (-1) ** j * rows[0][j] * det_cofactor(sub)
    return tot


def minor(A, rows, cols):
    return det_cofactor([[A[i][j] for j in cols] for i in rows])


def minor_int(A, rows, cols):
    return det_int([[A[i][j] for j in cols] for i in rows])


def all_minors_nonneg_int(A, max_size=None):
    m, n = len(A), len(A[0])
    top = min(m, n) if max_size is None else min(m, n, max_size)
    for k in range(1, top + 1):
        for rows in combinations(range(m), k):
            for cols in combinations(range(n), k):
                if minor_int(A, rows, cols) < 0:
                    return False
    return True


def all_maximal_minors_pos(A, tol=mp.mpf("1e-20")):
    m, s = len(A), len(A[0])
    assert s <= m
    return all(minor(A, rows, range(s)) > tol for rows in combinations(range(m), s))


def mulvec(A, z):
    return [sum(A[i][j] * z[j] for j in range(len(z))) for i in range(len(A))]


# --------------------------------------------------------------------------
# 1. sign(sin t) = (-1)^floor(t/pi)
# --------------------------------------------------------------------------

def check_sin_parity():
    for k in range(0, 300):
        t = mp.mpf(k) * mp.mpf("0.37") + mp.mpf("0.13")
        f = int(mp.floor(t / mp.pi))
        assert (mp.sin(t) > 0) == (f % 2 == 0), (t, f)
    print("  sign(sin t) = (-1)^floor(t/pi) on 300 samples")


# --------------------------------------------------------------------------
# 2. the alternating-sum identity
# --------------------------------------------------------------------------

def check_laplace_identity():
    random.seed(5)
    for _ in range(300):
        s = random.randint(1, 5)
        C = [[random.randint(-6, 6) for _ in range(s)] for _ in range(s + 1)]
        z = [random.randint(-6, 6) for _ in range(s)]
        w = mulvec(C, z)
        tot = 0
        for u in range(s + 1):
            rows = [i for i in range(s + 1) if i != u]
            tot += (-1) ** u * minor_int(C, rows, range(s)) * w[u]
        assert tot == 0, (s, C, z)
    print("  sum_u (-1)^u det(C without row u) (Cz)_u = 0 on 300 exact systems")


# --------------------------------------------------------------------------
# 3. the core lemma
# --------------------------------------------------------------------------

def check_core_lemma():
    random.seed(7)
    trials = 0
    for _ in range(150):
        m = random.randint(2, 6)
        s = random.randint(1, m)
        xs = sorted({mp.mpf(random.randint(1, 60)) / 7 + i for i in range(m)})
        if len(xs) < m:
            continue
        ys = sorted(random.sample(range(0, 9), s))
        D = [[x ** y for y in ys] for x in xs]
        if not all_maximal_minors_pos(D):
            continue
        trials += 1
        for _ in range(30):
            z = [random.randint(-5, 5) for _ in range(s)]
            assert sign_changes(mulvec(D, z)) <= s - 1, (xs, ys, z)
    assert trials >= 120, trials
    print(f"  S^-(Dz) <= s-1 on {trials} matrices with all maximal minors positive")


# --------------------------------------------------------------------------
# 4. variation diminution
# --------------------------------------------------------------------------

def check_variation_diminution():
    random.seed(13)

    def bidiag(n, i, c, lower=True):
        M = [[1 if a == b else 0 for b in range(n)] for a in range(n)]
        if lower:
            M[i + 1][i] = c
        else:
            M[i][i + 1] = c
        return M

    def matmul(A, B):
        n = len(A)
        return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)]
                for i in range(n)]

    singular = 0
    for _ in range(250):
        n = random.randint(2, 5)
        A = [[1 if a == b else 0 for b in range(n)] for a in range(n)]
        for _ in range(random.randint(1, 5)):
            A = matmul(A, bidiag(n, random.randrange(n - 1), random.randint(0, 4)))
        diag = [random.choice([0, 1, 1, 2, 3]) for _ in range(n)]
        A = matmul(A, [[diag[a] if a == b else 0 for b in range(n)] for a in range(n)])
        for _ in range(random.randint(1, 5)):
            A = matmul(bidiag(n, random.randrange(n - 1), random.randint(0, 4),
                              lower=False), A)
        assert all_minors_nonneg_int(A)
        if minor_int(A, range(n), range(n)) == 0:
            singular += 1
        for _ in range(30):
            x = [random.randint(-4, 4) for _ in range(n)]
            assert sign_changes(mulvec(A, x)) <= sign_changes(x), (A, x)
    assert singular >= 60, singular
    print(f"  S^-(Ax) <= S^-(x) on 250 totally nonnegative matrices "
          f"({singular} of them singular)")


# --------------------------------------------------------------------------
# 5. the band matrix
# --------------------------------------------------------------------------

def band_matrix(d, m, N):
    """Rows i = m..N, columns j = 0..N of the lower-triangular Toeplitz matrix of d."""
    def coeff(k):
        return d[k] if 0 <= k <= m else 0
    return [[coeff(i - j) for j in range(N + 1)] for i in range(m, N + 1)]


def elementary(alphas):
    """Coefficients of prod (1 + alpha z)."""
    d = [mp.mpf(1)]
    for a in alphas:
        d = [(d[k] if k < len(d) else mp.mpf(0))
             + (a * d[k - 1] if k > 0 else mp.mpf(0)) for k in range(len(d) + 1)]
    return d


def check_band_annihilates():
    """The identity is algebraic: it holds at any root, PF or not."""
    d = [mp.mpf(1), mp.mpf(0), mp.mpf(0), mp.mpf(1)]      # 1 + z^3
    m, N = 3, 14
    A = band_matrix(d, m, N)
    z0 = mp.exp(1j * mp.pi / 3)
    assert abs(1 + z0 ** 3) < mp.mpf("1e-25")
    alpha = 1 / z0
    phi = mp.mpf("0.211")
    x = [mp.im(mp.exp(1j * phi) * alpha ** j) for j in range(N + 1)]
    y = mulvec(A, x)
    assert max(abs(t) for t in y) < mp.mpf("1e-22"), max(abs(t) for t in y)
    print("  the band matrix annihilates x_j = Im(e^{i phi} alpha^j) at a root of P")

    R = N - m + 1
    S = [[A[a][b] for b in range(R)] for a in range(R)]
    for a in range(R):
        for b in range(a):
            assert S[a][b] == 0
    assert abs(minor(S, range(R), range(R)) - d[m] ** R) < mp.mpf("1e-22")
    print(f"  its column block 0..N-m is upper triangular with determinant d_m^{R}")


# --------------------------------------------------------------------------
# 6. the sign count and the contradiction
# --------------------------------------------------------------------------

def check_sign_count_and_contradiction():
    psi = mp.pi / 3
    phi = mp.mpf("0.211")
    for N in (10, 20, 50, 120, 400):
        x = [mp.sin(j * psi + phi) for j in range(N + 1)]
        assert all(t != 0 for t in x)
        bound = int(mp.floor((N * psi + phi) / mp.pi))
        assert sign_changes(x) <= bound, (N, sign_changes(x), bound)
    print("  S^-(x) <= floor((N psi + phi)/pi) at psi = pi/3, five values of N")

    # The chain is rational in psi/pi, so run it in exact arithmetic.
    m = 3
    ratio = Fraction(1, 3)                      # psi = pi/3
    failed_at = next(N for N in range(1, 4000) if not (N - m <= N * ratio + 1))
    predicted = Fraction(m + 1) / (1 - ratio)   # N must exceed this
    assert predicted < failed_at <= predicted + 1, (failed_at, predicted)
    print(f"  the chain N - m <= N psi/pi + 1 first fails at N = {failed_at}, "
          f"the first integer past {predicted}")

    for ratio in (Fraction(1, 7), Fraction(2, 5), Fraction(9, 10), Fraction(99, 100)):
        failed_at = next(N for N in range(1, 200000)
                         if not (N - m <= N * ratio + 1))
        predicted = Fraction(m + 1) / (1 - ratio)
        assert predicted < failed_at <= predicted + 1, (ratio, failed_at, predicted)
    print("  and at psi/pi = 1/7, 2/5, 9/10, 99/100 alike: every psi < pi is excluded")

    for N in range(1, 200000):
        assert N - m <= N * Fraction(1) + 1
    print("  at psi = pi the chain holds for every N: the negative ray survives")


def check_pf_symbols_are_consistent():
    """A PF symbol has a totally nonnegative band matrix and every root on the ray."""
    for alphas in ([1], [1, 2], [mp.mpf("0.5"), 3, 7], [2, 2, 2, 5]):
        d = elementary([mp.mpf(a) for a in alphas])
        m = len(alphas)
        N = 2 * m + 4
        A = band_matrix(d, m, N)
        Aint = [[int(round(float(A[i][j]) * 2 ** 6)) for j in range(N + 1)]
                for i in range(N - m + 1)]
        assert all_minors_nonneg_int(Aint, max_size=3), alphas
        roots = mp.polyroots([d[m - k] for k in range(m + 1)], maxsteps=200,
                             extraprec=200)
        for r in roots:
            assert abs(mp.im(r)) < mp.mpf("1e-15") and mp.re(r) < 0, (alphas, r)
    print("  PF symbols: band matrix totally nonnegative, every root on the ray")


# --------------------------------------------------------------------------
# 7. why the argument ranges over every window size
# --------------------------------------------------------------------------

def check_minor_depth():
    """A bounded-depth minor test cannot certify the conclusion."""
    d, m = [1, 5, 9], 2
    roots = mp.polyroots([d[m - k] for k in range(m + 1)], maxsteps=200, extraprec=200)
    assert all(abs(mp.im(r)) > mp.mpf("1e-3") for r in roots), roots

    def window(n):
        return [[d[i - j] if 0 <= i - j <= m else 0 for j in range(n)] for i in range(n)]

    shallow = window(10)
    assert all_minors_nonneg_int(shallow, max_size=4)
    found = None
    for rows in combinations(range(10), 5):
        for cols in combinations(range(10), 5):
            if minor_int(shallow, rows, cols) < 0:
                found = (rows, cols, minor_int(shallow, rows, cols))
                break
        if found:
            break
    assert found is not None
    print(f"  1 + 5z + 9z^2 has nonreal roots, every minor of size <= 4 in a 10 x 10 window is")
    print(f"  nonnegative, and the first negative one has size 5: rows {found[0]}, "
          f"cols {found[1]}, value {found[2]}")


def main():
    print("check_variation_diminution.py")
    print(" sign-change bookkeeping")
    check_sign_change_defs()
    check_sin_parity()
    print(" the core lemma and its Laplace identity")
    check_laplace_identity()
    check_core_lemma()
    print(" variation diminution")
    check_variation_diminution()
    print(" the band matrix and the sector contradiction")
    check_band_annihilates()
    check_sign_count_and_contradiction()
    check_pf_symbols_are_consistent()
    print(" the depth a bounded minor test would need")
    check_minor_depth()
    print("ALL PASS")


if __name__ == "__main__":
    main()
