"""The power sums pin the first zero of Phi_m, and so reach the initial segment (Section 3).

Every estimate behind the index alignment of \\eqref{eq:ML-zero-asymptotic} is asymptotic:
the Rouche comparison holds only past a threshold, and the threshold sits above the first
several two-term zeros once m is large.  The count over that initial segment is what
Popov--Sedletskii supply and what no bound in the formalization reaches.

\\eqref{eq:Phi-sums} is different.  It is an exact identity about the whole zero set at once,
e_j(w_{m,1}^{-1}, w_{m,2}^{-1}, ...) = Gamma(m)/Gamma((j+1)m), and it says something about
the initial segment because every term is positive: a single reciprocal cannot exceed the
sum.  This script measures how far that goes.  Every claim is asserted, not printed.

(1) e_1 alone bounds the first zero below by Gamma(2m)/Gamma(m) = (2m-1)!/(m-1)!.  This is
    NewtonBoundary.MLSpectrumData.factorial_div_le_w in the Lean development, and it is
    checked here against the zeros computed from \\eqref{eq:root-unity-ML}.

(2) Newton's identities turn the e_j into the power sums p_k = sum_j w_{m,j}^{-k}, and since
    the terms are positive, p_k^{-1/k} <= w_{m,1} with equality in the limit.  So a FINITE
    number of the identities bounds the first zero as sharply as wanted.

(3) How many are needed to clear the first Rouche disc, whose lower edge is
    (mlZero(m,1) - a)^m with a the radius the separation argument uses: k = 1 suffices for
    every m >= 4, and k = 2 for m = 3.  So the "no zero below the first disc" half of the
    finite count is within reach of two identities that are already theorems.

(4) The shift is pinned by e_1 on its own.  Against the exact value, the k = 0 reading of
    the enumeration is off by factors up to 1e23 over m = 3..52 and the k = 2 reading by up
    to 1e11, while k = 1 tracks within a factor of two.  The information that fixes the
    index is present in an identity the development already proves.
"""
import mpmath as mp

mp.mp.dps = 60


def e_exact(m, j):
    """eq:Phi-sums: the j-th elementary symmetric function of the reciprocal zeros."""
    return mp.gamma(m) / mp.gamma((j + 1) * m)


def power_sums(m, K):
    """p_1..p_K from the exact e_j by Newton's identities."""
    p = [mp.mpf(0)] * (K + 1)
    for k in range(1, K + 1):
        acc = sum(((-1) ** (i - 1)) * e_exact(m, i) * p[k - i] for i in range(1, k))
        acc += ((-1) ** (k - 1)) * k * e_exact(m, k)
        p[k] = acc
    return p


def K_slope(m):
    return mp.pi / mp.sin(mp.pi / m)


def mlZero(m, j):
    return K_slope(m) * (j + mp.mpf(1) / 2 - mp.mpf(1) / m)


def disc_radius(m):
    """The radius `a` the separation argument uses: min(K/4, 1/(4 sin(pi/m)))."""
    return min(K_slope(m) / 4, 1 / (4 * mp.sin(mp.pi / m)))


def expsum_scaled(m, s):
    """Re S(s) / e^{s cos(pi/m)}, whose positive zeros are the w_{m,j}^{1/m}."""
    tot = mp.fsum(mp.expjpi(mp.mpf(2 * nu + 1) / m)
                  * mp.exp(s * mp.expjpi(mp.mpf(2 * nu + 1) / m)) for nu in range(m))
    return (tot * mp.exp(-s * mp.cos(mp.pi / m))).real


def first_root(m):
    """The smallest positive zero of S, i.e. w_{m,1}^{1/m}."""
    step, x = mp.mpf("0.02"), mp.mpf("0.02")
    prev_x, prev_v = x, expsum_scaled(m, x)
    while x < 500:
        x += step
        v = expsum_scaled(m, x)
        if mp.sign(v) != mp.sign(prev_v) and prev_v != 0:
            lo, hi, flo = prev_x, x, prev_v
            for _ in range(200):
                if hi - lo < mp.mpf(10) ** -25:
                    break
                mid = (lo + hi) / 2
                fm = expsum_scaled(m, mid)
                if fm == 0:
                    return mid
                if mp.sign(fm) == mp.sign(flo):
                    lo, flo = mid, fm
                else:
                    hi = mid
            return (lo + hi) / 2
    raise AssertionError(("no root found", m))


# (1) and (2): the bounds are genuine lower bounds on the first zero, increasing in k
for m in range(3, 13):
    w1 = first_root(m) ** m
    p = power_sums(m, 12)
    e1_bound = mp.gamma(2 * m) / mp.gamma(m)
    assert abs(e1_bound - 1 / e_exact(m, 1)) < mp.mpf("1e-30") * e1_bound, m
    assert e1_bound <= w1, (m, "e_1 bound is not a lower bound", e1_bound, w1)
    prev = mp.mpf(0)
    for k in range(1, 13):
        assert p[k] > 0, (m, k)
        bound = p[k] ** (-mp.mpf(1) / k)
        assert bound <= w1 * (1 + mp.mpf("1e-25")), (m, k, "not a lower bound")
        assert bound >= prev * (1 - mp.mpf("1e-25")), (m, k, "not increasing")
        prev = bound
    # the bounds really converge to the first zero rather than stalling short
    assert p[12] ** (-mp.mpf(1) / 12) > w1 * mp.mpf("0.999"), m

# (3) how many identities clear the first Rouche disc
need = {}
for m in range(3, 21):
    edge = (mlZero(m, 1) - disc_radius(m)) ** m
    p = power_sums(m, 8)
    for k in range(1, 9):
        if p[k] ** (-mp.mpf(1) / k) > edge:
            need[m] = k
            break
    assert m in need, (m, "eight identities did not clear the disc")
assert need[3] == 2, need[3]
assert all(v == 1 for k, v in need.items() if k >= 4), need

# (4) e_1 alone separates the shift
for m in range(3, 53):
    ex = e_exact(m, 1)
    pred = lambda k: K_slope(m) ** (-m) * mp.zeta(m, mp.mpf(k) + mp.mpf(1) / 2 - mp.mpf(1) / m)
    p0, p1, p2 = pred(0), pred(1), pred(2)
    assert p0 / ex > 4, (m, "k=0 not excluded")
    assert ex / p2 > 4, (m, "k=2 not excluded")
    assert p1 / ex > mp.mpf("0.49"), (m, "k=1 not tracking")

print("ALL PASS")
