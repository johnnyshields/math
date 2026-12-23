"""Ratio limit of a positive log-concave sequence, and the root it produces.

Checks the four claims behind `Shields.exists_nonneg_root_of_logConcave_rec`:

  (i)   the ratio sequence of a positive log-concave sequence is nonincreasing;
  (ii)  its limit is a root of the recursion's characteristic polynomial;
  (iii) strict positivity is essential, not a convenience.  The nonnegative
        sequence 1,1,0,0,1,1,0,0,... IS log-concave and satisfies an order-three
        recursion whose characteristic polynomial (z-1)(z^2+1) carries a nonreal
        pair, and its ratios do not converge.  So positivity is the hypothesis
        that is doing the work, and log-concavity alone does not replace it;
  (iv)  on complete homogeneous symmetric sequences in nonnegative arguments the
        ratio stays above the largest argument, which is the root it descends to.

Exact rational arithmetic throughout; assertions, not prints.
"""

from fractions import Fraction as F


def complete_homogeneous(ys, n):
    """h_k(ys) for k = 0..n, as the coefficient list of prod_y 1/(1 - y t).

    Built by successive convolution with a geometric series, which is independent
    of the elementary-symmetric recursion checked against it below.
    """
    h = [F(1)] + [F(0)] * n
    for y in ys:
        acc = F(0)
        g = []
        for k in range(n + 1):
            acc = h[k] + y * acc
            g.append(acc)
        h = g
    return h


def is_log_concave(c):
    return all(c[k] * c[k + 2] <= c[k + 1] * c[k + 1] for k in range(len(c) - 2))


def char_eval(a, z):
    """z**n - sum_{i<n} a[i] z**i, where a[i] is the coefficient of c_{k+i}."""
    n = len(a)
    return z ** n - sum(a[i] * z ** i for i in range(n))


# ---------------------------------------------------------------- (i) and (ii)
# f(t) = (1+2t)(1+t)(1+t/3); the reciprocal 1/f(-t) has c_k = h_k(2, 1, 1/3).
YS = [F(2), F(1), F(1, 3)]
N = 200
c = complete_homogeneous(YS, N)

assert all(x > 0 for x in c), "sequence must be strictly positive"
assert is_log_concave(c), "h_k of nonnegative arguments is log-concave"

ratios = [c[k + 1] / c[k] for k in range(N)]
assert all(ratios[k + 1] <= ratios[k] for k in range(N - 1)), "ratio must be antitone"

e1 = YS[0] + YS[1] + YS[2]
e2 = YS[0] * YS[1] + YS[0] * YS[2] + YS[1] * YS[2]
e3 = YS[0] * YS[1] * YS[2]
a = [e3, -e2, e1]
for k in range(N - 3):
    assert c[k + 3] == sum(a[i] * c[k + i] for i in range(3)), f"recursion fails at k={k}"

assert char_eval(a, F(2)) == 0, "the limit must be a root of the characteristic polynomial"
gap = ratios[N - 1] - F(2)
assert 0 < gap < F(1, 10 ** 30), f"ratio should approach 2 from above, gap={float(gap)}"

# ------------------------------------------------------------------- (iii)
per = [F(1), F(1), F(0), F(0)]
d = [per[k % 4] for k in range(N + 1)]
b = [F(1), F(-1), F(1)]
for k in range(N - 3):
    assert d[k + 3] == sum(b[i] * d[k + i] for i in range(3)), f"periodic recursion fails at k={k}"

assert all(x >= 0 for x in d), "the periodic sequence is nonnegative"
assert is_log_concave(d), "and it IS log-concave, so log-concavity is not what it violates"
assert not all(x > 0 for x in d), "what it violates is strict positivity"

assert char_eval(b, F(1)) == 0, "z = 1 is the only real root"
assert char_eval(b, F(0)) != 0
dratios = [d[k + 1] / d[k] for k in range(N) if d[k] != 0]
assert set(dratios[-8:]) == {F(0), F(1)}, "the ratios of the periodic sequence do not settle"

# --------------------------------------------------------------------- (iv)
for ys in ([F(5), F(1)], [F(1), F(1), F(1)], [F(7), F(3), F(2), F(0)], [F(4)]):
    m = 60
    h = complete_homogeneous(ys, m)
    assert all(x > 0 for x in h), f"h_k > 0 for {ys}"
    assert is_log_concave(h), f"h_k log-concave for {ys}"
    r = [h[k + 1] / h[k] for k in range(m)]
    assert all(r[k + 1] <= r[k] for k in range(m - 1)), f"antitone for {ys}"
    assert r[m - 1] >= max(ys), f"ratio stays above the largest argument for {ys}"

print("ALL PASS")
