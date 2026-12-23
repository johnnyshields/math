r"""Paper section 3 (Finite Newton-face classification of local profiles) -- sec:profiles,
thm:repeated-factor, eq:repeated-root-lower.

The lower-edge law at a denominator pole of multiplicity \(m\):

    n^m rho_{n,n-j}  ->  w_{m,j} / K_-,      K_- = lim_{t->-y_*} f(t)(1+t/y_*)^m.

The constant DIVIDES here, where the upper-edge law eq:repeated-root-upper
multiplies.  A pole reverses the scaling: at t = -y_*(1-z/n) one has 1+t/y_* = z/n, so
f(t) ~ K_- n^m z^{-m} and, with p = lambda/n^m, the exposed face is z^m + lambda*K_-
rather than z^m + lambda/K_+.  The profile is Phi_m(lambda*K_-), whose zeros sit at
lambda = w_{m,j}/K_-.

Each symbol below is checked three ways:
  (a) the rescaled smallest zero converges to w_{m,1}/K_-;
  (b) the error is monotonically decreasing in n (so this is a limit, not a coincidence);
  (c) the reciprocal candidate K_- * w_{m,1} is excluded by a wide margin.

rho_{n,j} are the zeros of P_{n,1} = B_n/p in DECREASING order, so rho_{n,n-1} is the
smallest -- the lower edge.  It is located by scanning p upward from 0 and bisecting the
first sign change of B_n(p); B_n(p) is evaluated exactly at each p by series division,
with no interpolation.
"""
from mpmath import mp, mpf, pi, findroot, gamma, nsum, inf

mp.dps = 60

LEVEL = mpf("0.05")      # sanity bound on |ratio - 1| at the largest n
RATE = mpf("0.8")        # convergence is O(1/n); demand an empirical exponent this large
MARGIN = mpf("0.25")     # how far the wrong constant must sit from 1


def Bn(A, C, p, n):
    """[t^n] of C/H_p with H_p = (1-p)C + pA, by exact series division."""
    width = max(len(A), len(C))
    H = [(1 - p) * (C[i] if i < len(C) else mpf(0))
         + p * (A[i] if i < len(A) else mpf(0))
         for i in range(width)]
    out = []
    for k in range(n + 1):
        s = C[k] if k < len(C) else mpf(0)
        for j in range(1, min(k, width - 1) + 1):
            s -= H[j] * out[k - j]
        out.append(s / H[0])
    return out[n]


def smallest_positive_zero(A, C, n, pmax, steps=240):
    """First sign change of B_n(p) on (0, pmax]."""
    prev_p = pmax / steps
    prev_v = Bn(A, C, prev_p, n)
    for i in range(2, steps + 1):
        p = pmax * i / steps
        v = Bn(A, C, p, n)
        if (v > 0) != (prev_v > 0):
            a, b = prev_p, p
            for _ in range(80):
                mid = (a + b) / 2
                if (Bn(A, C, mid, n) > 0) == (prev_v > 0):
                    a = mid
                else:
                    b = mid
            return (a + b) / 2
        prev_p, prev_v = p, v
    raise AssertionError(f"no sign change of B_{n} on (0,{mp.nstr(pmax,6)}]")


def Phi(m, lam):
    return gamma(m) * nsum(lambda j: (-lam) ** j / gamma(m * j + m), [0, inf])


def check(name, A, C, m, Kminus, w1, ns):
    predicted = w1 / Kminus            # the law as stated
    reciprocal = Kminus * w1           # the constant applied the other way
    errs = []
    for n in ns:
        pmax = 3 * max(predicted, reciprocal) / mpf(n) ** m
        val = mpf(n) ** m * smallest_positive_zero(A, C, n, pmax)
        errs.append(abs(val / predicted - 1))
        last = val

    # (a) the error actually decreases -- a limit, not an accident
    for i in range(1, len(errs)):
        assert errs[i] < errs[i - 1], (
            f"{name}: error not decreasing between n={ns[i-1]} and n={ns[i]}: "
            f"{mp.nstr(errs[i-1], 8)} -> {mp.nstr(errs[i], 8)}")

    # (b) it decreases at the O(1/n) rate, not merely somewhat.  A level tolerance
    #     alone would be m-dependent: the O(1/n) constant grows with m, so at m = 3
    #     the ladder is still at ~3% where m = 2 has reached ~0.6%.
    from mpmath import log
    expo = log(errs[-2] / errs[-1]) / log(mpf(ns[-1]) / ns[-2])
    assert expo > RATE, (
        f"{name}: empirical convergence exponent {mp.nstr(expo, 6)} "
        f"between n={ns[-2]} and n={ns[-1]}, expected about 1")
    assert errs[-1] < LEVEL, (
        f"{name}: |ratio - 1| = {mp.nstr(errs[-1], 8)} at n={ns[-1]}, "
        f"bound {mp.nstr(LEVEL, 3)}")

    # (c) the reciprocal constant is excluded
    if predicted != reciprocal:
        off = abs(last / reciprocal - 1)
        assert off > MARGIN, (
            f"{name}: K_-*w_(m,1) is not excluded -- ratio {mp.nstr(last/reciprocal, 8)}")

    print(f"  ok  {name}: n^{m} rho -> {mp.nstr(last, 10)}  "
          f"(w/K_- = {mp.nstr(predicted, 10)}, K_-*w = {mp.nstr(reciprocal, 10)})")


print(__doc__.strip().splitlines()[0])

# D(z) = (1+z)/(1-z)^2 : f = (1-t)/(1+t)^2, double pole at -1, K_- = 2
check("D=(1+z)/(1-z)^2, m=2, K_-=2",
      [mpf(1), mpf(-1)], [mpf(1), mpf(2), mpf(1)],
      2, mpf(2), pi ** 2, (24, 40, 64, 100, 160))

# D(z) = (1+z/4)/(1-z)^2 : K_- = 5/4, so multiply/divide differ by 25/16
check("D=(1+z/4)/(1-z)^2, m=2, K_-=5/4",
      [mpf(1), -mpf(1) / 4], [mpf(1), mpf(2), mpf(1)],
      2, mpf(5) / 4, pi ** 2, (24, 40, 64, 100, 160))

# D(z) = (1+z/3)^2/(1-z)^2 : K_- = 16/9
check("D=(1+z/3)^2/(1-z)^2, m=2, K_-=16/9",
      [mpf(1), -mpf(2) / 3, mpf(1) / 9], [mpf(1), mpf(2), mpf(1)],
      2, mpf(16) / 9, pi ** 2, (24, 40, 64, 100, 160))

# triple pole, m = 3: D(z) = (1+z/2)/(1-z)^3, K_- = 3/2
w31 = findroot(lambda x: Phi(3, x), mpf(30))
assert abs(Phi(3, w31)) < mpf("1e-30"), "w_(3,1) not a zero of Phi_3"
check("D=(1+z/2)/(1-z)^3, m=3, K_-=3/2",
      [mpf(1), -mpf(1) / 2], [mpf(1), mpf(3), mpf(3), mpf(1)],
      3, mpf(3) / 2, w31, (24, 40, 64, 100, 160, 240))

print("PASS  verify_sec12_repeated_factor_lower")
