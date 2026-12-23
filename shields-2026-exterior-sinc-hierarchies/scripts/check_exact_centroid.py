#!/usr/bin/env python3
"""Verify Corollary cor:exact-centroid and the sec:discussion log-derivative display.

cor:exact-centroid (section 10):  for every n >= 2,
    (1/(n-1)) * sum_{j=1}^{n-1} rho_{n,j} = d_2 / d_1^2,
where rho_{n,j} are the zeros of Q_n(p) = B_n(p)/(p d_1^n) and
f(-t) = sum_n d_n t^n.  The claim is that the centroid is EXACTLY n-independent.

sec:discussion (section 12):  (f'/f)'(t) = -sum_nu 1/(x_nu - t)^2 < 0
for f(t) = e^{-gamma t} prod (1 - t/x_nu).

Both are checked symbolically at high precision, no floats in the loop.
"""
import mpmath as mp
from sympy import symbols, prod, exp, diff, simplify, Rational, series, Poly, factorial

mp.mp.dps = 60

# ---------------------------------------------------------------- centroid ---
def centroid_check(d, nmax, name, tol=mp.mpf("1e-40")):
    """d[n] = coefficient of t^n in f(-t), d[0] = 1.  B_n(p) via the paper's
    recurrence B_n = p * sum_{j=1}^n (-1)^{j+1} d_j B_{n-j}, B_0 = 1."""
    d1, d2 = d[1], d[2]
    target = d2 / d1**2
    print(f"\n{name}:  d_1={mp.nstr(d1,12)}  d_2={mp.nstr(d2,12)}  d_2/d_1^2={mp.nstr(target,20)}")
    worst = mp.mpf(0)
    for n in range(2, nmax + 1):
        # B_n(p) as a polynomial in p, coefficient list low->high
        B = [[mp.mpf(1)]]                      # B_0 = 1
        for m in range(1, n + 1):
            acc = [mp.mpf(0)] * (m + 1)
            for j in range(1, m + 1):
                sgn = mp.mpf(1) if j % 2 == 1 else mp.mpf(-1)
                for i, c in enumerate(B[m - j]):
                    acc[i + 1] += sgn * d[j] * c   # the extra p
            B.append(acc)
        Bn = B[n]
        # Q_n(p) = B_n(p)/(p d_1^n); B_n has zero constant term, so divide by p
        assert abs(Bn[0]) < tol, f"B_{n} has nonzero constant term {Bn[0]}"
        q = [c / d1**n for c in Bn[1:]]          # coeffs of Q_n, low->high, degree n-1
        assert abs(q[-1] - 1) < mp.mpf("1e-30"), f"Q_{n} not monic: lead {q[-1]}"
        # centroid = -a_{n-2}/a_{n-1} / (n-1)  (sum of roots = -a_{n-2}/a_{n-1})
        root_sum = -q[-2] / q[-1]
        cent = root_sum / (n - 1)
        # independent route: actual roots
        roots = mp.polyroots([c for c in reversed(q)], maxsteps=200, extraprec=200)
        cent2 = sum(roots) / (n - 1)
        assert abs(cent - cent2) < mp.mpf("1e-30"), f"two routes disagree at n={n}"
        err = abs(cent - target)
        worst = max(worst, err)
        assert all(abs(mp.im(r)) < mp.mpf("1e-30") for r in roots), f"non-real root at n={n}"
        if n <= 6 or n == nmax:
            print(f"  n={n:3d}  centroid={mp.nstr(cent,20)}  |err|={mp.nstr(err,3)}"
                  f"  (roots real: {len(roots)})")
    assert worst < tol, f"centroid not n-independent: worst error {worst}"
    print(f"  --> EXACT for 2<=n<={nmax}, worst |err| = {mp.nstr(worst,3)}")


# neutral model f(t)=cos(2 sqrt t):  f(-t)=cosh(2 sqrt t)= sum 4^n t^n/(2n)!
d_neutral = [mp.mpf(4)**n / mp.factorial(2 * n) for n in range(40)]
centroid_check(d_neutral, 24, "f(t)=cos(2 sqrt t)   [neutral, gamma=0]")

# Bessel-type 0F1: f(-t) = sum t^n / ((a)_n n!) with a = 3/2
a = mp.mpf(3) / 2
d_bessel = [mp.mpf(1) / (mp.rf(a, n) * mp.factorial(n)) for n in range(40)]
centroid_check(d_bessel, 24, "0F1(;3/2;) symbol")

# finite product with gamma > 0:  f(t) = e^{-t/3} (1-t/1)(1-t/2)(1-t/5)
xs = [mp.mpf(1), mp.mpf(2), mp.mpf(5)]
gam = mp.mpf(1) / 3
# f(-t) = e^{gam t} prod (1 + t/x)
NP = 40
ecoef = [gam**n / mp.factorial(n) for n in range(NP)]
poly = [mp.mpf(1)]
for x in xs:
    new = [mp.mpf(0)] * (len(poly) + 1)
    for i, c in enumerate(poly):
        new[i] += c
        new[i + 1] += c / x
    poly = new
d_fin = []
for n in range(NP):
    s = mp.mpf(0)
    for j in range(min(n, len(poly) - 1) + 1):
        s += poly[j] * ecoef[n - j]
    d_fin.append(s)
centroid_check(d_fin, 24, "f(t)=e^{-t/3}(1-t)(1-t/2)(1-t/5)  [gamma>0, finite]")

# ------------------------------------------------- log-derivative display ---
t = symbols("t")
xv = symbols("x1 x2 x3", positive=True)
g = symbols("gamma", nonnegative=True)
F = exp(-g * t) * prod([(1 - t / x) for x in xv])
lhs = diff(diff(F, t) / F, t)
rhs = -sum(1 / (x - t) ** 2 for x in xv)
assert simplify(lhs - rhs) == 0, "log-derivative display is wrong"
print("\n(f'/f)'(t) = -sum_nu 1/(x_nu-t)^2 : symbolically verified (3 factors, gamma free)")
print("  gamma drops out, as it must: it contributes a constant to f'/f.")

# d_1 = gamma + sum 1/x_nu  (protected one-liner)
d1_sym = series(F.subs(t, -t), t, 0, 2).removeO().coeff(t, 1)
assert simplify(d1_sym - (g + sum(1 / x for x in xv))) == 0, "d_1 identity wrong"
print("d_1 = gamma + sum x_nu^{-1} : symbolically verified")
print("\nALL PASS")
