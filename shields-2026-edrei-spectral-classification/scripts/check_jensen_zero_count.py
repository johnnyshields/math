"""Jensen's inequality as the zero-counting bound for an entire function of exponential type.

Backs `Shields.HasExpType.sum_divisor_le` and
`Shields.isLittleO_sum_divisor_canonicalProduct`.

Three claims are checked.

1.  The explicit constant.  For `f` entire with `|f(z)| <= A exp(c|z|)` and `f(0) != 0`, the number
    of zeros in `|z| <= r` counted with multiplicity is at most
    `(log A + 2cr - log|f(0)|) / log 2`.  Checked on `cos`, whose zero count is known exactly.

2.  That the comparison radius is what produces the `log 2`.  The same Jensen estimate at radius
    `t*r` gives the slope `c(t+... )/log t`; the script confirms `t = 2` is not special
    mathematically -- every `t > 1` bounds the count -- so the constant is a choice, not a
    constraint.

3.  Minimal type gives `o(r)`.  The canonical product over `a_n = 2^n` has
    `log max|P| / r -> 0`, and its zero count `#{n : 2^n <= r}` is `O(log r)`, hence `o(r)`.

Everything in `mpmath` at 30 digits.
"""

from mpmath import mp, mpf, log, exp, cos, floor, pi, quad, sqrt

mp.dps = 30

FAIL = []


def check(name, cond, detail=""):
    status = "PASS" if cond else "FAIL"
    print(f"[{status}] {name}" + (f"  {detail}" if detail else ""))
    if not cond:
        FAIL.append(name)


# ---------------------------------------------------------------- 1. cos

# |cos z| <= exp(|z|), so A = 1 and c = 1; cos 0 = 1.
A, c = mpf(1), mpf(1)


def zero_count_cos(r):
    """Zeros of cos in |z| <= r: the reals (k+1/2)pi, all simple."""
    if r < pi / 2:
        return 0
    return 2 * sum(1 for k in range(0, int(r / pi) + 3) if (k + mpf(1) / 2) * pi <= r)


def jensen_bound(A, c, r, f0):
    return (log(A) + 2 * c * r - log(abs(f0))) / log(2)


print("== 1. the explicit bound on cos ==")
for r in [mpf(1), mpf(5), mpf(20), mpf(100), mpf(1000)]:
    n = zero_count_cos(r)
    B = jensen_bound(A, c, r, mpf(1))
    check(f"cos: n({r}) = {n} <= {mp.nstr(B, 8)}", n <= B,
          f"ratio {mp.nstr(mpf(n) / B, 6)}")

# the sup bound |cos z| <= exp|z| that feeds A = 1, tested on a grid
sup_ok = True
for r in [mpf('0.5'), mpf(2), mpf(7)]:
    for j in range(24):
        th = 2 * pi * j / 24
        z = r * (cos(th) + 1j * mp.sin(th))
        if abs(mp.cos(z)) > exp(abs(z)) * (1 + mpf(10) ** (-20)):
            sup_ok = False
check("|cos z| <= exp|z| on the test grid, so A = 1 is admissible", sup_ok)

# the asymptotic slope: actual 2/pi against the bound's 2/log 2
check("bound slope 2/log2 exceeds the true slope 2/pi",
      2 / log(2) > 2 / pi,
      f"{mp.nstr(2 / log(2), 8)} vs {mp.nstr(2 / pi, 8)}")


# ---------------------------------------------------------------- 2. the radius ratio

print("== 2. any comparison ratio t > 1 bounds the count ==")
for t in [mpf('1.1'), mpf(2), mpf(5), mpf(10)]:
    r = mpf(50)
    # Jensen at radii r and t*r: n(r) <= (log A + c t r - log|f0|)/log t
    B = (log(A) + c * t * r - log(mpf(1))) / log(t)
    n = zero_count_cos(r)
    check(f"t = {t}: n(50) = {n} <= {mp.nstr(B, 8)}", n <= B)
# t = 2 is not the minimizer, which is the point: the constant is a choice
vals = [(t, (c * t * mpf(50)) / log(t)) for t in [mpf('1.5'), mpf(2), mp.e, mpf(4)]]
best = min(vals, key=lambda p: p[1])[0]
check("t = 2 is not the sharpest ratio, so log 2 is a normalization",
      abs(best - 2) > mpf('0.1'), f"sharpest tested t = {mp.nstr(best, 6)}")


# ---------------------------------------------------------------- 3. minimal type

print("== 3. the canonical product over 2^n has minimal type and o(r) zeros ==")


def log_max_canonical(r, terms=400):
    """log of the maximum modulus of prod (1 - z/2^n) on |z| = r, attained at z = -r."""
    return sum(log(1 + r / mpf(2) ** n) for n in range(terms))


def zero_count_canonical(r, terms=400):
    return sum(1 for n in range(terms) if mpf(2) ** n <= r)


prev_type = None
prev_count = None
for k in [4, 8, 12, 16, 20]:
    r = mpf(2) ** k
    L = log_max_canonical(r)
    n = zero_count_canonical(r)
    ratio_type = L / r
    ratio_count = mpf(n) / r
    check(f"r = 2^{k}: log max|P| / r = {mp.nstr(ratio_type, 6)} decreasing",
          prev_type is None or ratio_type < prev_type)
    # the exact count is #{n : 2^n <= r} = k+1, so n(r)/r = (log2 r + 1)/r exactly
    check(f"r = 2^{k}: the count is exactly log2(r) + 1 = {k + 1}", n == k + 1)
    check(f"r = 2^{k}: n(r)/r = {mp.nstr(ratio_count, 6)} decreasing",
          prev_count is None or ratio_count < prev_count)
    prev_type, prev_count = ratio_type, ratio_count

check("log max|P| / r is below any fixed eps eventually (eps = 1e-3 at r = 2^20)",
      log_max_canonical(mpf(2) ** 20) / mpf(2) ** 20 < mpf('1e-3'))

# and the o(r) count is genuinely o(r), not merely O(r): the ratio tends to 0
r1, r2 = mpf(2) ** 10, mpf(2) ** 20
check("n(r)/r falls by more than a factor 500 from 2^10 to 2^20",
      (zero_count_canonical(r1) / r1) / (zero_count_canonical(r2) / r2) > 500)

# the bound is not vacuous for the product either: Jensen with eps = 1e-3 still bounds it
eps = mpf('1e-3')
Aeps = exp(log_max_canonical(mpf(2) ** 20) - eps * mpf(2) ** 20)
Aeps = max(Aeps, mpf(1))
r = mpf(2) ** 20
check("Jensen at eps = 1e-3 bounds the product's count",
      zero_count_canonical(r) <= (log(Aeps) + 2 * eps * r) / log(2))

print()
if FAIL:
    print("FAILURES:", FAIL)
    raise SystemExit(1)
print("check_jensen_zero_count.py: ALL PASS")
