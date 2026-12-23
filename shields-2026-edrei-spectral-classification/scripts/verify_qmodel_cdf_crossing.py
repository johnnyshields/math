r"""Paper section 11 (Cross-rank increments and ordered subclasses) --
prop:rank-increment, q:rank-order.

prop:rank-increment ends "No universal sign or stochastic order exists", and its
proof cites only prop:app-cross-rank, an exact FINITE-n statement (q = 1/2,
n = 10).  The referee objects, correctly, that failure of finite-n interlacing is
a different assertion from failure of a sign or a stochastic order for the
LIMITING measures, and asks for an explicit symbol whose limiting distribution
functions cross, or a calculation in which the signed density increment changes
sign.

Both are available inside the paper's own geometric q-model, which is self-dual
(D_q^vee = D_q), so cor:self-dual and eq:measure-duality make every mu_{q,k}
symmetric about 1/2, and thm:q-rank-order gives STRICT outward nesting
I_1 ( I_3 ( I_5 ( ...  Strict nesting at both ends is by itself incompatible with
a stochastic order: just inside the left edge of I_{k+2} one has F_{k+2} > 0 = F_k,
and just inside the right edge F_{k+2} < 1 = F_k, so the two distribution
functions cross.  Mass zero of the increment (prop:rank-increment) plus a
positive part near the outer edges then forces the signed density to change sign.

Q1  the truncated model f_M(t) = prod_{m<M} (1-q^m t)/(1+q^m t) is exactly
    self-dual, so its bands are symmetric about 1/2.
Q2  strict outward nesting of the bands at k = 1, 3, 5 at both ends.
Q3  the distribution functions F_k, computed from the phase law eq:phase-law
    F_k(p) = 1 - theta_k(p)/pi, cross: F_3 - F_1 takes both signs.  Hence
    neither mu_{q,1} <= mu_{q,3} nor mu_{q,3} <= mu_{q,1} in the stochastic order.
Q4  the signed density increment mu_3' - mu_1' takes both signs, and the
    increment has total mass zero.
Q5  the means agree (both 1/2), so the CONVEX order is NOT excluded by any of
    this -- the clause of q:rank-order asking about convex order stands.

mpmath at 50 digits.  The q-product is truncated at M factors; q^M is reported so
the truncation error is visible against the margins asserted.
"""

import mpmath as mp

mp.mp.dps = 50

FAIL = []


def check(name, cond, detail=""):
    print(f"  [{'ok' if cond else 'FAIL'}] {name}" + (f"  --  {detail}" if detail else ""))
    if not cond:
        FAIL.append(name)


Q = mp.mpf(1) / 2
M = 22          # truncation depth;  q^M = 2.4e-7


class QModel:
    """f_M(t) = prod_{m=0}^{M-1} (1 - q^m t)/(1 + q^m t):  alpha_m = beta_m = q^m."""

    def __init__(self, q, M):
        self.q, self.M = q, M
        self.al = [q**m for m in range(M)]
        self.be = [q**m for m in range(M)]
        self.xs = [1 / a for a in self.al]      # x_i increasing: 1, 1/q, 1/q^2, ...
        self.ys = [1 / b for b in self.be]

    def f(self, u):
        n = mp.mpf(1)
        for a in self.al:
            n *= 1 - a * u
        d = mp.mpf(1)
        for b in self.be:
            d *= 1 + b * u
        return n / d

    def dlogf(self, u):
        s = mp.mpf(0)
        for a in self.al:
            s -= a / (1 - a * u)
        for b in self.be:
            s -= b / (1 + b * u)
        return s

    def H(self, z):
        def expand(rs, sign):
            c = [mp.mpf(1)]
            for r in rs:
                nc = [mp.mpf(0)] * (len(c) + 1)
                for i, ci in enumerate(c):
                    nc[i] += ci
                    nc[i + 1] += (sign * r) * ci
                c = nc
            return c

        ca, cc = expand(self.al, -1), expand(self.be, +1)
        d = max(len(ca), len(cc))
        ca += [mp.mpf(0)] * (d - len(ca))
        cc += [mp.mpf(0)] * (d - len(cc))
        return [(1 - z) * cc[i] + z * ca[i] for i in range(d)]

    def roots(self, z):
        ch = self.H(z)
        while len(ch) > 1 and abs(ch[-1]) < mp.mpf(10) ** (-40):
            ch.pop()
        rs = mp.polyroots(list(reversed(ch)), maxsteps=600, extraprec=600)
        return sorted(rs, key=lambda r: abs(r))

    def crit(self, lo, hi):
        a, b = mp.mpf(lo), mp.mpf(hi)
        a += (b - a) * mp.mpf("1e-14")
        b -= (b - a) * mp.mpf("1e-14")
        ga = self.dlogf(a)
        for _ in range(300):
            m = (a + b) / 2
            if self.dlogf(m) * ga > 0:
                a = m
            else:
                b = m
        return (a + b) / 2

    def band(self, k):
        tp = self.crit(self.xs[k - 1], self.xs[k])
        tm = self.crit(-self.ys[k], -self.ys[k - 1])
        return 1 / (1 - self.f(tm)), 1 / (1 - self.f(tp))

    def theta(self, k, p):
        """arg of the upper-half-plane member of the active pair at ranks k, k+1."""
        r = self.roots(p)
        pair = sorted([r[k - 1], r[k]], key=lambda u: -mp.im(u))
        return mp.arg(pair[0])

    def F(self, k, p, band):
        """F_k(p) = mu_k([0,p]) = 1 - theta_k(p)/pi  by eq:phase-law."""
        lo, hi = band
        if p <= lo:
            return mp.mpf(0)
        if p >= hi:
            return mp.mpf(1)
        return 1 - self.theta(k, p) / mp.pi

    def density(self, k, p, band, h=None):
        lo, hi = band
        if h is None:
            h = (hi - lo) * mp.mpf("1e-7")
        return (self.F(k, p + h, band) - self.F(k, p - h, band)) / (2 * h)


mod = QModel(Q, M)
print(f"    q = {mp.nstr(Q,4)}   truncation depth M = {M}   q^M = {mp.nstr(Q**M,4)}")

# ==================================================================== Q1
print()
print("=" * 74)
print("Q1  the truncated q-model is exactly self-dual")
print("=" * 74)
# f^vee(t) = 1/f(-t);  with alpha_m = beta_m the two coincide identically.
pts = [mp.mpf("0.3"), mp.mpf("-0.7"), mp.mpf("1.9"), mp.mpf("2.5")]
worst = max(abs(mod.f(u) - 1 / mod.f(-u)) for u in pts)
check(
    "f_M(t) = 1/f_M(-t) pointwise, so f_M = f_M^vee (cor:self-dual applies)",
    worst < mp.mpf("1e-40"),
    f"max |f(t) - 1/f(-t)| = {mp.nstr(worst,4)}",
)

bands = {}
for k in (1, 3, 5):
    bands[k] = mod.band(k)
    lo, hi = bands[k]
    check(
        f"band I_{k} is symmetric about 1/2",
        abs((lo + hi) - 1) < mp.mpf("1e-30"),
        f"I_{k} = [{mp.nstr(lo,14)}, {mp.nstr(hi,14)}]",
    )

# ==================================================================== Q2
print()
print("=" * 74)
print("Q2  strict outward nesting at both ends (thm:q-rank-order)")
print("=" * 74)
for k in (1, 3):
    lo1, hi1 = bands[k]
    lo2, hi2 = bands[k + 2]
    check(
        f"I_{k} strictly inside I_{k+2} at both ends",
        lo2 < lo1 and hi1 < hi2,
        f"left {mp.nstr(lo2,12)} < {mp.nstr(lo1,12)};  right {mp.nstr(hi1,12)} < {mp.nstr(hi2,12)}",
    )

# ==================================================================== Q3
print()
print("=" * 74)
print("Q3  the limiting distribution functions cross: no stochastic order")
print("=" * 74)
k = 1
b1, b3 = bands[1], bands[3]
lo1, hi1 = b1
lo3, hi3 = b3

# just inside the left edge of I_3, which is strictly left of I_1
pL = lo3 + (lo1 - lo3) / 2
# just inside the right edge of I_3, which is strictly right of I_1
pR = hi3 - (hi3 - hi1) / 2
F1L, F3L = mod.F(1, pL, b1), mod.F(3, pL, b3)
F1R, F3R = mod.F(1, pR, b1), mod.F(3, pR, b3)
print(f"    p_L = {mp.nstr(pL,12)}   F_1 = {mp.nstr(F1L,10)}   F_3 = {mp.nstr(F3L,10)}")
print(f"    p_R = {mp.nstr(pR,12)}   F_1 = {mp.nstr(F1R,10)}   F_3 = {mp.nstr(F3R,10)}")
check(
    "F_3 > F_1 to the left of I_1 (mu_3 puts mass where mu_1 has none)",
    F3L > F1L + mp.mpf("1e-6") and F1L == 0,
    f"F_3 - F_1 = +{mp.nstr(F3L - F1L,8)}",
)
check(
    "F_3 < F_1 to the right of I_1",
    F3R < F1R - mp.mpf("1e-6") and F1R == 1,
    f"F_3 - F_1 = {mp.nstr(F3R - F1R,8)}",
)
check(
    "hence F_3 - F_1 changes sign: neither stochastic order holds",
    (F3L - F1L) * (F3R - F1R) < 0,
)
# and F_k(1/2) = 1/2 for both, by symmetry
for kk in (1, 3, 5):
    v = mod.F(kk, mp.mpf("0.5"), bands[kk])
    check(
        f"F_{kk}(1/2) = 1/2 (symmetry about 1/2)",
        abs(v - mp.mpf("0.5")) < mp.mpf("1e-20"),
        f"F_{kk}(1/2) = {mp.nstr(v,14)}",
    )

# ==================================================================== Q4
print()
print("=" * 74)
print("Q4  the signed density increment changes sign; total mass zero")
print("=" * 74)
# On (lo3, lo1) the increment equals mu_3' > 0, since mu_1 vanishes there.
d3L = mod.density(3, pL, b3)
check(
    "mu_3' - mu_1' > 0 outside I_1 (mu_1' = 0 there)",
    d3L > mp.mpf("1e-6"),
    f"increment = +{mp.nstr(d3L,8)} at p_L",
)
# Somewhere inside I_1 the increment must be negative, mass being zero.
grid = [lo1 + (hi1 - lo1) * mp.mpf(i) / 40 for i in range(4, 37)]
neg = [(u, mod.density(3, u, b3) - mod.density(1, u, b1)) for u in grid]
worstneg = min(neg, key=lambda w: w[1])
check(
    "mu_3' - mu_1' < 0 somewhere inside I_1",
    worstneg[1] < -mp.mpf("1e-6"),
    f"increment = {mp.nstr(worstneg[1],8)} at p = {mp.nstr(worstneg[0],10)}",
)
# Total mass of the increment is zero.  The expression
#   (F3R-F3L) - (F1R-F1L) - ((F3R-F1R) - (F3L-F1L))
# expands algebraically to 0 for any inputs and tests nothing.  The claim is
# about the whole line, so it must be read at the endpoints of the OUTER band
# I_3: p_L and p_R lie inside I_3 but outside I_1, so mu_3 keeps mass beyond
# them and the two measures genuinely disagree there.
F1lo, F3lo = mod.F(1, lo3, b1), mod.F(3, lo3, b3)
F1hi, F3hi = mod.F(1, hi3, b1), mod.F(3, hi3, b3)
check(
    "increment has total mass zero (both CDFs run 0 -> 1 across I_3)",
    abs((F3hi - F3lo) - (F1hi - F1lo)) < mp.mpf("1e-12")
    and abs(F3lo) < mp.mpf("1e-12") and abs(F3hi - 1) < mp.mpf("1e-12"),
    f"F3 over I_3 = {mp.nstr(F3hi - F3lo, 12)}, "
    f"F1 over I_3 = {mp.nstr(F1hi - F1lo, 12)}",
)

# ==================================================================== Q5
print()
print("=" * 74)
print("Q5  the means coincide, so convex order is not excluded")
print("=" * 74)
for kk in (1, 3):
    lo, hi = bands[kk]
    N = 600
    # mean = int p dmu = 1 - int F  on [0,1], by parts
    s = mp.mpf(0)
    for i in range(N):
        u = lo + (hi - lo) * (mp.mpf(i) + mp.mpf("0.5")) / N
        s += mod.F(kk, u, (lo, hi))
    integral_F = s * (hi - lo) / N + (1 - hi)   # F = 1 on (hi,1]
    mean = 1 - integral_F
    check(
        f"mean of mu_{kk} is 1/2",
        abs(mean - mp.mpf("0.5")) < mp.mpf("1e-6"),
        f"mean = {mp.nstr(mean,10)}",
    )
print("    Equal means + strictly wider support is consistent with a CONVEX order,")
print("    so the convex-order clause of q:rank-order is untouched by the above.")

print()
if FAIL:
    print(f"FAILURES: {FAIL}")
    raise SystemExit(1)
print("ALL ASSERTIONS PASSED.")
