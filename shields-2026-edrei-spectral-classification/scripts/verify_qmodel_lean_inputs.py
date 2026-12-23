#!/usr/bin/env python3
r"""Paper section 11 (Cross-rank increments and ordered subclasses) -- sec:increments.

The elementary inputs to thm:q-rank-order that are formalized in Lean
(EdreiClass/QModel.lean).  Everything here is an assert; exit 1 on failure.
verify_qmodel.py already checks the theorem itself (nesting eq:q-band-order,
stationary band, rate eq:q-rate); this file checks the SUB-statements that the
Lean development states, in exactly the form it states them, so a mismatch
between paper, script and formalization shows up here.

Notation of the proof of thm:q-rank-order:
  q = e^{-a},  s = sqrt(q) e^u,  A_m = (m+1/2) a,  ell(x) = log tanh(x/2),
  L_k(u) = sum_{m<k} ell(A_m+u) + sum_{m>=0} ell(A_m-u),
  M_{q,k} = max_{q<s<1} Phi_{q,k}(s) = max_{|u|<a/2} exp L_k(u),
  p_{q,k} = 1/(1+M_{q,k}),  I_k = [1-p_{q,k}, p_{q,k}].

Checks:
 L1 ell(x) < 0 on x>0, and the two derivative identities
      ell'(x) = 1/sinh x > 0,  ell''(x) = -cosh x/sinh^2 x < 0.
 L2 the parameter range q<s<1 is exactly |u| < a/2, and on it EVERY term of
    L_k is strictly negative -- both the finite block (needs A_m+u>0) and the
    reflected tail (needs A_m-u>0).  This is the honest domain hypothesis the
    Lean statement carries.
 L3 the rank recursion L_{k+2}(u) = L_k(u) + ell(A_k+u) + ell(A_{k+1}+u),
    hence L_{k+2} < L_k pointwise on the domain, hence M_{q,k+2} < M_{q,k}
    and p_{q,k+2} > p_{q,k}.
 L4 M_{q,k} < 1, so p_{q,k} > 1/2 and I_k = [1-p_{q,k}, p_{q,k}] is a genuine
    nonempty interval containing 1/2.  This is what makes I_k ( I_{k+2} a
    strict inclusion of intervals rather than of the empty set.
 L5 the maximizer u_k really lies in the open domain (-a/2, a/2), so the
    hypothesis of L2/L3 is not vacuous at the point where the max is attained.
 L6 ell(A_m) = log((1-q^{m+1/2})/(1+q^{m+1/2})), via tanh(x/2)=(1-e^{-x})/(1+e^{-x}).
 L7 self-duality of the truncated symbol: D^vee(z) = 1/D(-z) equals D(z) for
    D_N(z) = prod_{m<N} (1+q^m z)/(1-q^m z), at every truncation order N.
 L8 the q=1/2 Euler coefficients d_1..d_5 = 4, 8, 80/7, 96/7, 3264/217 from
    d_N = sum_{j+l=N} q^{j(j-1)/2}/((q;q)_j (q;q)_l), as exact rationals, and
    they are the Taylor coefficients of D_{1/2}(z).
 L9 the bound |ell(x)| <= 3 e^{-x} for e^{-x} <= 1/2 and the geometric identity
    e^{-(A_n-u)} = e^{u-a/2} q^n, which together make the reflected tail a
    convergent series dominated by 3 e^{u-a/2} q^n.
 L10 L_k'' < 0 on the domain and L_k' strictly decreasing, so L_k is strictly
    concave there and its maximizer is unique.
"""

import sys
from fractions import Fraction

import mpmath as mp
import sympy as sp

mp.mp.dps = 30
FAIL = []


def check(name, cond, detail=""):
    print(f"  [{'ok' if cond else 'FAIL'}] {name}" + (f"  --  {detail}" if detail else ""))
    if not cond:
        FAIL.append(name)


def fmt(x, d=12):
    return mp.nstr(x, d)


def ell(x):
    return mp.log(mp.tanh(x / 2))


def ell_acc(x):
    """ell without cancellation: log((1-t)/(1+t)) = log1p(-t) - log1p(t), t = e^{-x}.

    The naive form loses the sign entirely once x exceeds the working precision --
    tanh(x/2) rounds to 1 and the log to +0 -- so the sign checks use this route.
    """
    t = mp.exp(-x)
    return mp.log1p(-t) - mp.log1p(t)


def ellp(x):
    return 1 / mp.sinh(x)


def ellpp(x):
    return -mp.cosh(x) / mp.sinh(x) ** 2


def nodeA(a, m):
    return a * (m + mp.mpf(1) / 2)


def _Ntrunc(q):
    """Terms of the reflected tail are ~ -2 q^{m+1/2}; cut where that is negligible."""
    return int(mp.mpf(mp.mp.dps + 12) / (-mp.log10(q))) + 10


def Lk(u, q, k, N=None):
    a = -mp.log(q)
    N = N or _Ntrunc(q)
    return (mp.fsum(ell(nodeA(a, m) + u) for m in range(k))
            + mp.fsum(ell(nodeA(a, m) - u) for m in range(N)))


def Lkp(u, q, k, N=None):
    a = -mp.log(q)
    N = N or _Ntrunc(q)
    return (mp.fsum(ellp(nodeA(a, m) + u) for m in range(k))
            - mp.fsum(ellp(nodeA(a, m) - u) for m in range(N)))


def maximize(q, k):
    """Unique root of L_k' on (-a/2, a/2), found by bracketing.

    L_k' is strictly decreasing there, with L_k'(u) -> +inf as u -> -a/2 (the term
    1/sinh(A_0+u) blows up, k >= 1) and L_k'(u) -> -inf as u -> +a/2, so the
    endpoints bracket the root.
    """
    a = -mp.log(q)
    N = _Ntrunc(q)
    lo, hi = -a / 2 * mp.mpf('0.999999'), a / 2 * mp.mpf('0.999999')
    assert Lkp(lo, q, k, N) > 0 > Lkp(hi, q, k, N), f"no bracket at q={q}, k={k}"
    return mp.findroot(lambda u: Lkp(u, q, k, N), (lo, hi), solver='anderson',
                       tol=mp.mpf(10) ** (-40))


QS = [mp.mpf('0.3'), mp.mpf('0.5'), mp.mpf('0.7')]
QS_CHEAP = QS + [mp.mpf('0.9')]
KS = [1, 3, 5, 7]

print("=" * 78)
print("Lean-facing inputs to thm:q-rank-order  (EdreiClass/QModel.lean)")
print("=" * 78)

# ---------------------------------------------------------------- L1
print("\n-- L1  ell(x)=log tanh(x/2): sign and the two derivative identities --")
xx = sp.symbols('xx', positive=True)
ell_sym = sp.log(sp.tanh(xx / 2))
d1 = sp.simplify((sp.diff(ell_sym, xx) - 1 / sp.sinh(xx)).rewrite(sp.exp))
d2 = sp.simplify((sp.diff(ell_sym, xx, 2) + sp.cosh(xx) / sp.sinh(xx) ** 2).rewrite(sp.exp))
check("ell'(x) = 1/sinh x            (sympy, symbolic)", d1 == 0)
check("ell''(x) = -cosh x/sinh^2 x   (sympy, symbolic)", d2 == 0)

grid = [mp.mpf(g) for g in ('1e-6', '0.01', '0.1', '0.5', '1', '2', '5', '20', '60')]
check("ell(x) < 0 on x>0",
      all(ell_acc(g) < 0 for g in grid),
      "ell(60) = " + fmt(ell_acc(grid[-1]), 6) + "  (the naive form underflows to "
      + fmt(ell(grid[-1]), 6) + " at this precision)")
check("ell'(x) > 0 and ell''(x) < 0 on the grid",
      all(ellp(g) > 0 and ellpp(g) < 0 for g in grid))
check("mpmath autodiff agrees with the closed forms (18 digits)",
      all(abs(mp.diff(ell, g, 1) - ellp(g)) < mp.mpf(10) ** (-18)
          and abs(mp.diff(ell, g, 2) - ellpp(g)) < mp.mpf(10) ** (-18)
          for g in grid[1:-1]))

# ---------------------------------------------------------------- L2
print("\n-- L2  q<s<1  <=>  |u|<a/2, and every term of L_k is then negative --")
for q in QS_CHEAP:
    a = -mp.log(q)
    # s = sqrt(q) e^u ; u = -a/2 -> s = q ; u = +a/2 -> s = 1
    s_lo = mp.sqrt(q) * mp.e ** (-a / 2)
    s_hi = mp.sqrt(q) * mp.e ** (a / 2)
    check(f"q={fmt(q,3)}: u=-a/2 <-> s=q and u=+a/2 <-> s=1",
          abs(s_lo - q) < mp.mpf(10) ** (-25) and abs(s_hi - 1) < mp.mpf(10) ** (-25),
          f"s(-a/2)={fmt(s_lo,8)}  s(+a/2)={fmt(s_hi,8)}")
    # on |u|<a/2 every A_m +- u is > 0, since A_0 = a/2 is the smallest node
    us = [(-a / 2) * mp.mpf(r) for r in ('0.999', '0.9', '0.5', '0')] + \
         [(a / 2) * mp.mpf(r) for r in ('0.5', '0.9', '0.999')]
    args = [nodeA(a, m) + sgn * u for u in us for m in range(120) for sgn in (1, -1)]
    check(f"q={fmt(q,3)}: |u|<a/2  =>  A_m+u>0 and A_m-u>0 for all m",
          all(x > 0 for x in args), "smallest node A_0 = a/2 = " + fmt(a / 2, 8))
    terms = [ell_acc(x) for x in args]
    check(f"q={fmt(q,3)}: hence every term of L_k is < 0 on |u|<a/2",
          all(t < 0 for t in terms),
          "largest term over the sweep: " + fmt(max(terms), 6))

# ---------------------------------------------------------------- L3
print("\n-- L3  rank recursion, pointwise decrease, M and p monotonicity --")
PTAB = {}
for q in QS:
    a = -mp.log(q)
    us = [(-a / 2) * mp.mpf(r) for r in ('0.9', '0.5')] + [mp.mpf(0)] + \
         [(a / 2) * mp.mpf(r) for r in ('0.5', '0.9')]
    rec_err = max(abs(Lk(u, q, k + 2) - (Lk(u, q, k) + ell(nodeA(a, k) + u)
                                         + ell(nodeA(a, k + 1) + u)))
                  for u in us for k in KS)
    check(f"q={fmt(q,3)}: L_{{k+2}}(u) = L_k(u) + ell(A_k+u) + ell(A_{{k+1}}+u)",
          rec_err < mp.mpf(10) ** (-25), "max residual " + fmt(rec_err, 4))
    check(f"q={fmt(q,3)}: L_{{k+2}} < L_k pointwise on the domain",
          all(Lk(u, q, k + 2) < Lk(u, q, k) for u in us for k in KS))
    Ms = {k: mp.exp(Lk(maximize(q, k), q, k)) for k in KS + [9]}
    check(f"q={fmt(q,3)}: M_{{q,k+2}} < M_{{q,k}}",
          all(Ms[k + 2] < Ms[k] for k in KS),
          "  ".join(f"M{k}={fmt(Ms[k],10)}" for k in KS + [9]))
    ps = {k: 1 / (1 + Ms[k]) for k in Ms}
    check(f"q={fmt(q,3)}: p_{{q,k+2}} > p_{{q,k}}  (p=1/(1+M) strictly decreasing)",
          all(ps[k + 2] > ps[k] for k in KS),
          "  ".join(f"p{k}={fmt(ps[k],12)}" for k in KS + [9]))
    check(f"q={fmt(q,3)}: I_k=[1-p_k,p_k] strictly nested outward at BOTH ends",
          all(ps[k + 2] > ps[k] and 1 - ps[k + 2] < 1 - ps[k] for k in KS))
    PTAB[q] = (Ms, ps)

# ---------------------------------------------------------------- L4
print("\n-- L4  M_{q,k} < 1, hence p_{q,k} > 1/2 and 1/2 in I_k --")
for q in QS:
    Ms, ps = PTAB[q]
    check(f"q={fmt(q,3)}: M_{{q,k}} < 1 for k=1,3,5,7,9",
          all(Ms[k] < 1 for k in Ms), "max M = " + fmt(max(Ms.values()), 12))
    check(f"q={fmt(q,3)}: p_{{q,k}} > 1/2, so 1-p_{{q,k}} < p_{{q,k}}",
          all(ps[k] > mp.mpf(1) / 2 for k in ps), "min p = " + fmt(min(ps.values()), 12))

# ---------------------------------------------------------------- L5
print("\n-- L5  the maximizer u_k lies in the open domain (-a/2, a/2) --")
for q in QS:
    a = -mp.log(q)
    uks = {k: maximize(q, k) for k in KS}
    check(f"q={fmt(q,3)}: u_k in (-a/2, a/2) for k=1,3,5,7, and u_k < 0",
          all(-a / 2 < u < 0 for u in uks.values()),
          f"a/2={fmt(a/2,8)}  " + "  ".join(f"u{k}={fmt(uks[k],8)}" for k in KS))

# ---------------------------------------------------------------- L6
print("\n-- L6  ell(A_m) = log((1-q^{m+1/2})/(1+q^{m+1/2})) --")
th = sp.simplify((sp.tanh(xx / 2) - (1 - sp.exp(-xx)) / (1 + sp.exp(-xx))).rewrite(sp.exp))
check("tanh(x/2) = (1-e^{-x})/(1+e^{-x})   (sympy, symbolic)", sp.simplify(th) == 0)
for q in QS_CHEAP:
    a = -mp.log(q)
    errs = []
    for m in range(12):
        qh = q ** (m + mp.mpf(1) / 2)
        errs.append(abs(ell(nodeA(a, m)) - mp.log((1 - qh) / (1 + qh))))
        errs.append(abs(mp.e ** (-nodeA(a, m)) - qh))
    check(f"q={fmt(q,3)}: ell(A_m) closed form and e^{{-A_m}} = q^{{m+1/2}}, m<12",
          max(errs) < mp.mpf(10) ** (-25), "max error " + fmt(max(errs), 4))

# ---------------------------------------------------------------- L7
print("\n-- L7  self-duality of the truncated symbol: D^vee = D --")


def DN(q, N, z):
    return mp.fprod((1 + q ** m * z) / (1 - q ** m * z) for m in range(N))


for q in QS_CHEAP:
    errs = [abs(1 / DN(q, N, -z) - DN(q, N, z))
            for N in (1, 2, 3, 5, 8)
            for z in (mp.mpf('0.1'), mp.mpf('-0.37'), mp.mpf('0.9') * q, mp.mpf('2.5'))]
    check(f"q={fmt(q,3)}: 1/D_N(-z) = D_N(z) at every tested (N,z)",
          max(errs) < mp.mpf(10) ** (-25), "max error " + fmt(max(errs), 4))

# ---------------------------------------------------------------- L8
print("\n-- L8  Euler coefficients of D_q at q=1/2 (exact rationals) --")


def qpoch(q, n):
    out = Fraction(1)
    for i in range(n):
        out *= 1 - q ** (i + 1)
    return out


def eulerD(q, N):
    return sum(q ** (j * (j - 1) // 2) / (qpoch(q, j) * qpoch(q, N - j))
               for j in range(N + 1))


QH = Fraction(1, 2)
EXPECTED = {1: Fraction(4), 2: Fraction(8), 3: Fraction(80, 7),
            4: Fraction(96, 7), 5: Fraction(3264, 217)}
for N in sorted(EXPECTED):
    got = eulerD(QH, N)
    check(f"d_{N} = {EXPECTED[N]}", got == EXPECTED[N], f"computed {got}")

check("q^{j(j-1)/2} exponent = binomial(j,2) for j<=8, the form used in Lean",
      all(j * (j - 1) // 2 == sp.binomial(j, 2) for j in range(9)))


def series_mul(A, B, K):
    return [sum(A[i] * B[n - i] for i in range(n + 1)) for n in range(K + 1)]


def taylor_D(q, M, K):
    """Exact Taylor coefficients of prod_{m<M} (1+q^m z)/(1-q^m z) to order K."""
    out = [Fraction(1)] + [Fraction(0)] * K
    for m in range(M):
        c = q ** m
        num = [Fraction(1), c] + [Fraction(0)] * (K - 1)          # 1 + c z
        inv = [c ** n for n in range(K + 1)]                      # 1/(1 - c z)
        out = series_mul(out, series_mul(num, inv, K), K)
    return out


# The M-factor truncation of the product has Taylor coefficients that only
# converge to d_N -- e.g. the z-coefficient is 2(1-q^M)/(1-q) = 4 - 2^{2-M} at
# q = 1/2, never exactly 4 -- so the assertion is convergence, not equality.
errs = {M: max(abs(taylor_D(QH, M, 5)[N] - EXPECTED[N]) for N in EXPECTED)
        for M in (10, 20, 40, 80)}
check("Taylor coefficients of the M-factor truncation of D_{1/2}(z) converge to d_1..d_5",
      all(errs[b] < errs[a] for a, b in ((10, 20), (20, 40), (40, 80)))
      and errs[80] < Fraction(1, 2 ** 70),
      "max |coeff - d_N| at M=10,20,40,80: "
      + ", ".join(f"{float(errs[M]):.3e}" for M in (10, 20, 40, 80)))
check("at M=80 the truncated coefficients round to d_1..d_5",
      all(abs(taylor_D(QH, 80, 5)[N] - EXPECTED[N]) < Fraction(1, 2 ** 70)
          for N in EXPECTED),
      "d_N = " + ", ".join(str(EXPECTED[N]) for N in sorted(EXPECTED)))

# ---------------------------------------------------------------- L9
print("\n-- L9  the reflected tail converges: |ell(x)| <= 3 e^{-x} once e^{-x} <= 1/2 --")
# ell(x) = log((1-t)/(1+t)) with t = e^{-x}; log(1+t) <= t and -log(1-t) <= 2t on
# t <= 1/2, so |ell(x)| <= 3t.  The constant 3 is what the Lean bound asserts; the
# true ratio |ell|/t tends to 2, so the bound has room but is not slack enough to
# survive a smaller constant at t = 1/2.
tgrid = [mp.mpf(10) ** (-e) for e in range(1, 26)] + \
        [mp.mpf(r) for r in ('0.5', '0.4', '0.25', '0.1', '0.02')]
ratios = [abs(ell_acc(-mp.log(t))) / t for t in tgrid]
check("|ell(x)| <= 3 e^{-x} for e^{-x} <= 1/2", all(r <= 3 for r in ratios),
      "max |ell|/t over the grid = " + fmt(max(ratios), 10)
      + " at t = " + fmt(tgrid[int(mp.floor(ratios.index(max(ratios))))], 4))
# The ratio |ell|/t decreases to 2 as t -> 0 (|ell| = 2 artanh t = 2t + 2t^3/3 + ...),
# so 3 is not slack by an order of magnitude.  It IS slack enough that the sufficient
# condition t <= 1/2 is not sharp: the bound survives to t* ~ 0.8625, and only fails
# as t -> 1.  That failure is why the hypothesis exists at all.
check("the constant 3 is not slack: max |ell|/t = 2.197 at t = 1/2, ratio -> 2 as t -> 0",
      mp.mpf('2.19') < max(ratios) <= 3 and abs(min(ratios) - 2) < mp.mpf(10) ** (-20),
      "max = " + fmt(max(ratios), 10) + ", min = " + fmt(min(ratios), 10))
tstar = mp.findroot(lambda t: 2 * mp.atanh(t) - 3 * t,
                    (mp.mpf('0.5'), mp.mpf('0.99')), solver='bisect')
check("the bound |ell(x)| <= 3 e^{-x} genuinely fails for t = e^{-x} near 1",
      abs(ell_acc(-mp.log(mp.mpf('0.95')))) > 3 * mp.mpf('0.95')
      and mp.mpf('0.5') < tstar < 1,
      "it holds exactly on t <= t* = " + fmt(tstar, 10) + ", so t <= 1/2 is sufficient "
      "but not sharp")

violating = []   # (q, u, indices) where an EXCLUDED low index does break the bound
for q in QS_CHEAP:
    a = -mp.log(q)
    us = [(-a / 2) * mp.mpf('0.9'), mp.mpf(0), (a / 2) * mp.mpf('0.9')]
    errs = [abs(mp.e ** (-(nodeA(a, n) - u)) - mp.e ** (u - a / 2) * q ** n)
            for u in us for n in range(30)]
    check(f"q={fmt(q,3)}: e^{{-(A_n-u)}} = e^{{u-a/2}} q^n", max(errs) < mp.mpf(10) ** (-25),
          "max error " + fmt(max(errs), 4))
    # The termwise bound holds only where e^{-(A_m-u)} <= 1/2, which is an UP-SET of
    # indices, so the majorant argument dominates a tail and not the whole series.
    # That is why the Lean proof goes through Summable.of_norm_bounded_eventually_nat
    # rather than a bound valid at every index: the exclusion is not cosmetic.
    for u in us:
        N = _Ntrunc(q)
        small = [m for m in range(N) if mp.e ** (-(nodeA(a, m) - u)) <= mp.mpf(1) / 2]
        m0 = min(small)
        check(f"q={fmt(q,3)}, u={fmt(u,4)}: the indices with e^{{-(A_m-u)}}<=1/2 are m>={m0}",
              small == list(range(m0, N)))
        check(f"q={fmt(q,3)}, u={fmt(u,4)}: |ell(A_m-u)| <= 3 e^{{-(A_m-u)}} for m>={m0}",
              all(abs(ell_acc(nodeA(a, m) - u)) <= 3 * mp.e ** (-(nodeA(a, m) - u))
                  for m in small))
        tail = mp.fsum(ell_acc(nodeA(a, m) - u) for m in small)
        maj = 3 * mp.e ** (u - a / 2) * q ** m0 / (1 - q)
        check(f"q={fmt(q,3)}, u={fmt(u,4)}: |sum_{{m>={m0}}} ell(A_m-u)| <= 3 e^{{u-a/2}}q^{m0}/(1-q)",
              abs(tail) <= maj, f"|tail|={fmt(abs(tail),10)}  majorant={fmt(maj,10)}")
        if m0 > 0:
            bad = [m for m in range(m0)
                   if abs(ell_acc(nodeA(a, m) - u)) > 3 * mp.e ** (-(nodeA(a, m) - u))]
            if bad:
                violating.append((q, u, bad))

# Whether an EXCLUDED index actually breaks the bound varies with (q,u): the cut
# e^{-x} <= 1/2 is sufficient, not necessary, and it is slack up to t* ~ 0.8625.
# What the majorant argument cannot do is dispense with the cut altogether, and
# that is what these cases witness.
print("  (q, u) whose excluded low indices do break the termwise bound:")
for q, u, bad in violating:
    print(f"    q={fmt(q,3)}  u={fmt(u,4)}  indices {bad}")
check("at least one (q,u) in the sweep has a low index that breaks the bound, so the "
      "restriction to an up-set of indices is load-bearing",
      violating != [])

# ---------------------------------------------------------------- L10
print("\n-- L10  strict concavity of L_k and uniqueness of its maximizer --")
for q in QS:
    a = -mp.log(q)
    N = _Ntrunc(q)

    def Lkpp(u, q=q, k=1, N=N, a=a):
        return (mp.fsum(ellpp(nodeA(a, m) + u) for m in range(k))
                + mp.fsum(ellpp(nodeA(a, m) - u) for m in range(N)))

    us = [(-a / 2) * mp.mpf(r) for r in ('0.99', '0.5')] + [mp.mpf(0)] + \
         [(a / 2) * mp.mpf(r) for r in ('0.5', '0.99')]
    check(f"q={fmt(q,3)}: L_k''(u) < 0 on the domain for k=1,3,5,7",
          all(Lkpp(u, k=k) < 0 for u in us for k in KS),
          "max L_k'' over the sweep = " + fmt(max(Lkpp(u, k=k) for u in us for k in KS), 6))
    check(f"q={fmt(q,3)}: L_k' is strictly decreasing, so the maximizer is unique",
          all(Lkp(us[i + 1], q, k, N) < Lkp(us[i], q, k, N)
              for i in range(len(us) - 1) for k in KS))

# ---------------------------------------------------------------- done
print("\n" + "=" * 78)
if FAIL:
    print(f"FAILURES ({len(FAIL)}): " + "; ".join(FAIL))
    sys.exit(1)
print("ALL CHECKS PASSED")
