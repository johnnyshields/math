#!/usr/bin/env python3
r"""Paper section 9 (Generic bi-infinite bands and two sinc edges) -- sec:bands.

fig:band-sinc; thm:compact-band, thm:two-sinc, cor:phase-density.

Checks that every claim fig:band-sinc draws is the claim the theorems make, and
emits the plotted coordinates.  Run with --emit to print the pgfplots blocks.

Model: the self-dual geometric q-Edrei symbol at q = 1/2 (thm:q-rank-order),

    D_q(z) = prod_{m>=0} (1 + q^m z)/(1 - q^m z),   f(t) = D_q(-t) = A(t)/C(t),

at exterior rank k = 3.  Taylor coefficients are exact by Euler's identities, as
in verify_appC_cross_rank_certificate.py; the level-root polynomial uses the same
identities, which make H_p a ~25-term series at full precision:

    H_p(t) = (1-p)C(t) + pA(t) = sum_j q^{j(j-1)/2} t^j/(q;q)_j * e_j(p),
    e_j = 1 (j even),  e_j = 1 - 2p (j odd),

since A and C share |coefficient| and differ by (-1)^j.

Checks, each an assert:

  (A) lem:rank-critical-points -- tau_{3,+} in (x_3, x_4) = (4, 8) and
      tau_{3,-} in (-y_4, -y_3) = (-8, -4).
  (B) Self-duality -- p_{3,-} + p_{3,+} = 1 and C_{3,-} = C_{3,+} > 0, the two
      edge constants of eq:Cpm being exchanged by duality.
  (C) thm:sturm / thm:compact-band -- P_{n,3} has degree n-3 with n-3 simple
      real zeros, every one STRICTLY inside [p_{3,-}, p_{3,+}].
  (D) eq:upper-monotone -- rho_{n,1} is strictly increasing in n.  This is
      monotone expansion of the finite hull, NOT interlacing: no cross-rank
      interlacing holds (thm:q-rank-order, prop:app-cross-rank).
  (E) eq:root-upper -- (n+beta_{3,+})^2/C_{3,+} * (p_{3,+} - rho_{n,j}) -> j^2,
      with the residual falling by ~4 when n doubles (the O(n^{-4}) term against
      an O(n^{-2}) leading scale).
  (F) eq:sinc-upper -- cD_{n,3}(p_{3,+} - lambda/n^2)/cD_{n,3}(p_{3,+})
      -> sinc(pi sqrt(lambda/C_{3,+})).  Checked on lambda in [0,1] only, and
      that window is the honest one: convergence here is O(1/n) and the edge
      shift makes it slow.  eq:sinc-upper normalizes by n^2 while eq:root-upper
      puts the zeros at j^2 C/(n+beta)^2, so the two scales differ by
      (n/(n+beta))^2, which is 1.50 at n=20 and still 1.13 at n=60.  Out at
      lambda = 6 the finite envelope is an order of magnitude above sinc's and
      the profiles do not resemble it.  This is why fig:band-sinc plots the
      root lattice of eq:root-upper rather than the determinant profile: the
      profile is a true limit that is not yet visible at any degree reachable
      with exact arithmetic over QQ.  Verified not to be a precision artifact:
      the values are identical at 120, 250 and 400 digits.
  (G) cor:phase-density -- the normalized counting function
      N_n([p, p_{3,+}])/(n-3) converges to vartheta_3(p)/pi, and the total mass
      is 1.
  (H) eq:density-upper -- mu'(p) ~ (p_{3,+} - p)^{-1/2}/(2 sqrt(C_{3,+})).

Everything is mpmath at high precision: P_{60,3} is formed exactly over QQ and
its roots need dps ~ 120, float64 returning complex roots outside the band.
"""
import sys
from fractions import Fraction
from mpmath import (mp, mpf, mpc, polyroots, findroot, factorial, fabs, arg,
                    sqrt, pi, sin, cos, nstr)

mp.dps = 50
Q = mpf(1) / 2
QF = Fraction(1, 2)
K = 3
NS = (20, 40, 60)
JTOP = 34            # q^{j(j-1)/2} < 1e-160 beyond this at q = 1/2
MTRUNC = 200
DPS_ROOTS = 120      # P_{60,3} needs this; see the module docstring


# ------------------------------------------------------------ exact d_n ------
_QPOCH = [Fraction(1)]


def qpoch(n):
    # (q;q)_n at q = 1/2, built once and kept.  Recomputing it inside d_exact
    # makes the coefficient table cubic in big-rational gcds, which dominates
    # the runtime of the whole script.
    while len(_QPOCH) <= n:
        _QPOCH.append(_QPOCH[-1] * (1 - QF ** len(_QPOCH)))
    return _QPOCH[n]


def d_exact(N):
    qpoch(N)
    return sum((QF ** (j * (j - 1) // 2) / (qpoch(j) * qpoch(N - j))
                for j in range(N + 1)), Fraction(0))


DS = [Fraction(1)] + [d_exact(N) for N in range(1, max(NS) + 6)]
assert DS[1:6] == [Fraction(4), Fraction(8), Fraction(80, 7),
                   Fraction(96, 7), Fraction(3264, 217)], "Euler d_n disagree"

QP = [mpf(1)]
for _i in range(1, JTOP + 2):
    QP.append(QP[-1] * (1 - Q ** _i))


# ------------------------------------------------ f, its log-derivatives -----
def f(t):
    r = mpc(1) if isinstance(t, mpc) else mpf(1)
    for m in range(MTRUNC):
        qm = Q ** m
        r *= (1 - qm * t) / (1 + qm * t)
    return r


def dlog(t, order):
    r"""(log f)^(order); (d/dt)^r log(1 -+ a t) gives the two signed sums."""
    s = mpc(0) if isinstance(t, mpc) else mpf(0)
    for m in range(MTRUNC):
        qm = Q ** m
        s += qm ** order / (1 - qm * t) ** order \
            + (-1) ** (order - 1) * qm ** order / (1 + qm * t) ** order
    return -factorial(order - 1) * s


def fder(t, order):
    L1 = dlog(t, 1)
    F = f(t)
    if order == 1:
        return F * L1
    L2 = dlog(t, 2)
    if order == 2:
        return F * (L2 + L1 ** 2)
    L3 = dlog(t, 3)
    return F * (L3 + 3 * L1 * L2 + L1 ** 3)


# ------------------------------------------------------------ level roots ----
_RC = {}


def level_roots(p, nwant=K + 3):
    key = nstr(p, 30)
    if key not in _RC:
        c = [Q ** (j * (j - 1) // 2) / QP[j] * (1 if j % 2 == 0 else 1 - 2 * p)
             for j in range(JTOP)]
        while len(c) > 1 and c[-1] == 0:
            c.pop()
        _RC[key] = sorted(polyroots(list(reversed(c)), maxsteps=500,
                                    extraprec=800), key=fabs)
    return _RC[key][:nwant]


def active_pair(p, k=K):
    a, b = level_roots(p, k + 1)[k - 1:k + 1]
    return (a, b) if a.imag >= b.imag else (b, a)


def theta(p, k=K):
    """vartheta_k(p) = arg zeta_k(p), the upper member of the active pair."""
    return arg(active_pair(p, k)[0])


def density(p, k=K):
    """mu'_{f,k} = -vartheta_k'/pi = Im R/(pi p(1-p)|R|^2), R = -z f'/f."""
    z = active_pair(p, k)[0]
    Rz = -z * dlog(z, 1)
    return Rz.imag / (pi * p * (1 - p) * fabs(Rz) ** 2)


def critical(k=K):
    lo, hi = Q ** -(k - 1), Q ** -k
    tp = findroot(lambda t: fder(t, 1), (lo * mpf('1.02'), hi * mpf('0.98')),
                  solver='anderson', tol=mpf(10) ** -45)
    tm = findroot(lambda t: fder(t, 1), (-hi * mpf('0.98'), -lo * mpf('1.02')),
                  solver='anderson', tol=mpf(10) ** -45)
    return tp, tm


def band(k=K):
    tp, tm = critical(k)
    return 1 / (1 - f(tp)), 1 / (1 - f(tm)), tp, tm


def edge_constants(k=K):
    pp, pm, tp, tm = band(k)
    Cp = pi ** 2 / 2 * pp ** 2 * fder(tp, 2) * tp ** 2
    Cm = -pi ** 2 / 2 * pm ** 2 * fder(tm, 2) * tm ** 2
    s = sum(1 / (tp - t) for t in level_roots(pp, k + 1)[:k - 1])
    bp = k + tp * fder(tp, 3) / (3 * fder(tp, 2)) - 2 * tp * s
    return Cp, Cm, bp


# ------------------------------------------------- exact P_{n,k} over QQ -----
def _mul(a, b):
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[i + j] += x * y
    return out


def _add(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else Fraction(0))
            + (b[i] if i < len(b) else Fraction(0)) for i in range(n)]


def Bpolys(nmax):
    """B_n(p) = p sum_{j=1}^n (-1)^{j+1} d_j B_{n-j},  B_0 = 1."""
    B = [[Fraction(1)]]
    for n in range(1, nmax + 1):
        acc = [Fraction(0)]
        for j in range(1, n + 1):
            acc = _add(acc, [(-1) ** (j + 1) * DS[j] * x for x in B[n - j]])
        B.append([Fraction(0)] + acc)
    return B


_PC = {}


def Pnk(n, B, k=K):
    """P_{n,k} = det[B_{n-i+j}]_{i,j=1..k}/p^k   (eq:dualJT-main, eq:Pnk)."""
    if (n, k) in _PC:
        return _PC[(n, k)]
    M = [[B[n - i + j] for j in range(1, k + 1)] for i in range(1, k + 1)]
    det = [Fraction(0)]
    for s, (a, b, c) in ((1, (0, 1, 2)), (1, (1, 2, 0)), (1, (2, 0, 1)),
                         (-1, (0, 2, 1)), (-1, (2, 1, 0)), (-1, (1, 0, 2))):
        term = _mul(_mul(M[0][a], M[1][b]), M[2][c])
        det = _add(det, [s * x for x in term])
    assert all(det[i] == 0 for i in range(k)), "cD_{n,k} not divisible by p^k"
    out = det[k:]
    while out and out[-1] == 0:
        out.pop()
    _PC[(n, k)] = out
    return out


_MC = {}


def as_mpf(poly, dps):
    """Coefficients as mpf at the given precision, converted once and cached.

    The rationals here carry thousand-digit numerators; converting them inside
    the evaluation loop dominates the runtime.
    """
    key = (id(poly), dps)
    if key not in _MC:
        old = mp.dps
        mp.dps = dps
        _MC[key] = [mpf(c.numerator) / mpf(c.denominator) for c in poly]
        mp.dps = old
    return _MC[key]


def horner(coeffs, x):
    s = mpf(0)
    for c in reversed(coeffs):
        s = s * x + c
    return s


def zeros_of(poly):
    old = mp.dps
    mp.dps = DPS_ROOTS
    c = as_mpf(poly, DPS_ROOTS)
    r = polyroots(list(reversed(c)), maxsteps=4000, extraprec=6000)
    mp.dps = old
    return sorted((+z.real for z in r), reverse=True), r


def sinc(x):
    return mpf(1) if x == 0 else sin(x) / x


# ------------------------------------------------------------------ main ----
def main(emit=False):
    pp, pm, tp, tm = band()
    Cp, Cm, bp = edge_constants()

    # (A) lem:rank-critical-points
    assert 4 < tp < 8, tp
    assert -8 < tm < -4, tm
    # (B) self-duality
    assert fabs(pp + pm - 1) < mpf(10) ** -35, pp + pm
    assert Cp > 0 and Cm > 0 and fabs(Cp - Cm) < mpf(10) ** -30
    print(f"(A,B) tau_+={nstr(tp,12)}  p_+={nstr(pp,14)}  "
          f"C_+={nstr(Cp,12)}  beta_+={nstr(bp,12)}")
    print(f"      p_-+p_+ = {nstr(pp+pm,6)},  C_- = C_+ (duality exchanges them)")

    B = Bpolys(max(NS) + 5)
    rho = {}
    for n in NS:
        poly = Pnk(n, B)
        assert len(poly) - 1 == n - K, (n, len(poly) - 1)
        rr, raw = zeros_of(poly)
        # (C) thm:sturm / thm:compact-band
        assert len(rr) == n - K
        assert all(fabs(z.imag) < mpf(10) ** -40 for z in raw), n
        assert all(pm < z < pp for z in rr), n
        assert all(rr[i] - rr[i + 1] > mpf(10) ** -30 for i in range(len(rr) - 1))
        rho[n] = rr
        print(f"(C)   n={n:3d}: {len(rr)} simple real zeros, all strictly in the band")

    # (D) eq:upper-monotone and eq:lower-monotone.  rho[n] is sorted DESCENDING,
    # so rho[n][j-1] is rho_{n,j} (upper end) and rho[n][-j] is
    # rho_{n,n-k+1-j} (lower end).  The theorem states both for each fixed j.
    NJ = 3
    for a, b in zip(NS, NS[1:]):
        for j in range(1, NJ + 1):
            assert rho[b][j - 1] > rho[a][j - 1], ("eq:upper-monotone", a, b, j)
            assert rho[b][-j] < rho[a][-j], ("eq:lower-monotone", a, b, j)
    print(f"(D)   rho_(n,j) increasing and rho_(n,n-k+1-j) decreasing in n, "
          f"j=1..{NJ} (monotone hull expansion at BOTH ends)")

    # (E) eq:root-upper
    print("(E)   (n+beta)^2/C * (p_+ - rho_{n,j})  vs  j^2:")
    resid = {}
    for n in NS:
        sc = (n + bp) ** 2 / Cp
        vals = [sc * (pp - rho[n][j - 1]) for j in range(1, 6)]
        resid[n] = [fabs(v - j * j) for j, v in enumerate(vals, 1)]
        print("        n=%3d  " % n
              + "  ".join("j=%d:%s" % (j, nstr(v, 8)) for j, v in enumerate(vals, 1)))
    # eq:root-upper carries an O(n^{-4}) ABSOLUTE error against a scale of
    # order n^2, so the residual plotted here must fall like n^{-2}.  Test that
    # rate, per j, rather than a bare "it shrinks": a fixed shrink factor
    # silently encodes the spacing of NS and would pass on any decreasing
    # sequence.
    for a, b in zip(NS, NS[1:]):
        want = (mpf(b) / a) ** 2
        for j in range(5):
            got = resid[a][j] / resid[b][j]
            assert got > mpf('0.8') * want, (a, b, j + 1, got, want)
        print("        n=%d->%d: residual ratio %s per j (n^{-2} predicts %s)"
              % (a, b, nstr(resid[a][4] / resid[b][4], 4), nstr(want, 4)))
    assert resid[NS[-1]][0] < mpf('0.01'), resid[NS[-1]][0]

    # (E') eq:root-lower.  beta_{k,-}^f = beta_{k,+}^{f^vee}, and D_q is
    # self-dual, so beta_- = beta_+ here; that identity is itself asserted below
    # via the residual collapsing at the same rate with the same shift.
    print("(E')  (n+beta)^2/C_- * (rho_{n,n-k+1-j} - p_-)  vs  j^2:")
    residm = {}
    for n in NS:
        sc = (n + bp) ** 2 / Cm
        vals = [sc * (rho[n][-j] - pm) for j in range(1, 6)]
        residm[n] = [fabs(v - j * j) for j, v in enumerate(vals, 1)]
        print("        n=%3d  " % n
              + "  ".join("j=%d:%s" % (j, nstr(v, 8)) for j, v in enumerate(vals, 1)))
    for a, b in zip(NS, NS[1:]):
        want = (mpf(b) / a) ** 2
        for j in range(5):
            got = residm[a][j] / residm[b][j]
            assert got > mpf('0.8') * want, ("eq:root-lower", a, b, j + 1, got, want)
        print("        n=%d->%d: residual ratio %s per j (n^{-2} predicts %s)"
              % (a, b, nstr(residm[a][4] / residm[b][4], 4), nstr(want, 4)))
    assert residm[NS[-1]][0] < mpf('0.01'), residm[NS[-1]][0]

    # (F) eq:sinc-upper
    print("(F)   sup |cD_{n,3}(p_+ - lam/n^2)/cD_{n,3}(p_+) - sinc(pi sqrt(lam/C_+))|"
          "  on lam in [0,1]:")
    lam_grid = [mpf(i) / 40 for i in range(41)]
    # eq:sinc-upper/lower are stated for COMPLEX lambda -- that is precisely what
    # the analytic normal form eq:edge-analytic buys over the real divided-sine
    # form, whose |A|, log|R_+| and arg A cannot be continued.  lambda -> sinc(pi
    # sqrt(lambda/C)) is entire (sinc is even), so the complex samples are on the
    # same footing as the real ones.
    # "locally uniformly" is a statement on COMPACT sets, and the rate degrades
    # with |lambda|; this box is where O(1/n) is already visible at n <= 60.
    lam_cplx = [mpc(mpf(i) / 20, mpf(j) / 20)
                for i in range(-2, 3) for j in (-2, -1, 1, 2)]
    err = {}
    errc = {}
    errm = {}
    old = mp.dps
    mp.dps = DPS_ROOTS
    for n in NS:
        coef = as_mpf(Pnk(n, B), DPS_ROOTS)
        def cD(x, coef=coef):
            return x ** K * horner(coef, x)
        base = cD(pp)
        basem = cD(pm)
        # eq:sinc-upper/lower are stated "for all n large enough that
        # cD_{n,k}(p_{k,pm}) != 0".  A hit on a zero would divide by zero rather
        # than fail informatively.  The floor is relative to the working
        # precision, not absolute: cD(p_pm) itself decays like R^{-n}
        # (4e-15 -> 2.6e-55 across n = 20..60), so an absolute bound would
        # reject perfectly well-resolved values.
        floor = mpf(10) ** -(DPS_ROOTS - 20)
        assert fabs(base) > floor, ("cD vanishes at p_+", n, nstr(base, 6))
        assert fabs(basem) > floor, ("cD vanishes at p_-", n, nstr(basem, 6))
        e = mpf(0)
        for lam in lam_grid:
            got = cD(pp - lam / mpf(n) ** 2) / base
            want = sinc(pi * sqrt(lam / Cp))
            e = max(e, fabs(got - want))
        err[n] = e
        # eq:sinc-upper at complex lambda
        ec = mpf(0)
        for lam in lam_cplx:
            got = cD(pp - lam / mpf(n) ** 2) / base
            want = sinc(pi * sqrt(lam / Cp))
            ec = max(ec, fabs(got - want))
        errc[n] = ec
        # eq:sinc-lower: the mirror at the lower edge, p_- + lam/n^2
        em = mpf(0)
        for lam in lam_grid:
            got = cD(pm + lam / mpf(n) ** 2) / basem
            want = sinc(pi * sqrt(lam / Cm))
            em = max(em, fabs(got - want))
        errm[n] = em
        print("        n=%3d  sup err = %s  (complex lam: %s)  "
              "lower edge: %s" % (n, nstr(e, 8), nstr(ec, 8), nstr(em, 8)))
    mp.dps = old
    # thm:two-sinc claims a LIMIT, and the profile is normalized by n^2 while the
    # zeros sit at scale (n+beta)^2, so the error is O(1/n).  Assert that rate --
    # a bare "it decreases" would pass on any decaying sequence.
    for a, b in zip(NS, NS[1:]):
        want = mpf(b) / a
        for name, seq in (("eq:sinc-upper", err), ("eq:sinc-upper (complex)", errc),
                          ("eq:sinc-lower", errm)):
            got = seq[a] / seq[b]
            assert got > mpf('0.8') * want, (name, a, b, got, want)
        print("        n=%d->%d: sup-error ratio %s upper, %s complex, %s lower "
              "(O(1/n) predicts %s)"
              % (a, b, nstr(err[a] / err[b], 4), nstr(errc[a] / errc[b], 4),
                 nstr(errm[a] / errm[b], 4), nstr(want, 4)))

    # (G) cor:phase-density
    grid = [pm + (pp - pm) * (mpf(1) + sin(-pi / 2 + pi * mpf(i) / 40)) / 2
            for i in range(1, 40)]
    print("(G)   sup |N_n([p,p_+])/(n-3) - vartheta_3(p)/pi|:")
    perr = {}
    for n in NS:
        e = mpf(0)
        for p in grid:
            cnt = sum(1 for z in rho[n] if z >= p)
            e = max(e, fabs(mpf(cnt) / (n - K) - theta(p) / pi))
        perr[n] = e
        print("        n=%3d  %s" % (n, nstr(e, 8)))
    for a, b in zip(NS, NS[1:]):
        assert perr[b] < perr[a], (a, b)
    c0, h0, NQ = (pp + pm) / 2, (pp - pm) / 2, 64
    # p = c + h sin(psi) cancels the inverse-square-root ends, so a fixed rule
    # of this size already gives the mass to well past the tolerance.
    mass = sum(density(c0 + h0 * sin(-pi / 2 + pi * (mpf(i) + mpf(1) / 2) / NQ))
               * h0 * cos(-pi / 2 + pi * (mpf(i) + mpf(1) / 2) / NQ) * pi / NQ
               for i in range(NQ))
    assert fabs(mass - 1) < mpf('1e-6'), mass
    assert fabs(theta(mpf(1) / 2) / pi - mpf(1) / 2) < mpf(10) ** -25
    print("        total mass = %s;  vartheta_3(1/2)/pi = 1/2 exactly (self-dual)"
          % nstr(mass, 10))

    # (H) eq:density-upper
    print("(H)   mu'(p) . 2 sqrt(C_+) sqrt(p_+ - p) -> 1:")
    prev = None
    for e in ('1e-4', '1e-6', '1e-8'):
        pv = pp - mpf(e)
        r = density(pv) * 2 * sqrt(Cp) * sqrt(pp - pv)
        print("        p_+ - %-5s  %s" % (e, nstr(r, 10)))
        if prev is not None:
            assert fabs(r - 1) < fabs(prev - 1)
        prev = r
    assert fabs(prev - 1) < mpf('1e-3'), prev

    print("\nALL CHECKS PASSED")

    if emit:
        emit_coordinates(pp, pm, Cp, bp, rho, B)


def emit_coordinates(pp, pm, Cp, bp, rho, B):
    def fmt(pairs, per=4):
        out, cur = [], []
        for x, y in pairs:
            cur.append("(%s,%s)" % (nstr(x, 6), nstr(y, 6)))
            if len(cur) == per:
                out.append(" ".join(cur))
                cur = []
        if cur:
            out.append(" ".join(cur))
        return "\n".join(out)

    print("\n%% ---- panel (a): density ----")
    pts = []
    for i in range(1, 200):
        p = (pp + pm) / 2 + (pp - pm) / 2 * sin(-pi / 2 + pi * mpf(i) / 200)
        pts.append((p, density(p)))
    print(fmt(pts))
    for n in NS:
        print("%% ---- panel (a): zeros n=%d ----" % n)
        print(fmt([(z, 0) for z in rho[n]], 6))

    print("%% ---- panel (b): phase law ----")
    pts = []
    for i in range(1, 160):
        p = (pp + pm) / 2 + (pp - pm) / 2 * sin(-pi / 2 + pi * mpf(i) / 160)
        pts.append((p, theta(p) / pi))
    print(fmt(pts))

    # panel (c): the edge lattice of eq:root-upper.  The determinant profile of
    # eq:sinc-upper is the more striking object but is not drawable here -- see
    # check (F) in the module docstring.
    print("% ---- panel (c): edge lattice, (n+beta)^2/C (p_+ - rho_{n,j}) vs j^2 ----")
    for n in NS:
        scale = (n + bp) ** 2 / Cp
        pts = [(j * j, scale * (pp - rho[n][j - 1])) for j in range(1, 6)]
        print("%% n=%d" % n)
        print(fmt(pts, 5))
    print("% ---- panel (c): diagonal ----")
    print("(0,0) (26,26)")


if __name__ == "__main__":
    main(emit="--emit" in sys.argv)
