#!/usr/bin/env python3
r"""Section 4 (Critical geometry and modulus ranks).

Model: f is a type-I Laguerre--Polya function f(t)=e^{-gamma t} prod (1-t/x_nu)
with simple positive zeros x_1<x_2<... and f(0)=1 (eq:product-intro).  Critical
points tau_j lie in the gaps (x_j,x_{j+1}).  Symbolic identities are proved with
SymPy on a finite product; numerical claims are checked with mpmath at 40 digits
on the three closed-form representatives

    cosine  : f = cos(2 sqrt t) = 0F1(;1/2;-t),   x_nu = ((2nu-1)pi/4)^2, tau_j=(j pi/2)^2
    Bessel  : f = J_0(2 sqrt t) = 0F1(;1 ;-t),    x_nu = j_{0,nu}^2/4,    tau_j=j_{1,j}^2/4
    phi_3/2 : f = sin(2 sqrt t)/(2 sqrt t)=0F1(;3/2;-t), x_nu=(nu pi/2)^2

(and a finite product with a genuine e^{-gamma t} factor for the symbolic work).
Critical points of phi_a are the zeros of phi_{a+1}, located here by findroot.

Labels / equations verified:
  * Lemma 7  (lem:critical-rigidity), eq:critical-second-sign
        - f'/f = -gamma - sum 1/(x_nu-t)                                  [symbolic]
        - (f'/f)' = -sum 1/(x_nu-t)^2 < 0                                 [symbolic]
        - f''/f = (f'/f)' + (f'/f)^2, so f''(tau)/f(tau)=-sum 1/(x_nu-tau)^2  [symbolic]
        - Im(f'/f)|_{z=u+iv} = -v sum 1/|x_nu-z|^2 (crit. pts real)       [symbolic + numeric]
        - unique tau_j in (x_j,x_{j+1}); f''(tau_j)/f(tau_j)<0; sign f = (-1)^j   [numeric]
  * Corollary 8 (cor:quadratic-rigidity): f''(tau_j) != 0             [numeric]
  * Lemma 9  (lem:circular-rigidity), eq:equal-level-equal-radius
        - d_theta log|f(Re^{i th})| = gamma R sin th + sum (R/x)sin th/|1-Re^{i th}/x|^2 [symbolic]
        - theta |-> |f(Re^{i th})| strictly increasing on (0,pi)          [numeric]
  * Corollary 10 (cor:radial-min): min of |f| on |z|=R attained only at z=R  [numeric]
  * Theorem 11 (thm:level-count): #{f(z)=f(R), |z|<R} = j-1 for x_j<R<=tau_j,
        j for tau_j<R<x_{j+1}; only boundary solution z=R, double iff R=tau_j
        (argument principle across tau_j, plus the s->1 Rouche device)     [numeric]
  * Lemma 14 (lem:infinite-levels): #{f(z)=a, |z|<R} -> infinity          [numeric]
  * Theorem 12 (thm:modulus-ranks): at level f(tau_j) the double root at tau_j
        holds modulus ranks j,j+1 with exactly j-1 roots of smaller modulus;
        odd rank k=2r-1 => the only boundary-crossing collision is at tau_k  [numeric]
  * Corollary 13 (cor:first-level-isolation): an R>tau_1 isolates the double
        root at tau_1; for p in (p_1,1), f(t)=1-1/p has a unique smallest-modulus
        solution, real in (x_1,tau_1)                                       [numeric]

Run:  python3 verify_geometry.py
"""
from __future__ import annotations
import sympy as sp
import mpmath as mp

mp.mp.dps = 40
TOL = mp.mpf(10) ** (-25)


# ===========================================================================
# Symbolic identities on a finite product f = e^{-g t} prod_{i}(1-t/x_i)
# (Lemma 7 log-derivative identities; Lemma 9 circular derivative).
# ===========================================================================
t = sp.symbols('t')
g = sp.symbols('gamma', real=True, nonnegative=True)
xs = sp.symbols('x1 x2 x3', positive=True)
f_fin = sp.exp(-g * t) * sp.prod([1 - t / xi for xi in xs])

# Lemma 7: f'/f = -gamma - sum 1/(x_nu - t)
logder = sp.diff(f_fin, t) / f_fin
target_logder = -g - sum(1 / (xi - t) for xi in xs)
assert sp.simplify(logder - target_logder) == 0
print("PASS: f'/f = -gamma - sum 1/(x_nu-t)  (Lemma 7)")

# Lemma 7: (f'/f)' = -sum 1/(x_nu - t)^2  (< 0)
logder_prime = sp.together(sp.diff(logder, t))
target_lp = -sum(1 / (xi - t) ** 2 for xi in xs)
assert sp.simplify(logder_prime - target_lp) == 0
print("PASS: (f'/f)' = -sum 1/(x_nu-t)^2 < 0  (Lemma 7)")

# eq:critical-second-sign: f''/f = (f'/f)' + (f'/f)^2, so at a critical point
# (f'/f=0) one has f''/f = (f'/f)' = -sum 1/(x_nu-tau)^2.
f2_over_f = sp.diff(f_fin, t, 2) / f_fin
assert sp.simplify(f2_over_f - (sp.diff(logder, t) + logder ** 2)) == 0
print("PASS: f''/f=(f'/f)'+(f'/f)^2 => f''(tau)/f(tau)=-sum 1/(x_nu-tau)^2  (eq:critical-second-sign)")

# Lemma 7: Im(f'/f)|_{z=u+iv} = -v sum 1/|x_nu-z|^2, nonzero off the axis.
u, v = sp.symbols('u v', real=True)
xr = sp.symbols('X1 X2 X3', positive=True)
gr = sp.symbols('g0', real=True, nonnegative=True)
z = u + sp.I * v
im_logder = sp.im(-gr - sum(1 / (xi - z) for xi in xr))
target_im = -v * sum(1 / ((xi - u) ** 2 + v ** 2) for xi in xr)
assert sp.simplify(im_logder - target_im) == 0
print("PASS: Im(f'/f)|_{u+iv} = -v sum 1/|x_nu-z|^2  => critical points real  (Lemma 7)")

# Lemma 9, eq:equal-level-equal-radius: the single-factor + gamma circular derivative.
R, xsym, th = sp.symbols('R x theta', positive=True)
gth = sp.symbols('gth', real=True, nonnegative=True)
w = R / xsym
mod2 = (1 - w * sp.cos(th)) ** 2 + (w * sp.sin(th)) ** 2          # |1-Re^{i th}/x|^2
Lfac = -gth * R * sp.cos(th) + sp.Rational(1, 2) * sp.log(mod2)   # log|e^{-g Re^{i th}}(1-.)|
dL = sp.diff(Lfac, th)
target_dL = gth * R * sp.sin(th) + w * sp.sin(th) / mod2
assert sp.simplify(dL - target_dL) == 0
# every summand is strictly positive on (0,pi): sin th>0, w>0, mod2>0
print("PASS: d_theta log|f(Re^{i th})| = gamma R sin th + sum (R/x)sin th/|1-Re^{i th}/x|^2 > 0  (Lemma 9)")


# ===========================================================================
# Numerical representatives:  f = phi_a(t) = 0F1(;a;-t)
# ===========================================================================
def phi(a, zz):
    return mp.hyp0f1(a, -zz)                       # f


def phip(a, zz):
    return -(mp.mpf(1) / a) * mp.hyp0f1(a + 1, -zz)   # f'


def phipp(a, zz):
    return (mp.mpf(1) / (a * (a + 1))) * mp.hyp0f1(a + 2, -zz)   # f''


# closed-form zeros x_nu (all three) and critical points tau_j (cosine, Bessel)
def xnu(a, nu):
    if a == mp.mpf('0.5'):
        return ((2 * nu - 1) * mp.pi / 4) ** 2
    if a == mp.mpf('1'):
        return mp.besseljzero(0, nu) ** 2 / 4
    if a == mp.mpf('1.5'):
        return (nu * mp.pi / 2) ** 2
    raise ValueError(a)


def tau_closed(a, j):
    if a == mp.mpf('0.5'):
        return (j * mp.pi / 2) ** 2
    if a == mp.mpf('1'):
        return mp.besseljzero(1, j) ** 2 / 4
    return None


def tau_find(a, j):
    """The unique critical point of phi_a in (x_j, x_{j+1}) (zero of phi_{a+1})."""
    xj, xj1 = xnu(a, j), xnu(a, j + 1)
    return mp.findroot(lambda s: phip(a, s), (xj + (xj1 - xj) / 1000,
                                              xj1 - (xj1 - xj) / 1000), solver='anderson')


COSINE, BESSEL, PHI32 = mp.mpf('0.5'), mp.mpf('1'), mp.mpf('1.5')
NAMES = {COSINE: 'cos(2 sqrt t)', BESSEL: 'J_0(2 sqrt t)', PHI32: 'sin(2 sqrt t)/(2 sqrt t)'}


# ---------------------------------------------------------------------------
# Lemma 7 (numeric) + Corollary 8: locate tau_j, verify the critical
# identities and the sign pattern for j=1,2,3.
# ---------------------------------------------------------------------------
for a in (COSINE, BESSEL, PHI32):
    for j in (1, 2, 3):
        tau = tau_find(a, j)
        xj, xj1 = xnu(a, j), xnu(a, j + 1)
        assert xj < tau < xj1, (a, j)
        # f'(tau)=0
        assert abs(phip(a, tau)) < mp.mpf(10) ** (-30), (a, j, phip(a, tau))
        tc = tau_closed(a, j)
        if tc is not None:
            assert abs(tau - tc) < mp.mpf(10) ** (-30), (a, j, tau, tc)
        ftau, f2 = phi(a, tau), phipp(a, tau)
        # eq:critical-second-sign: f''(tau)/f(tau) < 0
        assert f2 / ftau < 0, (a, j, f2 / ftau)
        # Corollary 8: multiple zero of 1-p+pf has multiplicity 2 <=> f''(tau) != 0
        assert abs(f2) > mp.mpf(10) ** (-20), (a, j)
        # sign f on (x_j,x_{j+1}) is (-1)^j: odd j negative minimum, even j positive maximum
        assert mp.sign(ftau) == (-1) ** j, (a, j, ftau)
        if j % 2 == 1:
            assert ftau < 0 and f2 > 0            # negative minimum
        else:
            assert ftau > 0 and f2 < 0            # positive maximum
    print(f"PASS: {NAMES[a]}: unique tau_j in (x_j,x_{{j+1}}), f''(tau)/f(tau)<0, "
          f"sign f=(-1)^j, f''(tau)!=0  (Lemma 7, Cor 8)")

# Independent route for eq:critical-second-sign on the cosine (closed-form zeros):
# f''(tau)/f(tau) computed from 0F1 must equal -sum_{nu>=1} 1/(x_nu-tau)^2.
for j in (1, 2, 3):
    tau = tau_closed(COSINE, j)
    lhs = phipp(COSINE, tau) / phi(COSINE, tau)
    rhs = -mp.nsum(lambda nu: 1 / (((2 * nu - 1) * mp.pi / 4) ** 2 - tau) ** 2, [1, mp.inf])
    assert abs(lhs - rhs) < mp.mpf(10) ** (-25), (j, lhs, rhs)
print("PASS: cosine f''(tau_j)/f(tau_j) = -sum 1/(x_nu-tau_j)^2 (0F1 vs closed sum)  (eq:critical-second-sign)")

# Lemma 7 (numeric): Im(f'/f) != 0 off the real axis => no complex critical points.
for a in (COSINE, BESSEL):
    for zz in (mp.mpf('3') + mp.mpf('1') * 1j, mp.mpf('8') - mp.mpf('2') * 1j,
               mp.mpf('0.5') + mp.mpf('0.5') * 1j):
        assert abs(mp.im(phip(a, zz) / phi(a, zz))) > mp.mpf(10) ** (-15), (a, zz)
print("PASS: Im(f'/f) != 0 off the real axis (critical points are real)  (Lemma 7)")


# ---------------------------------------------------------------------------
# Lemma 9 + Corollary 10 (numeric): theta |-> |f(Re^{i th})| strictly
# increasing on (0,pi); hence the min on |z|=R is attained only at z=R.
# ---------------------------------------------------------------------------
for a in (COSINE, BESSEL, PHI32):
    for Rv in (mp.mpf('0.5'), mp.mpf('2'), mp.mpf('5'), mp.mpf('11')):
        assert abs(phi(a, Rv)) > mp.mpf(10) ** (-12)            # R not a zero
        vals = [abs(phi(a, Rv * mp.expj(k * mp.pi / 60))) for k in range(0, 61)]
        assert all(vals[i + 1] > vals[i] + mp.mpf(10) ** (-20) for i in range(60)), (a, Rv)
        # Corollary 10: strict min at theta=0 (z=R)
        assert vals[0] == min(vals) and all(vals[0] < vals[i] for i in range(1, 61))
    print(f"PASS: {NAMES[a]}: |f(Re^{{i th}})| strictly increasing on (0,pi); "
          f"min on |z|=R only at z=R  (Lemma 9, Cor 10)")


# ---------------------------------------------------------------------------
# argument principle:  N = (1/2pi i) oint_{|z|=R} g'/g dz  = #{zeros of g in |z|<R}
# ---------------------------------------------------------------------------
def winding(gfun, gpfun, R, M=8):
    nodes = [2 * mp.pi * i / M for i in range(M + 1)]
    integ = lambda ph: gpfun(R * mp.expj(ph)) / gfun(R * mp.expj(ph)) * (1j * R * mp.expj(ph))
    return mp.quad(integ, nodes) / (2j * mp.pi)


def count(a, level, R, M=8):
    N = winding(lambda zz: phi(a, zz) - level, lambda zz: phip(a, zz), R, M)
    assert abs(mp.im(N)) < mp.mpf('1e-6'), (a, level, R, N)
    n = int(mp.nint(mp.re(N)))
    assert abs(mp.re(N) - n) < mp.mpf('1e-4'), (a, level, R, N)
    return n


# ---------------------------------------------------------------------------
# Theorem 11 (numeric): exact radial level count.
#  (5a) double-root crossing at R=tau_j: count jumps j-1 -> j+1 across |z|=tau_j.
#  (5b) the s->1 Rouche device the proof uses: for R in (x_j,x_{j+1}) and s=1-eps,
#       #{f(z)=s f(R), |z|<R} = j; the near-boundary real root z(s) lies inside
#       (z(s)<R) iff R<tau_j, so the level-f(R) interior count is j-1 (R<=tau_j)
#       resp. j (R>tau_j).
# ---------------------------------------------------------------------------
eps = mp.mpf('1e-3')
for a in (COSINE, BESSEL):
    for j in (1, 2, 3):
        tau = tau_find(a, j)
        lvl = phi(a, tau)
        n_in = count(a, lvl, tau * (1 - eps))
        n_out = count(a, lvl, tau * (1 + eps))
        assert n_in == j - 1, (a, j, n_in)
        assert n_out == j + 1, (a, j, n_out)      # double root at tau_j adds 2
    print(f"PASS: {NAMES[a]}: level f(tau_j) count jumps j-1 -> j+1 across "
          f"|z|=tau_j (double root)  (Theorem 11)")

sdev = mp.mpf(1) - mp.mpf('1e-4')
for a in (COSINE, BESSEL, PHI32):
    for j in (1, 2, 3):
        xj, xj1, tau = xnu(a, j), xnu(a, j + 1), tau_find(a, j)
        R_lo = xj + (tau - xj) / 2                 # in (x_j, tau_j)
        R_hi = tau + (xj1 - tau) / 2               # in (tau_j, x_{j+1})
        for Rv, inside in ((R_lo, True), (R_hi, False)):
            fR = phi(a, Rv)
            # Rouche: |s f(R)| < |f| on |z|=R (min modulus |f(R)| by Cor 10), s<1
            assert count(a, sdev * fR, Rv) == j, (a, j, Rv)
            zs = mp.findroot(lambda s: phi(a, s) - sdev * fR, Rv)   # near-boundary real root
            assert abs(mp.im(zs)) < mp.mpf('1e-20')
            if inside:
                assert mp.re(zs) < Rv, (a, j, 'lo', zs, Rv)        # inside => level-f(R) count = j-1
            else:
                assert mp.re(zs) > Rv, (a, j, 'hi', zs, Rv)        # outside => level-f(R) count = j
    print(f"PASS: {NAMES[a]}: Rouche count j and z(s) inside/outside iff R</>tau_j "
          f"=> level count j-1 (R<=tau_j), j (R>tau_j)  (Theorem 11)")


# ---------------------------------------------------------------------------
# Lemma 14 (numeric): #{f(z)=a, |z|<R} grows without bound as R->infinity.
# ---------------------------------------------------------------------------
for a in (COSINE, BESSEL):
    for lvl in (mp.mpf('0.5') + mp.mpf('0.3') * 1j, mp.mpf('-1') + mp.mpf('2') * 1j):
        counts = [count(a, lvl, Rv, M=24) for Rv in (mp.mpf('20'), mp.mpf('80'), mp.mpf('180'))]
        assert counts[0] < counts[1] < counts[2], (a, lvl, counts)   # strictly growing in R
        assert counts[2] >= counts[0] + 3, (a, lvl, counts)          # unbounded
        print(f"PASS: {NAMES[a]}: #{{f(z)={mp.nstr(lvl, 4)}, |z|<R}} = {counts} for "
              f"R=20,80,180 -> unbounded  (Lemma 14)")


# ---------------------------------------------------------------------------
# Theorem 12 (numeric): modulus-rank classification.  At level f(tau_j) exactly
# j-1 inverse roots have modulus < tau_j and the double root at tau_j occupies
# ranks j,j+1; for odd k=2r-1 (j=k) one branch is selected and one unselected.
# ---------------------------------------------------------------------------
for a in (COSINE, BESSEL):
    for r in (1, 2):
        k = 2 * r - 1                              # odd rank; tau_hat_r = tau_k
        tau = tau_find(a, k)
        lvl = phi(a, tau)
        smaller = count(a, lvl, tau * (1 - eps))   # roots of modulus < tau_k
        assert smaller == k - 1, (a, r, smaller)
        # double root at z=tau_k (modulus tau_k): f=level and f'=0
        assert abs(phi(a, tau) - lvl) < TOL and abs(phip(a, tau)) < mp.mpf(10) ** (-30)
        assert phipp(a, tau) > 0                   # negative minimum (odd rank)
        # ranks k,k+1 occupied by the collision; one branch each side of rank k
        assert count(a, lvl, tau * (1 + eps)) == k + 1
    print(f"PASS: {NAMES[a]}: at f(tau_k) exactly k-1 roots smaller, double root at "
          f"ranks k,k+1 (k=1,3)  (Theorem 12)")


# ---------------------------------------------------------------------------
# Corollary 13 (numeric):
#   (i)  there is R>tau_1 isolating the double root at tau_1 (no other solution
#        of f(z)=f(tau_1) in |z|<=R);
#   (ii) for p in (p_1,1), f(t)=1-1/p has a unique smallest-modulus solution,
#        real and in (x_1,tau_1).
# ---------------------------------------------------------------------------
for a in (COSINE, BESSEL):
    tau1 = tau_find(a, 1)
    x2 = xnu(a, 2)
    m1 = phi(a, tau1)                              # first negative minimum
    p1 = 1 / (1 - m1)
    lvl = m1
    # just outside tau_1 the count is 2 (the double root only); it stays 2 out to
    # some R>tau_1, exhibiting the isolation radius.
    assert count(a, lvl, tau1 * (1 + eps)) == 2
    Riso = tau1 + (x2 - tau1) / 4
    assert Riso > tau1 and count(a, lvl, Riso) == 2, (a, Riso)
    print(f"PASS: {NAMES[a]}: R={mp.nstr(Riso, 6)}>tau_1 isolates the double root "
          f"(count 2 on |z|<=R)  (Cor 13 i)")

    # (ii) p in (p_1,1): c=1-1/p in (m_1,0); real solution r in (x_1,tau_1) is smallest modulus.
    x1 = xnu(a, 1)
    for p in (p1 + (1 - p1) / 4, p1 + (1 - p1) / 2, p1 + 3 * (1 - p1) / 4):
        c = 1 - 1 / p
        assert m1 < c < 0, (a, p, c)
        rr = mp.findroot(lambda s: phi(a, s) - c, (x1 + (tau1 - x1) / 1000,
                                                   tau1 - (tau1 - x1) / 1000), solver='anderson')
        assert x1 < rr < tau1, (a, p, rr)
        assert abs(mp.im(rr)) < mp.mpf('1e-20')
        # smallest modulus: no solution of f(z)=c strictly inside |z|<r
        assert count(a, c, rr * (1 - eps)) == 0, (a, p, rr)
    print(f"PASS: {NAMES[a]}: for p in (p_1,1) f(t)=1-1/p has unique smallest-modulus "
          f"solution, real in (x_1,tau_1)  (Cor 13 ii)")


print("ALL PASS: verify_geometry")
