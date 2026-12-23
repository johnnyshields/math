#!/usr/bin/env python3
r"""Paper Section 6 (Exterior clusters and collision-safe Andreief asymptotics).

Symbolic identities use SymPy; every asymptotic / rate claim is checked with
mpmath at arbitrary precision (no numpy, no math, no float arithmetic in the
verification loops --- float appears only inside print()).

Model conventions (\S\ref{sec:main}, \S\ref{sec:toeplitz}):
    F_p(t) = 1/(1-p+p f(t)) = sum_n B_n(p) t^n,   h = 1 - f,   F_p = 1/(1 - p h).
    d_n = [t^n] f(-t),  c_0 = 1,  c_n = p d_n (n>=1);  1-p+p f = sum (-1)^n c_n t^n.
    D_{n,k}(p) = det[B_{n-i+j}]_{i,j=1}^k = det[c_{k+j-i}]_{i,j=0}^{n-1}.
    Critical data: tau_j in (x_j,x_{j+1}); tau_hat_r = tau_k, k = 2r-1,
    m_r = f(tau_hat_r) < 0, p_r = 1/(1-m_r), Omega_r = Chat \ [0, p_r].
    E_k(z) = the k smallest-modulus solutions of h(t) = 1/z.
    ASCII for the paper's fraktur/script symbols:
      R_k, X_k, A_k here = the paper's \mathfrak R_k, \mathfrak X_k, \mathcal A_k.

Test symbols:
    neutral cosine  f(t) = cos(2 sqrt t): level equation cos(2 sqrt t) = 1 - 1/z
      solved in closed form, roots t_m = (pi m + alpha/2)^2, alpha = arccos(1-1/z).
      All negative minima equal -1, so p_r = 1/2 for every r.
    Bessel a=1     f(t) = J_0(2 sqrt t) = 0F1(;1;-t): real roots by lobe bisection.
Ranks k = 1 (r=1) and k = 3 (r=2).

Packet model for Lemma 21 (all critical values of the neutral cosine are +-1, so a
single level supplies two simultaneous quadratic collisions):
    c_* = 1,  B = D(1, 0.15);  W = {U_1, U_2}, U_1 = D(pi^2, 3), U_2 = D(4 pi^2, 6),
    each carrying the two solutions t = (m pi +- alpha/2)^2, alpha = arccos c, of
    f(t) = c that coalesce at sigma_1 = pi^2 (m=1) and sigma_2 = 4 pi^2 (m=2).
    A generic level c = 0.3 supplies one-solution disks (all solutions simple).

Claims verified:
  (0) Lemma 21 (lem:packet-regularization), eq:packet-weierstrass (6.1),
      eq:packet-power-sums (6.4), eq:packet-residue-derivative (6.5), and
      parts (i) and (iii): the Weierstrass factor u is holomorphic and zero-free
      with u(sigma,c_*) = f''(sigma)/2; contour power sums equal the direct sums
      over the located solutions and are holomorphic in c even where the
      individual solutions branch; V(c) = Delta(S)^2/prod f' extends
      holomorphically and zero-free through a double collision; and the
      Cauchy/maximum-principle pair |g_n| <= C q^n, |g_n'| <= R(R-rho)^{-2} C q^n.
  (1) eq:exterior-level, Theorem 23 (thm:exterior-cluster)(i), eq:uniform-exterior-gap:
      the k smallest-modulus solutions of h(t)=1/z are modulus-separated from the
      rest; s_k(z) <= q_K s_{k+1}(z) with q_K < 1 on compact K, for z in (p_r,1),
      z>1, z<0, and complex z; count cross-checked by the argument principle.
  (2) Theorem 23(ii), eq:exterior-R-infty: R_k(z) = prod_{t in E_k} t is
      single-valued, nonzero at finite z, and R_k(z) = a_k/z + O(z^{-2}), a_k>0.
  (3) eq:andreief-staircase: derived symbolically = Andreief identity + two
      Vandermonde evaluations; k = 2, 3.
  (4) Theorem 23(iii), eq:exterior-determinant-asymptotic:
      D_{n,k}(z) = A_k(z) R_k(z)^{-n}(1+O(q^n)); E_n and E_n' are O(q^n).
  (5) eq:exterior-amplitude: A_k(z) reproduces the D_{n,k} leading term (also the
      exact residue-sum representation of B_n at k=1); collision safety
      (t_+ - t_-)^2/(f'(t_+)f'(t_-)) -> -4/f''(sigma)^2; C_E split (check_CE).
  (6) Lemma 24 (lem:staircase-supercritical), eq:staircase-supercritical: on J compact in
      (p_r,1], D_{n,k}(p) = A(p) R(p)^{-n}(1+O(q^n)) uniformly, A,R continuous and
      nonzero, and D_{n,k}(p) > 0 for large n.
"""
from __future__ import annotations
import sympy as sp
import mpmath as mp

mp.mp.dps = 40


# ===========================================================================
# Model helpers
# ===========================================================================
def dcos(j):
    r"""d_n = [t^n] cos(2 sqrt(-t)) = [t^n] cosh(2 sqrt t) = 4^n/(2n)!."""
    return mp.mpf(4) ** j / mp.factorial(2 * j)


def dbes(j):
    r"""d_n = [t^n] J_0(2 sqrt(-t)) = [t^n] I_0(2 sqrt t) = 1/(n!)^2."""
    return mp.mpf(1) / mp.factorial(j) ** 2


def Bn_list(dfun, p, N):
    r"""B_0..B_N with F_p = 1/(sum (-1)^n c_n t^n), c_0=1, c_n=p d_n.  a_j=(-1)^j c_j."""
    a = [mp.mpf(1)] + [(-1) ** j * p * dfun(j) for j in range(1, N + 1)]
    B = [mp.mpf(1)]
    for nn in range(1, N + 1):
        B.append(-sum(a[j] * B[nn - j] for j in range(1, nn + 1)))
    return B


def Dnk(dfun, p, n, k):
    r"""D_{n,k}(p) = det[B_{n-i+j}(p)]_{i,j=1}^k (eq:dual-JT); D_{0,k}=1."""
    if n == 0:
        return mp.mpf(1)
    B = Bn_list(dfun, p, n + k)
    A = mp.matrix(k, k)
    for i in range(1, k + 1):
        for j in range(1, k + 1):
            idx = n - i + j
            A[i - 1, j - 1] = B[idx] if idx >= 0 else mp.mpf(0)
    return mp.det(A)


# --- neutral-cosine closed-form level roots -------------------------------
def cos_all_roots(c, M=40):
    r"""All distinct roots of cos(2 sqrt t) = c as pairs (s, t=s^2), s = pi m + alpha/2,
    alpha = acos(c).  The +/- branches of 2 sqrt t = 2 pi m +/- alpha collapse to the
    single family {(pi m + alpha/2)^2 : m in Z} because s -> s^2 identifies s and -s."""
    alpha = mp.acos(c)
    return [(mp.pi * m + alpha / 2, (mp.pi * m + alpha / 2) ** 2) for m in range(-M, M + 1)]


def cos_fp(s):
    r"""f'(t) at t = s^2 for f = cos(2 sqrt t): f'(t) = -sin(2s)/s (branch-safe in s)."""
    return -mp.sin(2 * s) / s


def cos_fpp(s):
    r"""f''(t) at t = s^2: f''(t) = (-2 s cos 2s + sin 2s)/(2 s^3)."""
    return (-2 * s * mp.cos(2 * s) + mp.sin(2 * s)) / (2 * s ** 3)


def cos_cluster(c, k, M=40):
    r"""The k smallest-modulus level roots (E_k) and the full sorted list."""
    allr = sorted(cos_all_roots(c, M), key=lambda st: abs(st[1]))
    return allr[:k], allr


# Branch-free evaluation of the neutral cosine and its t-derivative as entire
# functions of t (needed on contours in the complex t-plane):
#   cos(2 sqrt t) = 0F1(;1/2;-t),  d/dt 0F1(;b;-t) = -(1/b) 0F1(;b+1;-t).
cos_ft = lambda t: mp.hyp0f1(mp.mpf(1) / 2, -t)
cos_fpt = lambda t: -2 * mp.hyp0f1(mp.mpf(3) / 2, -t)


def cos_pair(c, m):
    r"""The two solutions of cos(2 sqrt t) = c nearest (m pi)^2, i.e.
    t = (m pi +/- alpha/2)^2 with alpha = arccos c; they coalesce at (m pi)^2 as
    c -> 1.  The unordered pair is independent of the arccos branch."""
    alpha = mp.acos(c)
    return (m * mp.pi + alpha / 2) ** 2, (m * mp.pi - alpha / 2) ** 2


def circle_int(g, ctr, rad, N=4):
    r"""(1/2 pi i) oint_{|w-ctr|=rad} g(w) dw."""
    integ = lambda th: g(ctr + rad * mp.expj(th)) * 1j * rad * mp.expj(th)
    return mp.quad(integ, [2 * mp.pi * j / N for j in range(N + 1)]) / (2j * mp.pi)


def winding(g, ctr, rad, N=96):
    r"""Winding number of g about 0 along |w-ctr|=rad, by accumulated argument
    increments; 0 certifies that a holomorphic g has no zero inside."""
    pts = [g(ctr + rad * mp.expj(2 * mp.pi * j / N)) for j in range(N + 1)]
    return sum(mp.arg(pts[j + 1] / pts[j]) for j in range(N)) / (2 * mp.pi)


def Rk_cos(c, k):
    cl, _ = cos_cluster(c, k)
    return mp.fprod([t for (_, t) in cl])


def sgnk(k):
    return (-1) ** (k * (k + 1) // 2)


def Ak_cos(z, k):
    r"""eq:exterior-amplitude A_k = (-1)^{k(k+1)/2} z^{-k} prod_{a<b}(t_b-t_a)^2 /
    (prod_a f'(t_a) t_a^k) on the k selected cosine roots."""
    cl, _ = cos_cluster(1 - 1 / z, k)
    ss = [s for (s, _) in cl]
    ts = [t for (_, t) in cl]
    vander2 = mp.fprod([(ts[b] - ts[a]) ** 2 for a in range(k) for b in range(a + 1, k)]) if k > 1 else mp.mpf(1)
    denom = mp.fprod([cos_fp(ss[a]) * ts[a] ** k for a in range(k)])
    return sgnk(k) * z ** (-k) * vander2 / denom


# --- Bessel a=1 real level roots ------------------------------------------
def bes_f(t):
    return mp.hyp0f1(1, -t)


def bes_real_roots(c, kmax, T, Ngrid=6000):
    r"""The kmax smallest positive real roots of J_0(2 sqrt t) = c, by lobe scan+bisection."""
    g = lambda t: bes_f(t) - c
    roots = []
    prevx = mp.mpf(T) / Ngrid
    prev = g(prevx)
    for i in range(2, Ngrid + 1):
        x = mp.mpf(i) * T / Ngrid
        v = g(x)
        if prev == 0 or mp.sign(prev) != mp.sign(v):
            roots.append(mp.findroot(g, (prevx, x), solver='bisect', tol=mp.mpf(10) ** (-30)))
        prev, prevx = v, x
    return sorted(roots)[:kmax]


def arg_principle_count(fc, fpc, c, R):
    r"""#{ t : f(t) = c, |t| < R } = (1/2 pi i) oint f'/(f-c) dt on |t|=R."""
    integ = lambda th: fpc(R * mp.expj(th)) / (fc(R * mp.expj(th)) - c) * (1j * R * mp.expj(th))
    N = mp.quad(integ, [0, mp.pi / 2, mp.pi, 3 * mp.pi / 2, 2 * mp.pi]) / (2j * mp.pi)
    return N


def loglog_slope(xs, ys):
    r"""slope of the last consecutive pair of (log xs, log|ys|)."""
    lx = [mp.log(abs(x)) for x in xs]
    ly = [mp.log(abs(y)) for y in ys]
    return (ly[-1] - ly[-2]) / (lx[-1] - lx[-2])


def geo_slope(ns, vals):
    r"""slope of log|vals| vs n on the last pair (log rate of a geometric sequence)."""
    return (mp.log(abs(vals[-1])) - mp.log(abs(vals[-2]))) / (ns[-1] - ns[-2])


# cosine critical data (all negative minima equal -1 => p_r = 1/2)
def cos_data(r):
    k = 2 * r - 1
    tau = (k * mp.pi / 2) ** 2                  # tau_hat_r = tau_k = k^2 pi^2/4
    return k, tau, mp.mpf(-1), mp.mpf('0.5')    # k, tau_hat, m_r, p_r


def bes_data(r):
    k = 2 * r - 1
    tau = mp.besseljzero(1, 2 * r - 1) ** 2 / 4
    m = bes_f(tau)
    return k, tau, m, 1 / (1 - m)


# ===========================================================================
# (0) Lemma 21 (lem:packet-regularization): collision-safe packet data.
#     Covered here: eq:packet-weierstrass (6.1), eq:packet-power-sums (6.4),
#     eq:packet-residue-derivative (6.5), part (i), part (iii).
#     eq:packet-discriminant (6.2) and eq:packet-omit-one (6.3) are verified in
#     verify_sinc_hierarchy.py, where Lemma 26 (lem:edge-packet) consumes them
#     (PASS lines "residue-Vandermonde -> -4/f''(sigma)^2" and "omit-one
#     confluent divided-difference identity"); not repeated here.
# ===========================================================================
print("=== (0) Lemma 21 packet regularization: 6.1, 6.4, 6.5, parts (i), (iii) ===")

c_star = mp.mpf(1)                                   # critical value of the neutral cosine
B_rad = mp.mpf('0.15')                               # B = D(c_*, B_rad)
sig1, sig2 = mp.pi ** 2, 4 * mp.pi ** 2              # confluent points of U_1, U_2
Wpk = [(1, sig1, mp.mpf(3)), (2, sig2, mp.mpf(6))]   # (m, center, radius)
B_grid = ([c_star + B_rad * mp.mpf(s) for s in ('-0.85', '-0.4', '0.4', '0.85')]
          + [c_star + B_rad * mp.mpf('0.8') * mp.expj(2 * mp.pi * j / 4) for j in range(1, 4)])

# the branch-free evaluations agree with the closed forms used elsewhere in the file
assert abs(cos_ft(sig1) - mp.cos(2 * mp.sqrt(sig1))) < mp.mpf('1e-30'), "cos_ft"
for tt in (mp.mpf('2.3'), sig1, sig2):
    assert abs(cos_fpt(tt) - cos_fp(mp.sqrt(tt))) < mp.mpf('1e-28'), ("cos_fpt", tt)


def ucos(t, c, m):
    r"""eq:packet-weierstrass (6.1): u(t,c) = (f(t)-c)/((t-xi_+)(t-xi_-)) on U_m."""
    tp, tm = cos_pair(c, m)
    return (cos_ft(t) - c) / ((t - tp) * (t - tm))


def u_at_root(x, c, m, ctr, rad):
    r"""u(x,c) at a solution x, where the quotient reads 0/0, by Cauchy's formula on
    dU_m; independent of eq:packet-residue-derivative (6.5), which it is used to test."""
    return circle_int(lambda t: ucos(t, c, m) / (t - x), ctr, rad)


# --- (0a) the hypotheses of Lemma 21: disjoint disks avoiding 0, each carrying
#     exactly two solutions of f(t)=c counted with multiplicity, for every c in B.
assert abs(sig2 - sig1) > Wpk[0][2] + Wpk[1][2], "U_1, U_2 not disjoint"
for (m, ctr, rad) in Wpk:
    assert abs(ctr) > rad, ("0 lies in U", m)
    for c in B_grid + [c_star] + [c_star + B_rad * mp.expj(2 * mp.pi * j / 4) for j in range(4)]:
        cnt = circle_int(lambda t: cos_fpt(t) / (cos_ft(t) - c), ctr, rad)
        assert abs(cnt - 2) < mp.mpf('1e-8'), ("solution count != 2 in U", m, c, cnt)
        for t in cos_pair(c, m):
            assert abs(cos_ft(t) - c) < mp.mpf('1e-25'), ("not a solution", m, c, t)
            assert abs(t - ctr) < mp.mpf('0.9') * rad, ("solution too near dU", m, c, t)
print(f"  (0a) hypotheses: U_1=D(pi^2,3), U_2=D(4pi^2,6) disjoint, 0 outside, argument "
      f"principle gives exactly 2 solutions in each for all tested c in D(1,{mp.nstr(B_rad, 3)})")

# --- (0b) eq:packet-weierstrass (6.1): u holomorphic, zero-free, u(sigma,c_*)=f''(sigma)/2.
for (m, ctr, rad) in Wpk:
    for c in B_grid:
        # zero-free: u'/u = f'/(f-c) - 1/(t-xi_+) - 1/(t-xi_-) has winding number
        # 2 - 2 = 0 on dU_m, so the holomorphic u has no zero inside.
        tp, tm = cos_pair(c, m)
        wind = circle_int(lambda t: cos_fpt(t) / (cos_ft(t) - c)
                          - 1 / (t - tp) - 1 / (t - tm), ctr, rad)
        assert abs(wind) < mp.mpf('1e-8'), ("u has a zero in U", m, c, wind)
        mn = min(abs(ucos(ctr + fr * rad * mp.expj(2 * mp.pi * j / 12), c, m))
                 for j in range(12) for fr in (mp.mpf('0.23'), mp.mpf('0.61'), mp.mpf('0.93')))
        assert mn > mp.mpf('1e-4'), ("u nearly vanishes on U", m, c, mn)
        # holomorphic in t: Cauchy's formula on dU_m at ordinary interior points
        for t0 in (ctr, ctr + rad / mp.mpf('2.7') * 1j):
            rec = circle_int(lambda t: ucos(t, c, m) / (t - t0), ctr, rad)
            assert abs(rec - ucos(t0, c, m)) < mp.mpf('1e-20') * (1 + abs(rec)), (m, c, t0)
    # holomorphic in c on B, the two solutions branching at c_* notwithstanding
    t0 = ctr + rad / 3
    for c0 in (c_star, c_star + B_rad * mp.mpf('0.5') * 1j):
        rec = circle_int(lambda c: ucos(t0, c, m) / (c - c0), c_star, B_rad)
        assert abs(rec - ucos(t0, c0, m)) < mp.mpf('1e-20') * (1 + abs(rec)), (m, c0)
    # u(sigma,c_*) = f''(sigma)/2, as the second Taylor coefficient of f - c_* at sigma
    assert abs(ctr - (m * mp.pi) ** 2) < mp.mpf('1e-30'), ("U_m not centered at sigma", m)
    tgt = cos_fpp(m * mp.pi) / 2
    val = circle_int(lambda t: (cos_ft(t) - c_star) / (t - ctr) ** 3, ctr, rad)
    assert abs(val - tgt) < mp.mpf('1e-20') * abs(tgt), (m, val, tgt)
    # and u(sigma,c) -> f''(sigma)/2 at the holomorphic rate O(c - c_*)
    ds = [mp.mpf(10) ** (-e) for e in (2, 3, 4)]
    resid = []
    for d in ds:
        tp, tm = cos_pair(c_star - d, m)
        resid.append((cos_ft(ctr) - (c_star - d)) / ((ctr - tp) * (ctr - tm)) - tgt)
    slp = loglog_slope(ds, resid)
    assert abs(slp - 1) < mp.mpf('0.01'), (m, slp)
    print(f"  (0b) 6.1 m={m}: u zero-free (winding 0, min|u| on U > 1e-4), holomorphic in t "
          f"and in c; u(sigma,c_*) = {mp.nstr(val, 10)} = f''(sigma)/2, residual slope "
          f"{mp.nstr(slp, 4)} in (c_*-c)")

# --- (0c) eq:packet-residue-derivative (6.5): f'(xi_pm) = u(xi_pm,c)(xi_pm - xi_mp).
t_, xp_, xm_, sg_ = sp.symbols('t xi_p xi_m sigma')
u_ = sp.Function('u')
Fw = u_(t_) * (t_ - xp_) * (t_ - xm_)                       # = f(t) - c by (6.1)
assert sp.simplify(sp.diff(Fw, t_).subs(t_, xp_) - u_(xp_) * (xp_ - xm_)) == 0
assert sp.simplify(sp.diff(Fw, t_).subs(t_, xm_) - u_(xm_) * (xm_ - xp_)) == 0
prod_fp = sp.diff(Fw, t_).subs(t_, xp_) * sp.diff(Fw, t_).subs(t_, xm_)
assert sp.simplify(prod_fp + u_(xp_) * u_(xm_) * (xp_ - xm_) ** 2) == 0
# confluent case: f(t)-c_* = u(t)(t-sigma)^2 forces f''(sigma) = 2 u(sigma)
Gw = u_(t_) * (t_ - sg_) ** 2
assert sp.simplify(sp.diff(Gw, t_, 2).subs(t_, sg_) - 2 * u_(sg_)) == 0
print("  (0c) 6.5 symbolic: f'(xi_pm) = u(xi_pm)(xi_pm - xi_mp), hence "
      "f'(xi_+)f'(xi_-) = -u(xi_+)u(xi_-)(xi_+-xi_-)^2; f''(sigma) = 2u(sigma)")

for (m, ctr, rad) in Wpk:
    for c in B_grid:
        tp, tm = cos_pair(c, m)
        up, um = u_at_root(tp, c, m, ctr, rad), u_at_root(tm, c, m, ctr, rad)
        for (x, ux, y) in ((tp, up, tm), (tm, um, tp)):
            assert abs(cos_fpt(x) - ux * (x - y)) < mp.mpf('1e-18') * (1 + abs(cos_fpt(x))), \
                (m, c, x)
        assert abs(cos_fpt(tp) * cos_fpt(tm) + up * um * (tp - tm) ** 2) \
            < mp.mpf('1e-18') * (1 + abs(cos_fpt(tp) * cos_fpt(tm))), (m, c)
    print(f"  (0c) 6.5 numeric m={m}: f'(xi_pm) = u(xi_pm,c)(xi_pm-xi_mp) at every tested c, "
          f"with u at the solutions taken from Cauchy's formula on dU_{m}")

# --- (0d) eq:packet-power-sums (6.4): the contour power sums equal the direct sums and
#     are holomorphic on B, though the individual solutions branch at c_*.
gpk = lambda t, c: t + c                       # holomorphic on U_m x B
for (m, ctr, rad) in Wpk:
    for c in B_grid:
        tp, tm = cos_pair(c, m)
        for ell in (1, 2, 3):
            ci = circle_int(lambda t: gpk(t, c) ** ell * cos_fpt(t) / (cos_ft(t) - c), ctr, rad)
            direct = gpk(tp, c) ** ell + gpk(tm, c) ** ell
            assert abs(ci - direct) < mp.mpf('1e-18') * (1 + abs(direct)), (m, c, ell, ci, direct)
    # P_m(t,c) = (t-xi_+)(t-xi_-): its coefficients e_1, e_2 are holomorphic on B
    for (nm, fn) in (('e_1', lambda c: sum(cos_pair(c, m))),
                     ('e_2', lambda c: cos_pair(c, m)[0] * cos_pair(c, m)[1])):
        for c0 in (c_star, c_star + B_rad * mp.mpf('0.5'), c_star - B_rad * mp.mpf('0.6') * 1j):
            rec = circle_int(lambda c: fn(c) / (c - c0), c_star, B_rad)
            assert abs(rec - fn(c0)) < mp.mpf('1e-18') * (1 + abs(rec)), (m, nm, c0, rec, fn(c0))
    print(f"  (0d) 6.4 m={m}: contour power sums = sum over S_m(c), l=1,2,3; e_1, e_2 of "
          f"P_{m}(.,c) reproduced by Cauchy's formula in c across c_*")

# one-solution disks, at the generic level c = 0.3 where every solution is simple
c_gen = mp.mpf('0.3')
for (ctr, rad) in ((cos_pair(c_gen, 1)[1], mp.mpf(2)), (cos_pair(c_gen, 1)[0], mp.mpf(3))):
    cnt = circle_int(lambda t: cos_fpt(t) / (cos_ft(t) - c_gen), ctr, rad)
    assert abs(cnt - 1) < mp.mpf('1e-8'), ("one-solution disk count", ctr, cnt)
    assert abs(ctr) > rad, ("0 lies in a one-solution disk", ctr)
    for ell in (1, 2):
        ci = circle_int(lambda t: gpk(t, c_gen) ** ell * cos_fpt(t) / (cos_ft(t) - c_gen), ctr, rad)
        assert abs(ci - gpk(ctr, c_gen) ** ell) < mp.mpf('1e-18') * (1 + abs(ci)), (ctr, ell)
print("  (0d) 6.4 one-solution disks at the generic level c=0.3: contour sum = g(xi,c)^l")

# the roots themselves are not holomorphic at c_*: xi_+ - xi_- ~ (c_* - c)^{1/2}
for (m, _, _) in Wpk:
    ds = [mp.mpf(10) ** (-e) for e in (2, 4, 6)]
    gaps = []
    for d in ds:
        tp, tm = cos_pair(c_star - d, m)
        gaps.append(tp - tm)
    slp = loglog_slope(ds, gaps)
    assert abs(slp - mp.mpf('0.5')) < mp.mpf('0.01'), (m, slp)
    print(f"  (0d) load-bearing m={m}: xi_+ - xi_- has slope {mp.nstr(slp, 5)} in (c_*-c), a "
          f"square-root branch; the symmetric functions, not the solutions, are holomorphic")


# --- (0e) Lemma 21(i): V(c) = Delta(S(c))^2/prod f' extends holomorphically and
#     zero-free to B, across the simultaneous double collision at c_*.
def Vpk(c):
    ts = list(cos_pair(c, 1)) + list(cos_pair(c, 2))
    num = mp.fprod([(ts[b] - ts[a]) ** 2 for a in range(4) for b in range(a + 1, 4)])
    return num / mp.fprod([cos_fpt(t) for t in ts])


# the grouping of the proof: V = prod_i [Delta(S_i)^2/prod f'] prod_{i<j} prod_{S_j} P_i^2
for c in B_grid:
    S1, S2 = cos_pair(c, 1), cos_pair(c, 2)
    grouped = mp.mpf(1)
    for S in (S1, S2):
        grouped *= (S[0] - S[1]) ** 2 / (cos_fpt(S[0]) * cos_fpt(S[1]))
    grouped *= mp.fprod([((x - S1[0]) * (x - S1[1])) ** 2 for x in S2])
    assert abs(Vpk(c) / grouped - 1) < mp.mpf('1e-25'), ("grouping identity", c)
# the confluent value: (-4/f''(sigma_1)^2)(-4/f''(sigma_2)^2) times the cross factor
V_star = ((-4 / cos_fpp(mp.pi) ** 2) * (-4 / cos_fpp(2 * mp.pi) ** 2) * ((sig2 - sig1) ** 2) ** 4)
assert abs(V_star / (mp.mpf(6) ** 8 * mp.pi ** 24) - 1) < mp.mpf('1e-25'), V_star
for c0 in (c_star, c_star + B_rad * mp.mpf('0.5'), c_star - B_rad * mp.mpf('0.6') * 1j):
    rec = circle_int(lambda c: Vpk(c) / (c - c0), c_star, B_rad)
    tgt = V_star if c0 == c_star else Vpk(c0)          # at c_* the quotient reads 0/0
    assert abs(rec / tgt - 1) < mp.mpf('1e-20'), ("V not holomorphic on B", c0, rec, tgt)
ds = [mp.mpf(10) ** (-e) for e in (2, 3, 4)]
slp = loglog_slope(ds, [Vpk(c_star - d) - V_star for d in ds])
assert abs(slp - 1) < mp.mpf('0.01'), slp              # residual O(c-c_*), not a pole
wnd = winding(Vpk, c_star, B_rad)
assert abs(wnd) < mp.mpf('1e-8'), ("V has a zero in B", wnd)
for c in B_grid + [c_star - d for d in ds] + [c_star + d for d in ds]:
    assert mp.mpf('0.1') * abs(V_star) < abs(Vpk(c)) < 10 * abs(V_star), ("V unbounded/small", c)
print(f"  (0e) part (i): V(c_*) = {mp.nstr(V_star, 12)} = 6^8 pi^24 by Cauchy reconstruction "
      f"on dB (both solution pairs collide there); residual slope {mp.nstr(slp, 4)}; winding 0 "
      f"on dB, so V is zero-free; grouping identity of the proof exact")


# --- (0f) Lemma 21(iii): |g_n| <= C q^n on the disk and |g_n'| <= R(R-rho)^{-2} C q^n
#     on the concentric disk of radius rho < R.
R3, C3, q3, n3 = mp.mpf('1.3'), mp.mpf(3), mp.mpf('0.4'), 5
Cq = C3 * q3 ** n3
for N in (1, 4, 30):
    gn = lambda t: Cq * (t / R3) ** N
    gnp = lambda t: Cq * N * t ** (N - 1) / R3 ** N
    assert abs(abs(gn(R3 * mp.expj(1))) - Cq) < mp.mpf('1e-30'), N     # hypothesis on |t|=R
    for fr in ('0.3', '0.7', '0.999'):
        assert abs(gn(R3 * mp.mpf(fr) * mp.expj(2))) <= Cq, (N, fr)    # maximum principle
    for fr in ('0.4', '0.9', '0.99'):
        rho = R3 * mp.mpf(fr)
        assert abs(gnp(rho)) <= R3 / (R3 - rho) ** 2 * Cq, (N, fr)     # Cauchy bound
# the rho-dependence is load-bearing: the best ratio sup|g_n'|/(C q^n) over this
# family already exceeds 1 at rho = 0.9 R and grows like (R-rho)^{-1} as rho -> R,
# so no rho-free constant holds; R(R-rho)^{-2} is valid but not attained.
ratios, gaps = [], []
for dlt in [mp.mpf(10) ** (-e) for e in (1, 2, 3)]:
    rho = R3 * (1 - dlt)
    Nb = int(mp.nint(1 / dlt))
    ratio = Nb * (1 - dlt) ** (Nb - 1) / R3
    assert ratio <= R3 / (R3 - rho) ** 2, (dlt, ratio)
    ratios.append(ratio)
    gaps.append(R3 - rho)
assert ratios[0] > 1, ratios[0]
slp = loglog_slope(gaps, ratios)
assert abs(slp + 1) < mp.mpf('0.05'), slp
print(f"  (0f) part (iii) sharpness: (t/R)^N meets |g_n| <= C q^n and "
      f"|g_n'| <= R(R-rho)^{{-2}} C q^n; best |g_n'|/(C q^n) = {mp.nstr(ratios[0], 4)} > 1 at "
      f"rho=0.9R and grows with slope {mp.nstr(slp, 4)} in (R-rho)")


def En_pk(z, nn, k):
    r"""Normalized error E_n = D_{n,k}/(A_k R_k^{-n}) - 1 of Theorem 23(iii)."""
    return Dnk(dcos, z, nn, k) * Rk_cos(1 - 1 / z, k) ** nn / Ak_cos(z, k) - 1


# in situ: the proof of Theorem 23(iii) applies part (iii) to g_n = E_n on a disk
# B = D(z_*, R) inside Omega_r; both conclusions hold with M_n = max|E_n| on dB.
z_ctr, R_z, rho_z, kz = mp.mpf('0.7'), mp.mpf('0.1'), mp.mpf('0.05'), 1
ns_iii = (6, 12, 18, 24)
Ms, dmaxs = [], []
with mp.workdps(100):
    assert z_ctr - R_z > mp.mpf('0.5'), "B not inside Omega_1"
    for nn in ns_iii:
        Mn = max(abs(En_pk(z_ctr + R_z * mp.expj(2 * mp.pi * j / 16), nn, kz)) for j in range(16))
        inner = max(abs(En_pk(z_ctr + fr * R_z * mp.expj(2 * mp.pi * j / 8), nn, kz))
                    for j in range(8) for fr in (mp.mpf('0.2'), mp.mpf('0.5'), mp.mpf('0.9')))
        assert inner <= Mn, (nn, inner, Mn)                       # maximum principle
        dz = mp.mpf('1e-8')
        dmax = max(abs((En_pk(zz + dz, nn, kz) - En_pk(zz - dz, nn, kz)) / (2 * dz))
                   for zz in (z_ctr + rho_z, z_ctr - rho_z, z_ctr + rho_z * 1j,
                              z_ctr - rho_z * 1j))
        assert dmax <= R_z / (R_z - rho_z) ** 2 * Mn, (nn, dmax, Mn)   # Cauchy bound
        Ms.append(Mn)
        dmaxs.append(dmax)
q_fit = mp.e ** geo_slope(ns_iii, Ms)
assert q_fit < 1, q_fit                                            # M_n = O(q^n), q < 1
assert geo_slope(ns_iii, dmaxs) < 0, dmaxs                         # E_n' = O(q^n) as well
assert all(Ms[i + 1] < Ms[i] for i in range(len(Ms) - 1)), Ms
print(f"  (0f) part (iii) in situ (k=1, z_*=0.7, R=0.1, rho=0.05): max|E_n| on dB decays with "
      f"q = {mp.nstr(q_fit, 4)} < 1; |E_n| <= M_n inside and |E_n'| <= R(R-rho)^-2 M_n at "
      f"|z-z_*|=rho for n = {ns_iii}")

print("PASS: (0) Lemma 21 packet regularization")


# ===========================================================================
# (1) eq:exterior-level, thm:exterior-cluster(i), eq:uniform-exterior-gap
# ===========================================================================
print("=== (1) modulus gap s_k <= q_K s_{k+1} on Omega_r (eq:uniform-exterior-gap) ===")

for k in (1, 3):
    # p_r = 1/2 for cosine; compact real subset K of (p_r,1) plus z>1, z<0, complex z.
    zsK = [mp.mpf(s) for s in ('0.55', '0.6', '0.7', '0.8', '0.9', '0.95')]
    zs_gt1 = [mp.mpf(s) for s in ('1.5', '2', '5', '20')]
    zs_neg = [mp.mpf(s) for s in ('-0.5', '-2', '-10')]
    zs_cplx = [mp.mpf('0.7') + mp.mpf('0.3') * 1j, mp.mpf('2') + 1j,
               mp.mpf('-1') + 2j, mp.mpf('0.6') + mp.mpf('0.05') * 1j]
    qK = mp.mpf(0)
    for z in zsK + zs_gt1 + zs_neg + zs_cplx:
        c = 1 - 1 / z
        cl, allr = cos_cluster(c, k + 1)
        smods = [abs(t) for (_, t) in allr[:k + 2]]
        sk, sk1 = smods[k - 1], smods[k]                 # s_k, s_{k+1}
        assert sk < sk1 - mp.mpf('1e-25'), (k, z, sk, sk1)          # strict modulus gap
        # exactly k roots strictly inside the separating circle |t| = (s_k+s_{k+1})/2
        assert sum(1 for m in [abs(t) for (_, t) in allr] if m < (sk + sk1) / 2) == k, (k, z)
        if z in zsK:
            qK = max(qK, sk / sk1)
        if abs(mp.im(z)) > mp.mpf('1e-9'):               # nonreal z: ALL moduli distinct
            allm = sorted(abs(t) for (_, t) in allr[:k + 2])
            assert all(allm[i] < allm[i + 1] - mp.mpf('1e-25') for i in range(k + 1)), (k, z)
    assert qK < 1, (k, qK)
    print(f"  cosine k={k}: strict gap over (p_r,1) U (z>1) U (z<0) U complex z; "
          f"q_K = max s_k/s_{{k+1}} on K = {mp.nstr(qK, 8)} < 1")

# independent argument-principle count for cosine (real z in (p_r,1))
fpc_cos = lambda t: -mp.sin(2 * mp.sqrt(t)) / mp.sqrt(t)
for k in (1, 3):
    z = mp.mpf('0.7')
    c = 1 - 1 / z
    _, allr = cos_cluster(c, k + 1)
    smods = sorted(abs(t) for (_, t) in allr[:k + 2])
    R = (smods[k - 1] + smods[k]) / 2
    N = arg_principle_count(bes_f if False else mp.cos and (lambda t: mp.cos(2 * mp.sqrt(t))),
                            fpc_cos, c, R)
    assert abs(mp.im(N)) < mp.mpf('1e-6') and int(mp.re(N) + mp.mpf('0.5')) == k, (k, N)
    print(f"  cosine k={k}, z=0.7: argument principle counts {int(mp.re(N)+0.5)} = k roots "
          f"in |t|<(s_k+s_{{k+1}})/2 (independent of the closed form)")

# Bessel a=1: real cluster on (p_r,1), gap + argument-principle count
for r in (1, 2):
    k, tau, m, pr = bes_data(r)
    fpc_bes = lambda t: -mp.hyp0f1(2, -t)                # d/dt J_0(2 sqrt t)
    for z in [pr + (1 - pr) * mp.mpf(s) for s in ('0.25', '0.5', '0.8')]:
        c = 1 - 1 / z                                    # in (m_r, 0)
        rts = bes_real_roots(c, k + 2, float(tau) * 3 + 40)
        assert len(rts) >= k + 1, (r, z, len(rts))
        sk, sk1 = rts[k - 1], rts[k]
        assert sk < sk1, (r, z, sk, sk1)                 # gap (all roots real here)
        R = (sk + sk1) / 2
        N = arg_principle_count(bes_f, fpc_bes, c, R)
        assert abs(mp.im(N)) < mp.mpf('1e-5') and int(mp.re(N) + mp.mpf('0.5')) == k, (r, z, N)
    print(f"  Bessel a=1 r={r} (k={k}): real cluster on (p_r,1), strict gap; "
          f"argument principle confirms k roots inside")

print("PASS: (1) uniform exterior modulus gap")


# ===========================================================================
# (2) thm:exterior-cluster(ii), eq:exterior-R-infty:  R_k(z) = a_k/z + O(z^{-2})
# ===========================================================================
print("=== (2) exterior product R_k holomorphic, nonzero, R_k = a_k/z + O(z^{-2}) ===")

# a_1 = 1/d_1 = 1/2, a_3 = pi^4/2 (both > 0) for the neutral cosine
a_target = {1: mp.mpf('0.5'), 3: mp.pi ** 4 / 2}
for k in (1, 3):
    zs = [mp.mpf(10) ** e for e in (2, 3, 4, 5)]
    zR = [z * Rk_cos(1 - 1 / z, k) for z in zs]
    ak = a_target[k]
    assert abs(zR[-1] - ak) < mp.mpf('1e-3') * ak, (k, zR[-1], ak)     # z R_k -> a_k
    assert ak > 0
    resid = [Rk_cos(1 - 1 / z, k) - ak / z for z in zs]                # O(z^{-2}) correction
    slope = loglog_slope(zs, resid)
    assert abs(slope + 2) < mp.mpf('0.05'), (k, slope)                 # residual ~ z^{-2}
    # nonzero at finite points and single-valued (no monodromy along a small loop)
    for z in (mp.mpf('0.7'), mp.mpf('3'), mp.mpf('-2'), mp.mpf('1.5') + mp.mpf('0.4') * 1j):
        assert abs(Rk_cos(1 - 1 / z, k)) > mp.mpf('1e-12'), (k, z)
    z0 = mp.mpf('2') + mp.mpf('0.5') * 1j
    loop = [Rk_cos(1 - 1 / (z0 + mp.mpf('0.1') * mp.expj(2 * mp.pi * j / 12)), k) for j in range(13)]
    assert abs(loop[-1] - loop[0]) < mp.mpf('1e-20')                   # returns to start: single-valued
    print(f"  cosine k={k}: z R_k -> a_k = {mp.nstr(ak, 8)} > 0; residual slope "
          f"{mp.nstr(slope, 5)} (~ z^-2); nonzero, single-valued on a loop in Omega_r")

print("PASS: (2) exterior product asymptotic")


# ===========================================================================
# (3) eq:andreief-staircase: Andreief identity + Vandermonde evaluations (symbolic)
# ===========================================================================
print("=== (3) Andreief staircase identity, derived symbolically (eq:andreief-staircase) ===")


def andreief_identity(a_list, b_list):
    r"""det[L(x^{a_i+b_j})] = (1/k!) L^{tensor k}( det[x_c^{a_i}] det[x_c^{b_j}] ),
    the Andreief/Andreief-Heine identity, with L(x^p) represented by a free moment M_p."""
    k = len(a_list)
    xs = sp.symbols(f'x1:{k + 1}')
    Ma = sp.Matrix(k, k, lambda i, c: xs[c] ** a_list[i])
    Mb = sp.Matrix(k, k, lambda j, c: xs[c] ** b_list[j])
    poly = sp.Poly(sp.expand(Ma.det() * Mb.det()), *xs)
    rhs = 0
    for monom, coeff in poly.terms():
        term = coeff
        for c in range(k):
            term *= sp.Symbol(f'M_{monom[c]}')
        rhs += term
    rhs = rhs / sp.factorial(k)
    lhs = sp.Matrix(k, k, lambda i, j: sp.Symbol(f'M_{a_list[i] + b_list[j]}')).det()
    return sp.simplify(lhs - rhs) == 0


for a_list, b_list in [((0, 1), (2, 4)), ((0, 1, 2), (0, 2, 3))]:
    assert andreief_identity(a_list, b_list), (a_list, b_list)
print("  Andreief identity det[L(x^{a_i+b_j})] = (1/k!) L^{ox k}(det det) verified (k=2,3)")

# The two Vandermonde evaluations that turn Andreief into eq:andreief-staircase.
n = sp.Symbol('n')
for k in (2, 3):
    ts = sp.symbols(f't1:{k + 1}')
    Delta = sp.prod([(ts[b] - ts[a]) for a in range(k) for b in range(a + 1, k)])
    # det[t_a^{i-1}]_{i,a=1..k} = Delta(t)  (rows i=0..k-1 are the exponents 0..k-1)
    Vpos = sp.Matrix(k, k, lambda i, a: ts[a] ** i).det()
    assert sp.simplify(Vpos - Delta) == 0, k
    # n-free core: det[t_a^{-(j-1)}]_{j,a=1..k} = (-1)^{k(k-1)/2} Delta prod t_a^{-(k-1)}
    Mcore = sp.Matrix(k, k, lambda j, a: ts[a] ** (-j))       # exponents 0,-1,...,-(k-1)
    core_rhs = (-1) ** (k * (k - 1) // 2) * Delta * sp.prod([ts[a] ** (-(k - 1)) for a in range(k)])
    assert sp.simplify(Mcore.det() - core_rhs) == 0, k
    # column scaling t_a^{-(n+j)} = t_a^{-(n+1)} t_a^{-(j-1)} lifts the core to
    # det[t_a^{-(n+j)}] = (-1)^{k(k-1)/2} Delta prod t_a^{-(n+k)}; confirm at several n.
    Mneg = sp.Matrix(k, k, lambda j, a: ts[a] ** (-(n + (j + 1))))
    rhs = (-1) ** (k * (k - 1) // 2) * Delta * sp.prod([ts[a] ** (-n - k) for a in range(k)])
    subs = {ts[a]: sp.Rational(3 + 2 * a, 2) for a in range(k)}
    for nval in (5, 7, 13):
        s2 = dict(subs)
        s2[n] = nval
        assert sp.simplify((Mneg.det() - rhs).subs(s2)) == 0, (k, nval)
    print(f"  k={k}: det[t_a^{{i-1}}] = Delta and det[t_a^{{-(n+j)}}] = "
          f"(-1)^{{k(k-1)/2}} Delta prod t_a^{{-n-k}} (symbolic core + numeric in n)")

print("PASS: (3) Andreief staircase identity")


# ===========================================================================
# (5) eq:exterior-amplitude, collision safety, C_E split
#     (verified before (4) because (4) reuses the amplitude A_k)
# ===========================================================================
print("=== (5) amplitude A_k, collision safety, C_E split ===")

# (5a) exact residue-sum representation at k=1 (validates the (2 pi i)/sign bookkeeping
#      of eq:andreief-staircase): B_n = D_{n,1} = -sum_j t_j^{-n-1}/(z f'(t_j)).
for z in (mp.mpf('0.7'), mp.mpf('3'), mp.mpf('1.4') + mp.mpf('0.6') * 1j):
    c = 1 - 1 / z
    allr = cos_all_roots(c, 60)
    for n in (5, 8, 12):
        resid_sum = -sum(t ** (-n - 1) / (z * cos_fp(s)) for (s, t) in allr)
        assert abs(resid_sum - Dnk(dcos, z, n, 1)) < mp.mpf('1e-25') * (1 + abs(resid_sum)), (z, n)
print("  k=1: B_n = -sum_j t_j^{-n-1}/(z f'(t_j)) exactly (residue rep. matches recurrence)")

# (5b) A_k reproduces the D_{n,k} leading term: D_{n,k} R_k^n -> A_k, for k=1,3.
for k in (1, 3):
    for z in (mp.mpf('0.7'), mp.mpf('3')):
        c = 1 - 1 / z
        Rk = Rk_cos(c, k)
        Ak = Ak_cos(z, k)
        with mp.workdps(120):
            val = Dnk(dcos, z, k + 40, k) * Rk ** (k + 40)
        assert abs(val - Ak) < mp.mpf('1e-6') * abs(Ak), (k, z, val, Ak)
    print(f"  k={k}: A_k R_k^{{-n}} matches D_{{n,k}} leading term (eq:exterior-amplitude)")

# (5c) collision safety -- symbolic:  (t_+-t_-)^2/(f'(t_+)f'(t_-)) -> -4/f''(sigma)^2.
w, k2, k3, aa, bb = sp.symbols('w k2 k3 a b')


def _branch(eps):
    d = eps * w + aa * w ** 2 + bb * w ** 3
    # f(sigma+d) = c with c-m = (k2/2) w^2:  (k2/2) d^2 + (k3/6) d^3 = (k2/2) w^2
    eq = sp.expand(sp.Rational(1, 2) * k2 * d ** 2 + sp.Rational(1, 6) * k3 * d ** 3
                   - sp.Rational(1, 2) * k2 * w ** 2)
    sol = sp.solve([eq.coeff(w, 3), eq.coeff(w, 4)], [aa, bb], dict=True)[0]
    return d.subs(sol)


dp, dm = _branch(1), _branch(-1)
fp = lambda d: k2 * d + sp.Rational(1, 2) * k3 * d ** 2
lim = sp.limit(sp.simplify(((dp - dm) ** 2) / (fp(dp) * fp(dm))), w, 0)
assert sp.simplify(lim + 4 / k2 ** 2) == 0, lim
print(f"  symbolic: (t_+-t_-)^2/(f'(t_+)f'(t_-)) -> {sp.nsimplify(lim)} = -4/f''(sigma)^2")

# (5c) collision safety -- numeric: cosine internal collision t_{-1},t_1 -> sigma = tau_2 = pi^2
#      as z -> infinity (c -> 1); limit = -4/f''(pi^2)^2 = -4 pi^4.
sigma = mp.pi ** 2
fpp_sigma = cos_fpp(mp.pi)                                   # f''(pi^2) = -1/pi^2
assert abs(fpp_sigma + 1 / mp.pi ** 2) < mp.mpf('1e-30')
ratio_target = -4 / fpp_sigma ** 2                          # = -4 pi^4
vals = []
for z in (mp.mpf(10) ** e for e in (3, 5, 7)):
    c = 1 - 1 / z
    alpha = mp.acos(c)
    sm1, tm1 = -mp.pi + alpha / 2, (-mp.pi + alpha / 2) ** 2   # m=-1 root -> pi^2
    sp1, tp1 = mp.pi + alpha / 2, (mp.pi + alpha / 2) ** 2     # m=+1 root -> pi^2
    ratio = (tp1 - tm1) ** 2 / (cos_fp(sp1) * cos_fp(sm1))
    vals.append(ratio)
    # each denominator factor -> 0 (approach to the critical point) but the ratio stays finite
    assert abs(cos_fp(sp1)) < mp.mpf('1') and abs(cos_fp(sm1)) < mp.mpf('1')
assert abs(vals[-1] - ratio_target) < mp.mpf('1e-5') * abs(ratio_target), (vals[-1], ratio_target)
print(f"  numeric: cosine t_-1,t_1 collide at sigma=pi^2; ratio -> {mp.nstr(vals[-1], 10)} "
      f"= -4 pi^4 = {mp.nstr(ratio_target, 10)} (finite, nonzero)")


# (5d) C_E residue-split identity for the single-channel amplitude (reused verbatim from
#      old-messy/verify_proof_closures.check_CE_residue_decomposition), ties eq:exterior-amplitude
#      to the edge-packet C_E display.
def check_CE_residue_decomposition():
    k = 3
    p, t, n_ = sp.symbols("p t n")
    x1, x2 = sp.symbols("xi1 xi2")
    g1, g2, gt = sp.symbols("g1 g2 g_t")
    roots = [x1, x2, t]
    fprime = {x1: g1, x2: g2, t: gt}
    vander2 = sp.prod([(roots[b] - roots[a]) ** 2 for a in range(k) for b in range(a + 1, k)])
    denom = sp.prod([fprime[rr] * rr ** k for rr in roots])
    A_k = (-1) ** (k * (k + 1) // 2) * p ** (-k) * vander2 / denom
    R_k = sp.prod(roots)
    channel = A_k * R_k ** (-n_)
    Pi_E = x1 * x2
    Delta_E2 = (x2 - x1) ** 2
    prod_fp_E = g1 * g2
    W_E = ((1 / t - 1 / x1) ** 2) * ((1 / t - 1 / x2) ** 2)
    N = n_ - k + 2
    C_E_mag = p ** (-(k - 1)) * Pi_E ** (2 - k) * Delta_E2 / prod_fp_E
    proposed = C_E_mag * Pi_E ** (-n_) * t ** (-N) * W_E / (p * gt)
    ratio = sp.powsimp(sp.simplify(channel / proposed), force=True)
    assert ratio == (-1) ** (k * (k + 1) // 2), ratio
    subs = {x1: sp.Rational(3, 2), x2: sp.Rational(7, 2), t: sp.Rational(5, 2),
            g1: sp.Rational(2), g2: sp.Rational(-3), gt: sp.Rational(5),
            p: sp.Rational(4, 5), n_: 11}
    assert sp.simplify((channel / proposed).subs(subs) - (-1) ** (k * (k + 1) // 2)) == 0
    return (-1) ** (k * (k + 1) // 2 + 1)


eps_k = check_CE_residue_decomposition()
print(f"  C_E split (k=3): A_k R_k^{{-n}} = eps_k C_E Pi_E^{{-n}} t^{{-N}} W_E/(p f'(t)), eps_k={eps_k}")

print("PASS: (5) amplitude, collision safety, C_E split")


# ===========================================================================
# (4) thm:exterior-cluster(iii), eq:exterior-determinant-asymptotic
# ===========================================================================
print("=== (4) D_{n,k}(z) = A_k(z) R_k(z)^{-n}(1+O(q^n)); E_n, E_n' = O(q^n) ===")

for k in (1, 3):
    for z in [mp.mpf('0.7'), mp.mpf('2'), mp.mpf('5'), mp.mpf('1.5') + mp.mpf('0.4') * 1j]:
        ns = [k + d for d in (5, 20, 35, 50)]
        with mp.workdps(160):        # Rk, Ak, D all at one precision (consistent z-value)
            c = 1 - 1 / z
            Rk = Rk_cos(c, k)
            Ak = Ak_cos(z, k)
            En = [Dnk(dcos, z, nn, k) * Rk ** nn / Ak - 1 for nn in ns]
        assert all(abs(En[i + 1]) < abs(En[i]) for i in range(len(En) - 1)), (k, z, En)
        assert abs(En[-1]) < mp.mpf('1e-4'), (k, z, En[-1])
        s = geo_slope(ns, En)
        assert mp.re(s) < mp.mpf('-0.05'), (k, z, s)              # geometric: log|E_n| ~ n log q
        print(f"  k={k}, z={mp.nstr(z, 4)}: |E_n| -> {mp.nstr(abs(En[-1]), 3)}, "
              f"log-rate {mp.nstr(mp.re(s), 4)} < 0 (q = {mp.nstr(mp.e ** mp.re(s), 4)})")

# E_n' = O(q^n): z-derivative of the normalized error, real z, k=1 (central difference).
z0, k, dz = mp.mpf('0.7'), 1, mp.mpf('1e-8')


def En_real(z, nn):
    c = 1 - 1 / z
    return Dnk(dcos, z, nn, k) * Rk_cos(c, k) ** nn / Ak_cos(z, k) - 1


with mp.workdps(80):
    dvals = [(En_real(z0 + dz, nn) - En_real(z0 - dz, nn)) / (2 * dz) for nn in (6, 16, 26)]
assert abs(dvals[2]) < abs(dvals[1]) < abs(dvals[0]) and abs(dvals[2]) < mp.mpf('1e-3'), dvals
print(f"  k=1 z=0.7: |E_n'| decreasing {[mp.nstr(abs(v), 3) for v in dvals]} -> O(q^n)")

print("PASS: (4) exterior determinant asymptotic")


# ===========================================================================
# (6) lem:staircase-supercritical, eq:staircase-supercritical
# ===========================================================================
print("=== (6) supercritical one-cluster: D_{n,k}(p) = A R^{-n}(1+O(q^n)), zero-free on J ===")

# cosine (p_r = 1/2), J compact in (1/2, 1).
for (label, k) in [("cosine k=1", 1), ("cosine k=3", 3)]:
    J = [mp.mpf(s) for s in ('0.6', '0.75', '0.9')]
    for p in J:
        ns = [k + d for d in (10, 40, 70)]
        with mp.workdps(240):               # Rk, Ak, D at one precision (real p)
            c = 1 - 1 / p
            Rk = Rk_cos(c, k)
            Ak = Ak_cos(p, k)
            Ds = [Dnk(dcos, p, nn, k) for nn in ns]
            En = [Ds[i] * Rk ** ns[i] / Ak - 1 for i in range(len(ns))]
        assert abs(mp.im(Rk)) < mp.mpf('1e-30') and mp.re(Rk) > 0, (label, p, Rk)   # R(p) real, nonzero
        assert abs(mp.im(Ak)) < mp.mpf('1e-30') and mp.re(Ak) > 0, (label, p, Ak)   # A(p) > 0
        for D in Ds:                                                                # D_{n,k}(p) > 0 (zero-free on J)
            assert mp.re(D) > 0 and abs(mp.im(D)) < mp.mpf('1e-30'), (label, p, D)
        assert all(abs(En[i + 1]) < abs(En[i]) for i in range(len(En) - 1)), (label, p, En)
        assert abs(En[-1]) < mp.mpf('1e-4'), (label, p, En[-1])                     # uniform O(q^n)
    # continuity of A, R across J (finite difference bounded)
    dp = mp.mpf('1e-6')
    for p in J[:-1]:
        assert abs(Rk_cos(1 - 1 / (p + dp), k) - Rk_cos(1 - 1 / p, k)) < mp.mpf('1e-3'), (label, p)
        assert abs(Ak_cos(p + dp, k) - Ak_cos(p, k)) < mp.mpf('1e-2'), (label, p)
    print(f"  {label}: A,R real>0 & continuous on J; D_{{n,k}}(p) > 0 and D R^n -> A uniformly")

# Bessel supercritical (real cluster): D_{n,k}(p) > 0 and geometric one-cluster fit
for r in (1, 2):
    k, tau, m, pr = bes_data(r)
    fp_bes = lambda t: mp.diff(bes_f, t)
    for p in [pr + (1 - pr) * mp.mpf(s) for s in ('0.4', '0.7')]:
        c = 1 - 1 / p
        rts = bes_real_roots(c, k, float(tau) * 3 + 40)
        assert len(rts) == k, (r, p, len(rts))
        Rk = mp.fprod(rts)
        vander2 = mp.fprod([(rts[b] - rts[a]) ** 2 for a in range(k) for b in range(a + 1, k)]) if k > 1 else mp.mpf(1)
        Ak = sgnk(k) * p ** (-k) * vander2 / mp.fprod([fp_bes(rts[a]) * rts[a] ** k for a in range(k)])
        assert mp.re(Ak) > 0, (r, p, Ak)
        ns = [k + d for d in (10, 25, 40)]
        with mp.workdps(120):
            Ds = [Dnk(dbes, p, nn, k) for nn in ns]
        En = [Ds[i] * Rk ** ns[i] / Ak - 1 for i in range(len(ns))]
        for D in Ds:
            assert D > 0, (r, p, D)                                                 # zero-free on J
        assert all(abs(En[i + 1]) < abs(En[i]) for i in range(len(En) - 1)), (r, p, En)
        assert abs(En[-1]) < mp.mpf('1e-3'), (r, p, En[-1])
    print(f"  Bessel a=1 r={r} (k={k}): D_{{n,k}}(p) > 0 on J, one-cluster fit D R^n -> A > 0")

print("PASS: (6) supercritical one-cluster asymptotics")

print("ALL PASS")
