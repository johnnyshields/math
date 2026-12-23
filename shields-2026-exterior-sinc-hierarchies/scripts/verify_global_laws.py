#!/usr/bin/env python3
r"""Sections 8 (Global exterior inverse laws, sec:global) and 9 (Boundary phase and the bulk clock, sec:bulk-clock).

Model conventions (Sections 1 and 6-9).  For the 0F1 family
    f(t) = 0F1(;a;-t),   h = 1 - f,   F_p = 1/(1-p+p f) = 1/(1-p h) = sum_n B_n(p) t^n,
    B_n(p) = sum_{l=1}^n p^l [t^n] h(t)^l          (n >= 1),
    D_{n,k}(p) = det[ B_{n-i+j}(p) ]_{i,j=1}^k,     P_{n,k} = D_{n,k}/p^k,
with k = 2r-1.  P_{n,k} has the n-k simple zeros rho^{(k)}_{n,1} > ... > rho^{(k)}_{n,n-k}
in (0,p_r).  The exterior product R_k(z) is the product of the k smallest-modulus solutions
of h(t) = 1/z (holomorphic on Omega_r = C-hat minus [0,p_r]); X_k(w) = R_k(1/w) = a_k w + O(w^2).
mu_{n,r} = (1/(n-k)) sum_j delta_{rho}.  zeta_r(p) is the upper-half-plane rank-(k,k+1)
solution of f(zeta) = 1-1/p, and vartheta_r(p) = arg zeta_r(p) in (0,pi).
Two symbols: a = 1/2 gives f = cos(2 sqrt t) with p_r = 1/2 and CLOSED-FORM laws;
a = 1 gives f = J_0(2 sqrt t), a generic (non-closed-form) cross-check.

Labels/equations verified.
  Theorem 29  thm:global-staircase:
    eq:staircase-Stieltjes         G_{f,r}(z) = -R_k'/R_k = sum_i 1/(z^2 t_i h'(t_i));
                                   empirical (1/(n-k)) P'_{n,k}/P_{n,k} -> G (O(1/n)); k=1,3.
    eq:staircase-moment-transform  M_{f,r}(w) = w X_k'(w)/X_k(w) = sum_l m_l w^l.
    eq:exterior-Lagrange           M_{f,r}(w) = (1/2pi i) oint h/(t(h-w)) dt (germ at 0).
    eq:staircase-moments           m_l = (1/2pi i) oint dt/(t h^l); contour = Lagrange (r=1)
                                   = empirical power-sum limit.
    eq:staircase-power-sums        sum_j rho^l = n m_l + gamma_l + O(q^n) (affine, geometric err).
  Lemma 31  lem:staircase-boundary-pair:
                                   ranks k,k+1 a simple conjugate pair zeta_r,conj (Im>0);
                                   Pi_{k-1}>0; R_{k,+}=Pi_{k-1} conj(zeta_r) = lim R_k(p+i0).
  Lemma 32  lem:bulk-two-channel:
    eq:bulk-gap                    s_{k-1} < s_k = s_{k+1} < s_{k+2} on I.
    eq:staircase-bulk-phase        D_{n,k}(p) = 2 Re(A_{k,+} R_{k,+}^{-n}) + O(q^n);
                                   reconstruction from eq:exterior-amplitude, |arg R_{k,+}|=vartheta_r.
  Lemma 33  lem:bulk-clock / eq:staircase-clock:
                                   rho_{n,j}-rho_{n,j+1} = 1/(n mu'(rho_{n,j})) + O(n^-2).
  Corollary 34  cor:staircase-phase:
    eq:staircase-phase-law         mu([p,p_r]) = vartheta_r/pi; density = -vartheta_r'/pi
                                   = -(1/(pi p^2)) Im(1/(zeta_r f'(zeta_r))) > 0; empirical CDF.
    eq:staircase-edge-density      mu'(p) = (1/(2 sqrt C_r))(p_r-p)^{-1/2} + O(1).
    eq:staircase-edge-tail         mu([p_r-delta,p_r]) = sqrt(delta/C_r) + O(delta).
    eq:staircase-quantile          p_r - q_r(u) = C_r u^2 + O(u^3).
    eq:staircase-moment-asymptotic m_l ~ (1/2) sqrt(pi p_r/C_r) p_r^l l^{-1/2}.
                                   no atom at 0 (vartheta_r(p)->pi, tail->1); supp = [0,p_r].

Run:  python3 verify_global_laws.py
"""
import itertools

import mpmath as mp
import sympy as sp

mp.mp.dps = 50
TOL = lambda d: mp.mpf(10) ** (-d)


# ============================================================
#  Model and critical data
# ============================================================
def make_model(arat):
    a = mp.mpf(int(arat.p)) / mp.mpf(int(arat.q))
    return {
        "arat": arat,                                   # exact a for the sympy p-polynomials
        "a": a,
        "f":  lambda t: mp.hyp0f1(a, -t),
        "fp": lambda t: -mp.hyp0f1(a + 1, -t) / a,     # f'(t) = -(1/a) 0F1(a+1;-t)
        "h":  lambda t: 1 - mp.hyp0f1(a, -t),
        "hp": lambda t: mp.hyp0f1(a + 1, -t) / a,       # h'(t) = -f'(t)
    }

def critical_data(model, r):
    a, f = model["a"], model["f"]
    tauhat = mp.besseljzero(a, 2 * r - 1) ** 2 / 4       # tau_{2r-1} = j_{a,2r-1}^2/4
    m_r = f(tauhat)
    p_r = 1 / (1 - m_r)
    fpp = mp.diff(f, tauhat, 2)
    C_r = mp.pi ** 2 / 2 * p_r ** 2 * fpp * tauhat ** 2  # eq. C_r of sec:main
    return tauhat, m_r, p_r, C_r


# ============================================================
#  Power series of h and the p-polynomials B_n, D_{n,k}, P_{n,k}
# ============================================================
def hseries(a, N):
    a = mp.mpf(a)
    return [mp.mpf(0)] + [(-1) ** (j + 1) / (mp.factorial(j) * mp.rf(a, j)) for j in range(1, N + 1)]

def _conv(A, B, N):
    C = [mp.mpf(0)] * (N + 1)
    for i in range(min(len(A), N + 1)):
        if A[i] == 0:
            continue
        for j in range(min(len(B), N + 1 - i)):
            C[i + j] += A[i] * B[j]
    return C

# The p-polynomials carry a near-total cancellation (deg D_{n,k} = n, not kn), so they
# are built with EXACT rational arithmetic in sympy; mpf coefficient arithmetic loses the
# cancellation to rounding.  a is rational for both symbols, so this is exact.
_Bcache = {}
def _B_syms(arat, maxn):
    """B_0(p),...,B_maxn(p) as sympy polynomials, cached per parameter a."""
    cached = _Bcache.get(arat)
    if cached is None or len(cached[1]) <= maxn:
        p = sp.symbols('p')
        B = [sp.Integer(1)]
        for n in range(1, maxn + 1):
            rhs = sum((-1) ** (j + 1) / (sp.factorial(j) * sp.rf(arat, j)) * B[n - j]
                      for j in range(1, n + 1))
            B.append(sp.expand(p * rhs))               # B_n = p sum (-1)^{j+1} d_j B_{n-j}
        _Bcache[arat] = (p, B)
        cached = _Bcache[arat]
    return cached

def _rat_mpf(x):
    q = sp.Rational(x)
    return mp.mpf(int(q.p)) / mp.mpf(int(q.q))

_PDcache = {}
def PD_nk(arat, n, k):
    """(D_{n,k}, P_{n,k}=D/p^k) as ascending-in-p mpf coefficient lists (exact via sympy).

    D_{n,k} is divisible by p^k exactly, so P is obtained by dropping the k lowest
    (identically zero) coefficients -- no rational cancellation needed.
    """
    hit = _PDcache.get((arat, n, k))
    if hit is not None:
        return hit
    p, B = _B_syms(arat, n + k)
    detD = sp.Matrix([[B[n - i + j] for j in range(1, k + 1)]
                      for i in range(1, k + 1)]).det()
    poly = sp.Poly(sp.expand(detD), p)
    Dc = [_rat_mpf(c) for c in poly.all_coeffs()[::-1]]            # ascending in p
    assert all(c == 0 for c in Dc[:k]), ("D not divisible by p^k", arat, n, k, Dc[:k])
    Pc = Dc[k:]                                                    # P = D / p^k
    _PDcache[(arat, n, k)] = (Dc, Pc)
    return Dc, Pc

def peval(coeffs, x):
    r = mp.mpf(0)
    for c in reversed(coeffs):
        r = r * x + c
    return r

def pderiv(coeffs):
    return [i * coeffs[i] for i in range(1, len(coeffs))]

def real_roots_in(coeffs, lo, hi, M):
    """Real roots of the p-polynomial on (lo,hi) by grid sign change + bisection."""
    xs = [lo + (hi - lo) * i / M for i in range(M + 1)]
    vals = [peval(coeffs, x) for x in xs]
    out = []
    for i in range(M):
        if vals[i] == 0:
            out.append(xs[i])
        elif mp.sign(vals[i]) != mp.sign(vals[i + 1]):
            out.append(mp.findroot(lambda p: peval(coeffs, p), (xs[i], xs[i + 1]),
                                   solver="bisect", tol=TOL(mp.mp.dps // 2)))
    return sorted(out)

def power_sums(coeffs, L):
    """Newton's identities: p_m = sum_j rho_j^m for the roots of the p-polynomial."""
    D = len(coeffs) - 1
    lead = coeffs[D]
    e = [mp.mpf(0)] * (L + 1); e[0] = mp.mpf(1)
    for m in range(1, L + 1):
        e[m] = (-1) ** m * coeffs[D - m] / lead if m <= D else mp.mpf(0)
    ps = [mp.mpf(0)] * (L + 1)
    for m in range(1, L + 1):
        s = (-1) ** (m - 1) * m * e[m]
        for i in range(1, m):
            s += (-1) ** (i - 1) * e[i] * ps[m - i]
        ps[m] = s
    return ps


# ============================================================
#  Exterior product R_k and the smallest-modulus level solutions
# ============================================================
def level_solutions(hs, model, rhs, N=70):
    """Solutions of h(t) = rhs (rhs = 1/z), sorted by modulus, validated with the exact h."""
    poly = hs[:N + 1][:]
    poly[0] = poly[0] - rhs
    rts = mp.polyroots(list(reversed(poly)), maxsteps=600, extraprec=140)
    rts = sorted((mp.mpc(w) for w in rts), key=lambda w: abs(w))
    h = model["h"]
    return [w for w in rts if abs(h(w) - rhs) < TOL(14)]

def Ek(hs, model, z, k, N=70):
    sols = level_solutions(hs, model, 1 / z, N)
    assert len(sols) >= k + 1, "insufficient validated level solutions"
    return sols[:k]

def Rk(hs, model, z, k, N=70):
    prod = mp.mpc(1)
    for t in Ek(hs, model, z, k, N):
        prod *= t
    return prod

def choose_R(hs, model, k, N=70):
    """Radius of a contour enclosing exactly the k smallest-modulus zeros of h (w/ mult).

    The smallest zero of h sits at the origin (h(0)=0), so the geometric mean would
    collapse; the midpoint between the k-th enclosed modulus and the next one is safe.
    """
    zeros = sorted((abs(w) for w in level_solutions(hs, model, mp.mpf(0), N)))
    return (max(zeros[:k]) + zeros[k]) / 2


# ============================================================
#  Neutral (a = 1/2) closed forms
# ============================================================
def cy(p):        return mp.acosh(1 / mp.sqrt(2 * p))         # y(p)
def ca(r):        return (2 * r - 1) * mp.pi / 2               # a_r
def czeta(p, r):  return (ca(r) + 1j * cy(p)) ** 2             # zeta_r(p)  (UHP)
def ctheta(p, r): return 2 * mp.atan(cy(p) / ca(r))           # vartheta_r(p)
def cdensity(p, r):                                           # d mu/dp (eq:neutral-staircase-density)
    y, a = cy(p), ca(r)
    return a / (mp.pi * p * mp.tanh(y) * (a ** 2 + y ** 2))
def ctail(p, r):  return 2 / mp.pi * mp.atan(cy(p) / ca(r))   # mu([p,1/2]) (eq:neutral-staircase-tail)
def cquantile(u, r): return 1 / (2 * mp.cosh(ca(r) * mp.tan(mp.pi * u / 2)) ** 2)


def slope(errs, ns):
    """log-log slope of |errs| against ns (for O(n^-k) rate fits)."""
    return (mp.log(errs[-1]) - mp.log(errs[0])) / (mp.log(ns[-1]) - mp.log(ns[0]))


print(f"[dps={mp.mp.dps}]  neutral cosine a=1/2, Bessel a=1")
cos_m = make_model(sp.Rational(1, 2))
bes_m = make_model(sp.Rational(1))

# sanity: cosine critical data matches the closed forms of cor:neutral-staircase-global
for r in (1, 2, 3):
    tauhat, m_r, p_r, C_r = critical_data(cos_m, r)
    assert abs(tauhat - ca(r) ** 2) < TOL(30), ("tauhat", r)
    assert abs(p_r - mp.mpf(1) / 2) < TOL(30), ("p_r=1/2", r)
    assert abs(C_r - mp.pi ** 2 * ca(r) ** 2 / 8) < TOL(25), ("C_r", r, C_r)
print("PASS: cosine critical data  tauhat_r=a_r^2, p_r=1/2, C_r=pi^2 a_r^2/8 (r=1,2,3)")


# ============================================================
#  CHECK 1 -- Theorem 29 (thm:global-staircase)
# ============================================================
print("\n=== Theorem 29 (thm:global-staircase) ===")

def moment_contour(hs, model, k, L, N=70):
    """m_l = (1/2pi) int_0^2pi dtheta / h(R e^{i theta})^l, R enclosing the k smallest h-zeros."""
    h = model["h"]
    R = choose_R(hs, model, k, N)
    seg = [mp.mpf(0), mp.pi / 2, mp.pi, 3 * mp.pi / 2, 2 * mp.pi]
    out = []
    for l in range(L + 1):
        val = mp.quad(lambda th: 1 / h(R * mp.expj(th)) ** l, seg) / (2 * mp.pi)
        out.append(val)
    return out  # out[l] = m_l  (m_0 = 1)

def moments_lagrange(hs, L):
    """r=1 moments m_l = [t^l](t/h)^l via the series t/h (eq:staircase-moments, rank one)."""
    N = L + 1                                    # phi orders 0..L (inclusive)
    H = [hs[j + 1] for j in range(N)]            # h/t = sum h_{j+1} t^j, H[0]=d_1
    phi = [mp.mpf(0)] * N                         # phi = t/h = 1/H
    phi[0] = 1 / H[0]
    for m in range(1, N):
        s = sum(H[i] * phi[m - i] for i in range(1, m + 1))
        phi[m] = -s / H[0]
    out = [mp.mpf(1)]
    for l in range(1, L + 1):
        pw = [mp.mpf(1)]                          # phi^l truncated to order l
        for _ in range(l):
            pw = _conv(pw, phi, l)
        out.append(pw[l])
    return out

# cosine power series, sized once for every k=1 and k=3 use below (max index n+k-1)
hs_cos = hseries(cos_m["a"], 76)

# --- 1(d)+(a): moments contour == Lagrange (r=1) == empirical; validate contour routine ---
L = 5
m_contour_r1 = moment_contour(hs_cos, cos_m, 1, L)
m_lagrange_r1 = moments_lagrange(hs_cos, L)
for l in range(L + 1):
    assert abs(m_contour_r1[l] - m_lagrange_r1[l]) < TOL(12), ("contour vs Lagrange", l)
# symbolic (sympy) route: m_l = [t^l](t/h)^l, t = u^2, matches the contour value
u = sp.symbols('u')
toh = sp.series((u ** 2) / (1 - sp.cos(2 * u)), u, 0, 2 * L + 3).removeO()   # t/h as u-series
for l in (1, 2, 3):
    m_sym = sp.series(toh ** l, u, 0, 2 * l + 1).removeO().coeff(u, 2 * l)   # [t^l](t/h)^l
    assert abs(complex(m_sym) - complex(m_contour_r1[l])) < 1e-12, ("symbolic moment", l)
print(f"PASS: eq:staircase-moments  contour == Lagrange == symbolic (r=1); m_1={mp.nstr(m_contour_r1[1],10)}")

# empirical power-sum limit (1/(n-k)) sum rho^l -> m_l  (r=1, k=1)
for l in (1, 2):
    vals = []
    for n in (24, 48):
        _, P = PD_nk(cos_m["arat"], n, 1)
        vals.append(power_sums(P, l)[l] / (n - 1))
    assert abs(vals[-1] - m_contour_r1[l]) < mp.mpf("0.02"), ("empirical m_l", l, vals)
print("PASS: eq:staircase-moments  (1/(n-k)) sum rho^l -> m_l empirically (r=1, l=1,2)")

# --- k=3 (r=2) moments: contour cross-checked against empirical power-sum increments ---
m_contour_r2 = moment_contour(hs_cos, cos_m, 3, 3)
for l in (1, 2):
    incr = []
    for n in (18, 19, 20, 21, 22):                                # step 1: single-n increment -> m_l
        _, P = PD_nk(cos_m["arat"], n, 3)
        incr.append(power_sums(P, l)[l])
    dinc = [incr[i] - incr[i - 1] for i in range(1, len(incr))]   # -> m_l
    assert abs(dinc[-1] - m_contour_r2[l]) < mp.mpf("2e-3"), ("k=3 contour vs increment", l, dinc[-1], m_contour_r2[l])
print(f"PASS: eq:staircase-moments (k=3) contour == power-sum increment; m_1={mp.nstr(m_contour_r2[1],8)}")

# --- eq:staircase-power-sums: sum rho^l = n m_l + gamma_l + O(q^n) (affine; geometric residual) ---
# Consecutive-n ladders.  First difference S(n+1)-S(n) -> m_l (affine leading term); the
# second difference S(n+2)-2S(n+1)+S(n) annihilates n m_l + gamma_l and equals the O(q^n)
# residual, so it is either machine-zero (exact affine, r=1) or decays geometrically (r=2).
for (model, hs, ks, ns, mm) in [
    (cos_m, hs_cos, 1, (28, 29, 30, 31, 32), m_contour_r1),
    (cos_m, hs_cos, 3, (18, 19, 20, 21, 22), m_contour_r2),
]:
    l = 1
    S = []
    for n in ns:
        _, P = PD_nk(model["arat"], n, ks)
        S.append(power_sums(P, l)[l])
    incr = [S[i] - S[i - 1] for i in range(1, len(S))]                # -> m_l
    assert abs(incr[-1] - mm[l]) < mp.mpf("1e-3"), ("power-sum first diff -> m_l", ks, incr[-1], mm[l])
    d2 = [abs(S[i] - 2 * S[i - 1] + S[i - 2]) for i in range(2, len(S))]   # -> 0 (O(q^n) residual)
    geom = d2[-1] < mp.mpf("1e-40") or d2[-1] < d2[0]                 # exact-affine or geometric decay
    assert geom and d2[-1] < mp.mpf("1e-2"), ("power-sum residual O(q^n)", ks, d2)
    print(f"PASS: eq:staircase-power-sums  sum rho^l = n m_l + gamma_l + O(q^n) (k={ks}): "
          f"|incr-m_1|={mp.nstr(abs(incr[-1]-mm[l]),3)}, |2nd-diff| {mp.nstr(d2[0],3)} -> {mp.nstr(d2[-1],3)}")

# --- eq:staircase-Stieltjes: G(z) = -R_k'/R_k = sum_i 1/(z^2 t_i h'(t_i)); moments + empirical ---
def G_closed(hs, model, z, k, N=70):
    hp = model["hp"]
    return sum(1 / (z ** 2 * t * hp(t)) for t in Ek(hs, model, z, k, N))

for (model, hs, ks, p_r, zs, ns) in [
    (cos_m, hs_cos, 1, mp.mpf(1) / 2, [mp.mpf("0.9"), mp.mpf("2.5"), 1 + 1j], (20, 40)),
    (cos_m, hs_cos, 3, mp.mpf(1) / 2, [mp.mpf("0.9"), mp.mpf("3.0")], (16, 40)),
    (bes_m, hseries(1, 44), 1, None, [mp.mpf("0.95"), mp.mpf("3.0")], (20, 40)),
]:
    hsB = hs
    for z in zs:
        Gc = G_closed(hsB, model, z, ks)
        # independent route: moment expansion sum_l m_l z^{-l-1} at large |z|
        if abs(z) > 2:
            m_here = moment_contour(hsB, model, ks, 8)
            Gm = sum(m_here[l] * z ** (-l - 1) for l in range(9))
            assert abs(Gc - Gm) < mp.mpf("1e-6"), ("Stieltjes vs moment expansion", ks, z, Gc, Gm)
        # empirical (1/(n-k)) P'/P -> G
        errs = []
        for n in ns:
            _, P = PD_nk(model["arat"], n, ks)
            emp = peval(pderiv(P), z) / peval(P, z) / (n - ks)
            errs.append(abs(emp - Gc))
        assert errs[-1] < errs[0] and errs[-1] < mp.mpf("2e-2"), ("Stieltjes empirical", ks, z, errs)
    print(f"PASS: eq:staircase-Stieltjes  G=-R_k'/R_k=sum 1/(z^2 t h') (a={mp.nstr(model['a'],3)}, k={ks}); "
          f"moment-expansion + empirical P'/P (O(1/n))")

# --- eq:exterior-Lagrange & eq:staircase-moment-transform ---
def Xk(hs, model, w, k, N=70):
    sols = sorted(level_solutions(hs, model, w, N), key=lambda t: abs(t))[:k]
    prod = mp.mpc(1)
    for t in sols:
        prod *= t
    return prod

for (model, hs, ks, R_from) in [(cos_m, hs_cos, 1, None), (cos_m, hs_cos, 3, None)]:
    m_here = moment_contour(hs, model, ks, 6)
    R = choose_R(hs, model, ks)
    h = model["h"]
    for w in (mp.mpf("0.05"), mp.mpf("0.1")):
        # eq:exterior-Lagrange: (1/2pi) int dtheta * h/(h-w) on |t|=R  == sum m_l w^l
        seg = [mp.mpf(0), mp.pi / 2, mp.pi, 3 * mp.pi / 2, 2 * mp.pi]
        lag = mp.quad(lambda th: h(R * mp.expj(th)) / (h(R * mp.expj(th)) - w), seg) / (2 * mp.pi)
        Msum = sum(m_here[l] * w ** l for l in range(7))
        assert abs(lag - Msum) < mp.mpf("1e-5"), ("exterior-Lagrange", ks, w, lag, Msum)
        # eq:staircase-moment-transform: M(w) = w X_k'(w)/X_k(w)
        dw = w * mp.mpf("1e-6")
        dlogX = (mp.log(Xk(hs, model, w + dw, ks)) - mp.log(Xk(hs, model, w - dw, ks))) / (2 * dw)
        Mtrans = w * dlogX
        assert abs(Mtrans - Msum) < mp.mpf("1e-3"), ("moment-transform", ks, w, Mtrans, Msum)
    print(f"PASS: eq:exterior-Lagrange & eq:staircase-moment-transform  "
          f"contour = w X_k'/X_k = sum m_l w^l (k={ks})")


# ============================================================
#  CHECK 1c -- Corollary 30 (cor:exterior-potential)
#     eq:exterior-log-product (8.6)  log(X_k(w)/(a_k w)) = sum_{l>=1} m_l w^l / l
#     eq:exterior-riesz       (8.7)  U_{f,r}(z) = -log|R_k(z)/a_k| = int log|z-p| dmu(p),
#                                    mu = (1/2pi) Laplacian U  (distributional)
# ============================================================
print("\n=== Corollary 30 (cor:exterior-potential) ===")

# Integrals against mu are taken in the quantile variable.  The density diverges at BOTH
# ends of (0,p_r) -- as (p_r-p)^{-1/2} at the edge and as p->0 -- so integrating it
# directly loses mass (total mass comes out 0.9754).  With q(u)=cquantile(u,r) the
# descending quantile, int g dmu = int_0^1 g(q(u)) du is smooth on [0,1].
def dmu_q(g, r):
    return mp.quad(lambda u: g(cquantile(u, r)), [0, mp.mpf("0.5"), 1])


for r in (1, 2):
    k = 2 * r - 1
    p_r = mp.mpf(1) / 2
    # the substitution itself: the quantile inverts the closed-form tail, and mass is 1
    for u in (mp.mpf("0.1"), mp.mpf("0.5"), mp.mpf("0.9")):
        assert abs(ctail(cquantile(u, r), r) - u) < TOL(20), ("quantile inverts tail", r, u)
    assert abs(dmu_q(lambda p: mp.mpf(1), r) - 1) < TOL(15), ("total mass 1", r)

    # a_k from X_k(w) = a_k w + O(w^2), cross-checked against the exterior product at infinity
    w0 = mp.mpf("1e-8")
    a_k = Xk(hs_cos, cos_m, w0, k) / w0
    assert abs(mp.im(a_k)) < TOL(12) * abs(a_k) and mp.re(a_k) > 0, ("a_k real positive", r)
    a_k = mp.re(a_k)
    z_far = mp.mpf(10) ** 7
    assert abs(z_far * Rk(hs_cos, cos_m, z_far, k) - a_k) < mp.mpf("1e-4") * a_k, ("a_k = lim zR_k", r)
    # closed form for the cosine: a_k = (1/d_1) prod_{j=1}^{r-1} (j pi)^4,  d_1 = 2
    a_closed = mp.mpf(1) / 2
    for j in range(1, r):
        a_closed *= (j * mp.pi) ** 4
    assert abs(a_k - a_closed) < mp.mpf("1e-6") * a_closed, ("a_k closed form", r, a_k, a_closed)

    # (8.6) the log-product series, with its truncation RATE asserted.  m_l <= p_r^l, so
    # truncating at L leaves at most (p_r w)^{L+1}/((L+1)(1-p_r w)) for |w| < 1/p_r.
    #
    # The exact a_k and X_k are used here, not their polyroots estimates.  Both estimates
    # are asserted against the closed forms just above / just below, but they are only
    # accurate to ~1e-9, and an error d in a_k passes straight into log(X_k/(a_k w)) as
    # d/a_k -- which at w=0.3 swamps the mathematical bound of 9.3e-11 and would turn a
    # rate test into a test of the root-finder.
    L = 10
    mom = [dmu_q(lambda p, l=l: p ** l, r) for l in range(L + 1)]
    assert abs(mom[1] - dmu_q(lambda p: p, r)) < TOL(20), "moment routine self-consistent"
    for w in (mp.mpf("0.3"), mp.mpf("0.8"), mp.mpf("1.4")):
        if r == 1:
            Xw = mp.asin(mp.sqrt(w / 2)) ** 2                 # X_1 = chi, closed for a=1/2
            assert abs(Xk(hs_cos, cos_m, w, 1) - Xw) < mp.mpf("1e-8"), \
                ("X_1 polyroots route agrees with closed chi", w)
        else:
            Xw = Xk(hs_cos, cos_m, w, k)
        lhs = mp.log(Xw / (a_closed * w))
        assert abs(mp.im(lhs)) < TOL(8), ("log-product real on (0,1/p_r)", r, w)
        parts = []
        for Lp in (2, 5, 10):
            res = abs(mp.re(lhs) - mp.fsum(mom[l] * w ** l / l for l in range(1, Lp + 1)))
            bound = (p_r * w) ** (Lp + 1) / ((Lp + 1) * (1 - p_r * w))
            # k=3 still reaches X_k by polyroots, so allow that route's measured floor.
            allowed = bound if r == 1 else bound + mp.mpf("1e-8")
            assert res < allowed, ("8.6 truncation rate", r, float(w), Lp, res, allowed)
            parts.append(res)
        assert parts[0] > parts[1] > parts[2], ("8.6 series converges", r, float(w), parts)
    print(f"PASS: eq:exterior-log-product  log(X_k(w)/(a_k w)) = sum m_l w^l/l, truncation "
          f"<= (p_r w)^{{L+1}}/((L+1)(1-p_r w)) (r={r}, k={k}, a_k={mp.nstr(a_k, 8)})")

    # (8.7) the Riesz identity off [0,p_r]: two independent routes to the same potential.
    # At r=1 the exterior product is the closed inverse, R_1(z) = chi(1/z), so the identity
    # is testable to full precision; at k=3 it goes through polyroots and carries that floor.
    def U_pot(z, k=k, r=r, a_closed=a_closed):
        Rz = mp.asin(mp.sqrt(1 / z / 2)) ** 2 if r == 1 else Rk(hs_cos, cos_m, z, k)
        return -mp.log(abs(Rz / a_closed))

    if r == 1:      # the closed branch must agree with the root-product route
        for z in (mp.mpf(3), mp.mpc(1, 2)):
            assert abs(mp.asin(mp.sqrt(1 / z / 2)) ** 2 - Rk(hs_cos, cos_m, z, 1)) < mp.mpf("1e-8"), \
                ("R_1 closed vs polyroots", z)
    tol_riesz = mp.mpf("1e-20") if r == 1 else mp.mpf("1e-7")
    for z in (mp.mpf(3), mp.mpf(-1), mp.mpf(-25), mp.mpc(1, 2), mp.mpc("0.6", "0.7")):
        u = U_pot(z)
        v = dmu_q(lambda p: mp.log(abs(z - p)), r)
        assert abs(u - v) < tol_riesz, ("8.7 Riesz identity", r, z, u, v)
    # the distributional half is not directly checkable; assert instead the two facts the
    # proof uses -- U is harmonic off [0,p_r], and U(z) = log|z| + o(1) at infinity.
    for z in (mp.mpc(2, 1), mp.mpc(-3, "0.5")):
        hh = mp.mpf("1e-5")
        lap = (U_pot(z + hh) + U_pot(z - hh)
               + U_pot(z + 1j * hh) + U_pot(z - 1j * hh) - 4 * U_pot(z)) / hh ** 2
        assert abs(lap) < mp.mpf("1e-2"), ("U harmonic off [0,p_r]", r, z, lap)
    far = [abs(U_pot(z) - mp.log(abs(z))) for z in (mp.mpf(10), mp.mpf(100), mp.mpf(1000))]
    assert far[0] > far[1] > far[2] and far[-1] < mp.mpf("1e-3"), ("U = log|z|+o(1)", r, far)
    print(f"PASS: eq:exterior-riesz  -log|R_k/a_k| = int log|z-p| dmu off [0,p_r]; U harmonic "
          f"there and = log|z|+o(1) at infinity (r={r}, k={k})")


# ============================================================
#  CHECK 2 -- Lemma 31 (lem:staircase-boundary-pair)
# ============================================================
print("\n=== Lemma 31 (lem:staircase-boundary-pair) ===")
for (model, hs, r) in [(cos_m, hs_cos, 1), (cos_m, hs_cos, 2), (bes_m, hseries(1, 60), 1)]:
    k = 2 * r - 1
    _, _, p_r, _ = critical_data(model, r)
    for p in (p_r * mp.mpf("0.4"), p_r * mp.mpf("0.75")):
        sols = level_solutions(hs, model, 1 / p, N=70)            # h(t)=1/p, sorted by modulus
        s = [abs(w) for w in sols]
        # ranks k,k+1 equal modulus and complex-conjugate (the boundary pair)
        assert abs(s[k - 1] - s[k]) < TOL(10) * s[k], ("s_k=s_{k+1}", model["a"], r, p)
        zk, zk1 = sols[k - 1], sols[k]
        assert abs(zk - mp.conj(zk1)) < TOL(9) * abs(zk), ("conjugate pair", r, p)
        assert abs(mp.im(zk)) > TOL(6) * abs(zk), ("nonreal pair", r, p)
        zeta = zk if mp.im(zk) > 0 else zk1                       # zeta_r in UHP
        # Pi_{k-1} = product of the first k-1 roots > 0
        Pi = mp.mpc(1)
        for w in sols[:k - 1]:
            Pi *= w
        assert abs(mp.im(Pi)) < TOL(9) * (abs(Pi) + 1) and mp.re(Pi) > 0, ("Pi_{k-1}>0", r, p, Pi)
        # R_{k,+} = Pi_{k-1} conj(zeta_r) = lim_{eps->0+} R_k(p + i eps)
        Rk_plus_claim = mp.re(Pi) * mp.conj(zeta)
        Rk_boundary = Rk(hs, model, p + mp.mpf("1e-9") * 1j, k, N=70)
        assert abs(Rk_boundary - Rk_plus_claim) < mp.mpf("1e-4") * abs(Rk_plus_claim), \
            ("R_{k,+}", model["a"], r, p, Rk_boundary, Rk_plus_claim)
        # cosine: cross-check zeta_r against the closed form
        if model is cos_m:
            assert abs(zeta - czeta(p, r)) < TOL(9) * abs(zeta), ("closed zeta_r", r, p)
    print(f"PASS: simple conjugate pair at ranks k,k+1 (Im>0); Pi_{{k-1}}>0; "
          f"R_{{k,+}}=Pi_{{k-1}} conj(zeta_r)=lim R_k(p+i0)  (a={mp.nstr(model['a'],3)}, r={r})")


# ============================================================
#  CHECK 3 -- Lemma 32 (lem:bulk-two-channel)
# ============================================================
print("\n=== Lemma 32 (lem:bulk-two-channel) ===")

def amplitude_plus(sel, z, model):
    """eq:exterior-amplitude A_k for the selected k-root packet sel (the +i0 boundary values)."""
    k = len(sel)
    fp = model["fp"]
    vpr = mp.mpc(1)
    for b in range(k):
        for a_ in range(b):
            vpr *= (sel[b] - sel[a_]) ** 2
    den = mp.mpc(1)
    for t in sel:
        den *= fp(t) * t ** k
    return mp.mpc(-1) ** (k * (k + 1) // 2) * z ** (-k) * vpr / den

# 3a: eq:bulk-gap  s_{k-1} < s_k = s_{k+1} < s_{k+2}
for (model, hs, r) in [(cos_m, hs_cos, 1), (cos_m, hs_cos, 2)]:
    k = 2 * r - 1
    _, _, p_r, _ = critical_data(model, r)
    for p in (p_r * mp.mpf("0.35"), p_r * mp.mpf("0.6"), p_r * mp.mpf("0.85")):
        s = sorted(abs(w) for w in level_solutions(hs, model, 1 / p, N=70))
        if k >= 3:
            assert s[k - 2] < s[k - 1] * (1 - TOL(8)), ("s_{k-1}<s_k", r, p)
        assert abs(s[k - 1] - s[k]) < TOL(9) * s[k], ("s_k=s_{k+1}", r, p)
        assert s[k] < s[k + 1] * (1 - TOL(8)), ("s_{k+1}<s_{k+2}", r, p)
    print(f"PASS: eq:bulk-gap  s_{{k-1}} < s_k = s_{{k+1}} < s_{{k+2}} on I (r={r}, k={k})")

# 3b: eq:staircase-bulk-phase  D_{n,k}(p) = 2 Re(A_{k,+} R_{k,+}^{-n}) + O(q^n)
for r in (1, 2):
    k = 2 * r - 1
    hs = hs_cos
    p_r = mp.mpf(1) / 2
    for p in (mp.mpf("0.22"), mp.mpf("0.38")):
        y = cy(p)
        sel = []
        for j in range(1, r):
            sel += [(ca(j) + 1j * y) ** 2, (ca(j) - 1j * y) ** 2]
        sel.append(mp.conj(czeta(p, r)))                          # +i0 boundary selects conj(zeta_r)
        Rkp = mp.mpc(1)
        for t in sel:
            Rkp *= t
        Akp = amplitude_plus(sel, p, cos_m)
        # |arg R_{k,+}| = vartheta_r  and  |R_{k,+}| = Pi_{k-1}(a_r^2+y^2)
        assert abs(abs(mp.arg(Rkp)) - ctheta(p, r)) < TOL(8), ("arg R_{k,+}", r, p)
        Pi = mp.mpf(1)
        for j in range(1, r):
            Pi *= (ca(j) ** 2 + y ** 2) ** 2
        assert abs(abs(Rkp) - Pi * (ca(r) ** 2 + y ** 2)) < TOL(8) * abs(Rkp), ("|R_{k,+}|", r, p)
        # reconstruction vs exact D_{n,k}
        rel = []
        for n in (24, 40) if r == 1 else (16, 22):
            D, _P = PD_nk(cos_m["arat"], n, k)
            exact = peval(D, p)
            recon = 2 * mp.re(Akp * Rkp ** (-n))
            rel.append(abs(exact - recon) / abs(exact))
        assert rel[-1] < rel[0] and rel[-1] < mp.mpf("1e-2"), ("bulk-phase reconstruction", r, p, rel)
    print(f"PASS: eq:staircase-bulk-phase  D_{{n,k}}=2Re(A_{{k,+}} R_{{k,+}}^{{-n}})+O(q^n); "
          f"|arg R_{{k,+}}|=vartheta_r (r={r}, k={k})")

# 3c: eq:bulk-holo-decomp  D_{n,k} = A_{k,+}R_{k,+}^{-n} + A_{k,-}R_{k,-}^{-n} + H_n.
#     3b tests the real form 2Re(A_{k,+}R_{k,+}^{-n}); the two-term form additionally says
#     the minus channel is the CONJUGATE packet E_{k-1}(p) u {zeta_r}, that the two displayed
#     packets are the k-subsets of smallest modulus product, and that H_n decays geometrically.
for r in (1, 2):
    k = 2 * r - 1
    for p in (mp.mpf("0.22"), mp.mpf("0.38")):
        y = cy(p)
        inner = []
        for j in range(1, r):
            inner += [(ca(j) + 1j * y) ** 2, (ca(j) - 1j * y) ** 2]
        zr = czeta(p, r)
        sel_p = inner + [mp.conj(zr)]                 # the + channel (as in 3b)
        sel_m = inner + [zr]                          # the - channel: the conjugate packet
        Rp, Rm = mp.mpc(1), mp.mpc(1)
        for t in sel_p:
            Rp *= t
        for t in sel_m:
            Rm *= t
        Ap, Am = amplitude_plus(sel_p, p, cos_m), amplitude_plus(sel_m, p, cos_m)
        # the two channels are genuine conjugates, so the two-term sum IS the 2Re form
        assert abs(Rm - mp.conj(Rp)) < TOL(10) * abs(Rp), ("R_{k,-} = conj R_{k,+}", r, p)
        assert abs(Am - mp.conj(Ap)) < TOL(8) * abs(Ap), ("A_{k,-} = conj A_{k,+}", r, p)
        # the two packets minimize the modulus product over all k-subsets of the level set
        sols = level_solutions(hs_cos, cos_m, 1 / p, N=70)
        best = min(abs(mp.fprod(c)) for c in itertools.combinations(sols[:k + 3], k))
        assert abs(abs(Rp) - best) < TOL(7) * best, ("R_{k,+} is a min-modulus k-subset", r, p)
        # H_n = D_{n,k} - (two channels) decays geometrically against the main term
        ns = (24, 32, 40) if r == 1 else (16, 20, 24)
        rel = []
        for n in ns:
            D, _P = PD_nk(cos_m["arat"], n, k)
            main = Ap * Rp ** (-n) + Am * Rm ** (-n)
            assert abs(mp.im(main)) < TOL(6) * abs(main), ("two-channel sum is real", r, p, n)
            rel.append(abs(peval(D, p) - mp.re(main)) / abs(peval(D, p)))
        assert rel[0] > rel[1] > rel[2], ("H_n/D_{n,k} decays", r, p, rel)
        q_emp = (rel[2] / rel[0]) ** (mp.mpf(1) / (ns[2] - ns[0]))
        assert q_emp < 1, ("H_n geometric with ratio < 1", r, p, q_emp)
    print(f"PASS: eq:bulk-holo-decomp  D_{{n,k}}=A_{{k,+}}R_{{k,+}}^{{-n}}+A_{{k,-}}R_{{k,-}}^{{-n}}+H_n; "
          f"minus channel = conjugate packet, min-modulus selection, H_n geometric "
          f"(r={r}, k={k}, q~{mp.nstr(q_emp, 4)})")


# ============================================================
#  CHECK 4 -- Lemma 33 (lem:bulk-clock) / eq:staircase-clock (bulk clock)
# ============================================================
print("\n=== Lemma 33 (lem:bulk-clock) & eq:staircase-clock ===")
for r in (1, 2):
    k = 2 * r - 1
    p_r = mp.mpf(1) / 2
    prev = None
    ns = (40, 80) if r == 1 else (24, 34)
    devs = []
    for n in ns:
        _, P = PD_nk(cos_m["arat"], n, k)
        roots = real_roots_in(P, TOL(9), p_r - TOL(12), 24 * n)
        roots.sort(reverse=True)                                  # rho_{n,1} largest
        jm = (n - k) // 3                                         # a bulk index
        rj, rj1 = roots[jm], roots[jm + 1]
        gap = rj - rj1
        pred = 1 / (n * cdensity((rj + rj1) / 2, r))              # 1/(n mu'(rho)) + O(n^-2)
        devs.append(abs(gap / pred - 1))
    assert devs[-1] < devs[0] and devs[-1] < mp.mpf("0.06"), ("clock law", r, devs)
    print(f"PASS: eq:staircase-clock  rho_{{n,j}}-rho_{{n,j+1}}=1/(n mu'(rho))+O(n^-2) "
          f"(r={r}): |ratio-1| {mp.nstr(devs[0],3)} -> {mp.nstr(devs[-1],3)}")


# ============================================================
#  CHECK 5 -- Corollary 34 (cor:staircase-phase)
# ============================================================
print("\n=== Corollary 34 (cor:staircase-phase) ===")

# 5a: eq:staircase-phase-law  mu([p,p_r]) = vartheta_r/pi;  two density forms; positivity
def zeta_at(model, r, p):
    """zeta_r(p) in the UHP for a generic model, by Muller continuation from p_r downward."""
    f = model["f"]
    tauhat, m_r, p_r, C_r = critical_data(model, r)
    kappa = mp.diff(f, tauhat, 2) / 2
    sol = lambda pp, g: mp.findroot(lambda t: f(t) - (1 - 1 / pp), g, solver="muller")
    p0 = p_r - mp.mpf("1e-5")
    prev = sol(p0, tauhat + 1j * mp.sqrt((1 / p0 - 1 / p_r) / kappa))
    nsub = 90
    for sidx in range(1, nsub + 1):
        prev = sol(p0 + (p - p0) * sidx / nsub, prev)
    return prev

for (model, r) in [(cos_m, 1), (cos_m, 2), (bes_m, 1)]:
    f, fp = model["f"], model["fp"]
    _, _, p_r, _ = critical_data(model, r)
    for p in (p_r * mp.mpf("0.5"), p_r * mp.mpf("0.8")):
        zeta = czeta(p, r) if model is cos_m else zeta_at(model, r, p)
        theta = mp.arg(zeta)
        # density: -vartheta_r'/pi  vs  -(1/(pi p^2)) Im(1/(zeta f'(zeta)))
        dtheta = mp.diff(lambda pp: mp.arg(czeta(pp, r) if model is cos_m else zeta_at(model, r, pp)), p)
        dens_a = -dtheta / mp.pi
        dens_b = -1 / (mp.pi * p ** 2) * mp.im(1 / (zeta * fp(zeta)))
        assert abs(dens_a - dens_b) < mp.mpf("1e-5") * (1 + abs(dens_a)), ("density two forms", model["a"], r, p)
        assert dens_b > 0, ("positive density", model["a"], r, p)
        # positivity mechanism: Im(z f'/f) < 0 in C_+ and f(zeta_r) < 0
        H = zeta * fp(zeta) / f(zeta)
        assert mp.im(H) < 0 and mp.re(f(zeta)) < 0 and abs(mp.im(f(zeta))) < TOL(6), \
            ("Im H<0 & f(zeta)<0", model["a"], r, p)
        if model is cos_m:
            assert abs(theta / mp.pi - ctail(p, r)) < TOL(10), ("CDF closed", r, p)
            assert abs(dens_a - cdensity(p, r)) < TOL(8), ("density closed", r, p)
    print(f"PASS: eq:staircase-phase-law  density -vartheta'/pi = -Im(1/(zeta f'))/ (pi p^2) > 0; "
          f"Im(z f'/f)<0, f(zeta_r)<0  (a={mp.nstr(model['a'],3)}, r={r})")

# empirical CDF of actual zeros vs vartheta_r/pi
for r in (1, 2):
    k = 2 * r - 1
    n = 60 if r == 1 else 34
    _, P = PD_nk(cos_m["arat"], n, k)
    roots = real_roots_in(P, TOL(9), mp.mpf(1) / 2 - TOL(12), 24 * n)
    err = mp.mpf(0)
    for p in (mp.mpf("0.15"), mp.mpf("0.25"), mp.mpf("0.35")):
        emp = mp.mpf(len([x for x in roots if x >= p])) / (n - k)
        err = max(err, abs(emp - ctail(p, r)))
    assert err < mp.mpf("0.05"), ("empirical CDF", r, err)
    print(f"PASS: eq:staircase-phase-law  empirical CDF (#rho>=p)/(n-k) ~ vartheta_r/pi "
          f"(r={r}): max err {mp.nstr(err,3)}")

# 5b: endpoint laws  edge-density / edge-tail / quantile / moment-asymptotic
print("--- endpoint laws (eq:staircase-edge-density/-edge-tail/-quantile/-moment-asymptotic) ---")
for r in (1, 2, 3):
    p_r, C_r = mp.mpf(1) / 2, mp.pi ** 2 * ca(r) ** 2 / 8
    # eq:staircase-edge-density : mu'(p) sqrt(p_r-p) -> 1/(2 sqrt C_r)
    for p in (p_r - mp.mpf("1e-3"), p_r - mp.mpf("1e-4")):
        ratio = cdensity(p, r) * mp.sqrt(p_r - p) * 2 * mp.sqrt(C_r)
        assert abs(ratio - 1) < mp.mpf("2e-2"), ("edge density", r, p, ratio)
    # eq:staircase-edge-tail : mu([p_r-delta,p_r]) ~ sqrt(delta/C_r)
    for delta in (mp.mpf("1e-3"), mp.mpf("1e-4")):
        ratio = ctail(p_r - delta, r) / mp.sqrt(delta / C_r)
        assert abs(ratio - 1) < mp.mpf("2e-2"), ("edge tail", r, delta, ratio)
    # eq:staircase-quantile : p_r - q_r(u) = C_r u^2 + O(u^3)
    for u in (mp.mpf("1e-3"), mp.mpf("1e-4")):
        ratio = (p_r - cquantile(u, r)) / (C_r * u ** 2)
        assert abs(ratio - 1) < mp.mpf("2e-2"), ("quantile", r, u, ratio)
    # eq:staircase-moment-asymptotic : m_l ~ (1/2) sqrt(pi p_r/C_r) p_r^l l^{-1/2}
    hs = hseries(cos_m["a"], 90)
    m_big = moments_lagrange(hs, 50) if r == 1 else None
    amp = mp.mpf(1) / 2 * mp.sqrt(mp.pi * p_r / C_r)
    if r == 1:
        for l in (30, 40, 50):
            pred = amp * p_r ** l * l ** mp.mpf("-0.5")
            assert abs(m_big[l] / pred - 1) < mp.mpf("0.05"), ("moment asymptotic", r, l)
    print(f"PASS: endpoint laws hold for r={r} (edge density/tail, quantile, "
          + ("moment asymptotic" if r == 1 else "C_r=pi^2 a_r^2/8") + ")")

# Bessel numeric cross-check of the edge tail (generic model, r=1)
bes = bes_m
_, _, p_rB, C_rB = critical_data(bes, 1)
for delta in (mp.mpf("2e-2"), mp.mpf("1e-2")):
    # tail = vartheta_1/pi at p_r - delta, via continuation
    theta = mp.arg(zeta_at(bes, 1, p_rB - delta))
    ratio = (theta / mp.pi) / mp.sqrt(delta / C_rB)
    assert abs(ratio - 1) < mp.mpf("0.08"), ("Bessel edge tail", delta, ratio)
print(f"PASS: eq:staircase-edge-tail  Bessel a=1 generic cross-check (p_r={mp.nstr(p_rB,6)})")

# 5c: no atom at 0.  vartheta_r(p) -> pi and mu([p,p_r]) -> 1 as p -> 0, but only
# LOGARITHMICALLY.  With y(p)=arccosh(1/sqrt(2p)) ~ (1/2)log(1/p),
#   1 - mu([p,p_r]) = (2/pi) arctan(a_r/y) ~ (4 a_r/pi)/log(1/p),   a_r=(2r-1)pi/2,
# so the correct limit statement is the RATE  (1-tail)*log(1/p) -> 4 a_r/pi = 2(2r-1),
# not closeness to 1 at a fixed small p (at p=1e-4, 1-tail ~ 0.2, far from 0).  This is
# the divergent left-tail of the bathtub density; the mass statement is tail -> 1.
for r in (1, 2, 3):
    target = 2 * (2 * r - 1)                                # = 4 a_r / pi
    rates, prev = [], mp.mpf(0)
    for e in (100, 200, 400):
        p = mp.mpf(10) ** (-e)
        tp = ctail(p, r)
        assert prev < tp < 1, ("tail strictly increasing toward 1", r, e)
        prev = tp
        rates.append((1 - tp) * mp.log(1 / p))
    # deepest rate within 1% of 2(2r-1), and monotonically converging to it
    assert abs(rates[-1] - target) < mp.mpf("0.01") * target, ("tail->1 rate", r, rates)
    assert abs(rates[-1] - target) < abs(rates[0] - target), ("rate converging", r)
    assert ctail(mp.mpf(10) ** (-400), r) > mp.mpf("0.98"), ("tail near 1", r)
    # theta_r(p) -> pi at the same logarithmic rate (pi - vartheta_r ~ (4 a_r)/log(1/p))
    assert abs(ctheta(mp.mpf(10) ** (-400), r) - mp.pi) < mp.mpf("0.05"), ("theta->pi", r)
# Bessel generic cross-check: theta_1(p) increases monotonically toward pi as p -> 0
# (same logarithmic approach; the rank-(1,2) pole drifts to infinity with arg -> pi).
th_ladder = []
for frac in (mp.mpf("0.5"), mp.mpf("0.1"), mp.mpf("0.02"), mp.mpf("1e-3")):
    pB = p_rB * frac
    zB = zeta_at(bes, 1, pB)
    assert abs(bes["f"](zB) - (1 - 1 / pB)) < TOL(30), ("Bessel pole mistracked", frac)
    th_ladder.append(mp.arg(zB))
assert all(0 < th_ladder[i] < th_ladder[i + 1] < mp.pi for i in range(len(th_ladder) - 1)), \
    ("Bessel theta_1 increasing toward pi", th_ladder)
assert th_ladder[-1] > mp.mpf("2.4"), ("Bessel theta_1 approaching pi", th_ladder[-1])
print("PASS: no atom at 0  vartheta_r->pi, mu([p,p_r])->1 (logarithmically) as p->0; supp mu = [0,p_r]")

print("\nALL PASS")
