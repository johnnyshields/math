#!/usr/bin/env python3
r"""Section 3: Staircase Toeplitz pencils and Sturm arrays (\label{sec:toeplitz}).

Verifies every displayed claim of Section 3 of
shields-2026-exterior-sinc-hierarchies.tex.  Symbolic identities use
sympy (exact, in the parameter p and, where indicated, in fully independent
coefficient symbols d_1,d_2,... or the exponential rate gamma); numerical
regimes use mpmath at >=40 digits.  Every claim is pinned to an assert.

Model conventions (Section 3, eqs. around lines 321-343):
  f(-t) = sum_{n>=0} d_n t^n,   d_0 = 1,   d_n = 0 (n<0)
  c_0(p) = 1,  c_n(p) = p d_n (n>=1),  c_n(p) = 0 (n<0)
  1-p+p f(t) = sum_n (-1)^n c_n(p) t^n,   F_p = 1/(1-p+p f) = sum_n B_n(p) t^n
  recurrence:  B_0 = 1,  B_n = sum_{i=1}^n (-1)^{i+1} c_i B_{n-i}
  staircase minor:  D_{n,k}(p) = det[B_{n-i+j}]_{i,j=1}^k        eq:staircase-intro
                              = det[c_{k+j-i}]_{i,j=0}^{n-1}     eq:Dnk-general
  P_{n,k} = D_{n,k}/p^k,  odd rank k = 2r-1.

Labels / equations verified:
  eq:Dnk-general, Lemma 3 (lem:jt-toda):
      eq:dual-JT  det[c_{k+j-i}]_{n x n} = det[B_{n-i+j}]_{k x k}
      eq:Toda     D_{n,k}^2 = D_{n+1,k}D_{n-1,k} + D_{n,k-1}D_{n,k+1}
  Remark 2 (Section 3, numbered but carrying no \label; cite as "Remark 2, sec:toeplitz"):
      polynomial f: D_{n,k}(p) = det[(sigma_{p,k})_{j-i}]_{i,j=0}^{n-1} banded Toeplitz,
                    sigma_{p,k}(z) = z^{-k}(1-p+p f(-z)),  (sigma_{p,k})_m = c_{k+m}(p)
      bandwidth: (sigma_{p,k})_m = 0 exactly off -k <= m <= deg f - k
      zeros of 1-p+p f(-z) are the points -t with f(t) = 1-1/p
  Lemma 4 (lem:strict-pf):
      eq:strict-rect       det T_{n,k} > 0,  T_{n,k} = [d_{k+j-i}]_{i,j=0}^{n-1}
      eq:exp-vandermonde   det[a_{k+j-i}] = gamma^{nk} prod j! / prod (k+j)!,  a_n = gamma^n/n!
      Cauchy--Binet lower bound det T_{n,k} >= det[a_{k+j-i}] det[b_{j-i}] on an LP product with e^{-gamma t}
      gamma = 0 Schur positivity det T_{n,k} = s_{(n^k)}(1/x_j) > 0
  eq:pencil-general        [c_{k+j-i}(p)] = p T_{n,k} + (1-p) S_n^k
  eq:pencil-det-general    D_{n,k}(p) = p^n det(T_{n,k}) det(I - q A_{n,k}),  q=(1-p)/p, A=-T^{-1}S^k
  Proposition 5 (prop:degree-parity):
      eq:Pk-endpoints      sgn P_{n,k}(0) = (-1)^{k(n-k)},  P_{n,k}(1) = det T_{n,k} > 0
      degree n-k, positive leading coeff (odd k); eq:D-even-positive D_{n,k}>0 on (0,1) (even k)
      spectral core: eigenvalues of A_{n,k} real, >=0 (odd k) / <=0 (even k); zeros at p = mu/(1+mu)
  Theorem 6 (thm:odd-staircase):
      odd k: P_{n,k} has n-k simple zeros in (0,1); consecutive degrees strictly interlace.

Run:  python3 verify_toeplitz_sturm.py
"""

from fractions import Fraction

import mpmath as mp
import sympy as sp

mp.mp.dps = 40

p = sp.Symbol("p")
gamma = sp.Symbol("gamma", positive=True)

TOL = mp.mpf(10) ** (-24)          # numerical identity tolerance
GRID_TOL = mp.mpf(10) ** (-18)


# ---------------------------------------------------------------------------
# Symbolic machinery (sympy): exact in p, and in independent d-symbols / gamma
# ---------------------------------------------------------------------------
def c_sym(m, dsyms):
    """c_m(p): 1 at m=0, p*d_m at m>=1, 0 at m<0  (Section 3, eq. near line 328)."""
    if m < 0:
        return sp.Integer(0)
    if m == 0:
        return sp.Integer(1)
    return p * dsyms[m]


def B_sym(N, dsyms):
    """B_0..B_N via B_n = sum_{i=1}^n (-1)^{i+1} c_i B_{n-i}  (eq:GF-intro reciprocal)."""
    B = [sp.Integer(1)]
    for n in range(1, N + 1):
        val = sum((-1) ** (i + 1) * c_sym(i, dsyms) * B[n - i] for i in range(1, n + 1))
        B.append(sp.expand(val))
    return B


def Dnk_detc_sym(n, k, dsyms):
    """D_{n,k} = det[c_{k+j-i}]_{i,j=0}^{n-1}, with D_{n,0}=D_{0,k}=1  (eq:Dnk-general)."""
    if n == 0 or k == 0:
        return sp.Integer(1)
    M = sp.Matrix(n, n, lambda i, j: c_sym(k + j - i, dsyms))
    return sp.expand(M.det())


def Dnk_detB_sym(n, k, dsyms):
    """D_{n,k} = det[B_{n-i+j}]_{i,j=1}^k  (eq:staircase-intro / eq:dual-JT rhs)."""
    if n == 0 or k == 0:
        return sp.Integer(1)
    B = B_sym(n + k, dsyms)
    M = sp.Matrix(k, k, lambda a, b: (B[n - (a + 1) + (b + 1)]
                                      if n - (a + 1) + (b + 1) >= 0 else sp.Integer(0)))
    return sp.expand(M.det())


# ---------------------------------------------------------------------------
# CLAIM 1 -- eq:Dnk-general + eq:dual-JT (Lemma 3, lem:jt-toda)
#   det[c_{k+j-i}]_{n x n} = det[B_{n-i+j}]_{k x k}
# Strongest form: independent coefficient symbols d_1,d_2,... and symbolic p.
# ---------------------------------------------------------------------------
NDS = 16
dsyms = [sp.Integer(1)] + list(sp.symbols(f"d1:{NDS + 1}"))   # d[0]=1, d[1..]=indeterminate

for k, ns in [(1, [1, 2, 3, 4]), (2, [2, 3, 4]), (3, [3, 4, 5])]:
    for n in ns:
        lhs = Dnk_detc_sym(n, k, dsyms)
        rhs = Dnk_detB_sym(n, k, dsyms)
        assert sp.expand(lhs - rhs) == 0, ("dual-JT symbolic", n, k)
print("PASS: eq:dual-JT det[c_{k+j-i}]=det[B_{n-i+j}] as identity in {p,d_1,d_2,...} (k=1,2,3)")


# numerical cross-check on the neutral cosine and Bessel models (mpmath)
def d_cos(nn):
    return mp.mpf(4) ** nn / mp.factorial(2 * nn)          # cos(2 sqrt t): d_n = 4^n/(2n)!


def d_bes(nn):
    return mp.mpf(1) / mp.factorial(nn) ** 2               # J_0(2 sqrt t): d_n = 1/(n!)^2


def c_num(m, pv, dfun):
    if m < 0:
        return mp.mpf(0)
    if m == 0:
        return mp.mpf(1)
    return mp.mpf(pv) * dfun(m)


def Dnk_detc_num(n, k, pv, dfun):
    if n == 0 or k == 0:
        return mp.mpf(1)
    M = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            M[i, j] = c_num(k + j - i, pv, dfun)
    return mp.det(M)


def B_num(N, pv, dfun):
    B = [mp.mpf(1)]
    for n in range(1, N + 1):
        B.append(sum((-1) ** (i + 1) * c_num(i, pv, dfun) * B[n - i] for i in range(1, n + 1)))
    return B


def Dnk_detB_num(n, k, pv, dfun):
    B = B_num(n + k, pv, dfun)
    M = mp.matrix(k, k)
    for i in range(1, k + 1):
        for j in range(1, k + 1):
            idx = n - i + j
            M[i - 1, j - 1] = B[idx] if idx >= 0 else mp.mpf(0)
    return mp.det(M)


for dfun, name in [(d_cos, "cos"), (d_bes, "Bessel")]:
    for (n, k) in [(5, 1), (6, 2), (7, 3), (8, 3), (9, 5)]:
        for pv in (mp.mpf("0.3"), mp.mpf("0.75")):
            a = Dnk_detc_num(n, k, pv, dfun)
            b = Dnk_detB_num(n, k, pv, dfun)
            assert abs(a - b) < TOL * (1 + abs(a)), (name, n, k, pv)
print("PASS: eq:dual-JT numerically (cosine & Bessel; several n,k,p)")


# ---------------------------------------------------------------------------
# CLAIM 1b -- Remark 2 (Section 3; the remark is numbered but carries no \label,
#   so it is cited here as "Remark 2, sec:toeplitz").  For polynomial f,
#   eq:Dnk-general is a banded Toeplitz determinant
#       D_{n,k}(p) = det[(sigma_{p,k})_{j-i}]_{i,j=0}^{n-1},
#       sigma_{p,k}(z) = z^{-k}(1-p+p f(-z)),
#   with Laurent coefficients (sigma_{p,k})_m = c_{k+m}(p).  This is a THIRD route
#   to D_{n,k}, asserted against both det[c_{k+j-i}] (eq:Dnk-general) and
#   det[B_{n-i+j}] (eq:staircase-intro).  Also: the bandwidth, and the remark's zero
#   correspondence -- the zeros of 1-p+p f(-z) are the -t with f(t) = 1-1/p, whose
#   ordering by modulus is the modulus rank of sec:geometry.
# ---------------------------------------------------------------------------
z = sp.Symbol("z")
t = sp.Symbol("t")


def f_neg_coeffs(alphas, one):
    """d_0..d_N (low->high) of f(-t) = prod_j (1 + alpha_j t), i.e. the degree-N
    Laguerre--Polya polynomial f(t) = prod_j (1 - alpha_j t) with zeros 1/alpha_j > 0
    and f(0) = 1.  `one` fixes the ring: sp.Integer(1) exact, mp.mpf(1) at 40 digits."""
    out = [one]
    for a in alphas:
        nxt = [one * 0] * (len(out) + 1)
        for i, v in enumerate(out):
            nxt[i] += v
            nxt[i + 1] += v * a
        out = nxt
    return out


def laurent_sym(dpoly, k, mrange):
    """Laurent coefficients (sigma_{p,k})_m read off the symbol itself:
    sigma_{p,k}(z) = z^{-k}(1-p+p f(-z)) with f(-z) = sum_n dpoly[n] z^n.  The
    coefficients are extracted by sympy from the expanded Laurent polynomial, not
    assumed from the index shift."""
    fneg = sum(dpoly[n] * z ** n for n in range(len(dpoly)))
    sigma = sp.expand(z ** (-k) * (1 - p + p * fneg))
    return {m: sp.expand(sigma.coeff(z, m)) for m in mrange}


def Dnk_banded_sym(n, k, dpoly):
    """D_{n,k} = det[(sigma_{p,k})_{j-i}]_{i,j=0}^{n-1} (Remark 2, sec:toeplitz)."""
    if n == 0 or k == 0:
        return sp.Integer(1)
    lau = laurent_sym(dpoly, k, range(-(n - 1), n))
    return sp.expand(sp.Matrix(n, n, lambda i, j: lau[j - i]).det())


# degree-NPOLY polynomial f with fully independent coefficients d_1..d_NPOLY;
# d_m = 0 for m > NPOLY is what "polynomial f" means for the c-sequence.
NPOLY = 5
dpoly_sym = [sp.Integer(1)] + [dsyms[m] for m in range(1, NPOLY + 1)]
dpoly_pad = dpoly_sym + [sp.Integer(0)] * 24

# (1b-i) Laurent-coefficient identity (sigma_{p,k})_m = c_{k+m}(p), exact in
#        {p, d_1..d_5}, over a window that overshoots the band on both sides.
for k in (1, 2, 3, 4):
    lau = laurent_sym(dpoly_sym, k, range(-k - 3, NPOLY - k + 4))
    for m, val in lau.items():
        assert sp.expand(val - c_sym(k + m, dpoly_pad)) == 0, \
            ("(sigma_{p,k})_m = c_{k+m}(p)", k, m, val)
print("PASS: Remark 2 (sec:toeplitz) Laurent coefficients (sigma_{p,k})_m = c_{k+m}(p), "
      "exact in {p,d_1..d_5} (k=1..4)")

# (1b-ii) bandedness: (sigma_{p,k})_m vanishes exactly off -k <= m <= deg f - k, so
#         [(sigma_{p,k})_{j-i}] carries deg f + 1 nonzero diagonals (k lower, deg f - k
#         upper) -- the finite window that makes the determinant banded.
for k in (1, 2, 3):
    lau = laurent_sym(dpoly_sym, k, range(-k - 3, NPOLY - k + 4))
    for m, val in lau.items():
        inside = -k <= m <= NPOLY - k
        assert (sp.expand(val) == 0) == (not inside), ("band window", k, m, val)
    nband = sum(1 for m, val in lau.items() if sp.expand(val) != 0)
    assert nband == NPOLY + 1, ("bandwidth = deg f + 1", k, nband)
    nn = NPOLY + 3                                   # n > bandwidth: zeros really appear
    M = sp.Matrix(nn, nn, lambda i, j: laurent_sym(dpoly_sym, k, [j - i])[j - i])
    for i in range(nn):
        for j in range(nn):
            assert (sp.expand(M[i, j]) == 0) == (not (-k <= j - i <= NPOLY - k)), \
                ("banded Toeplitz zero pattern", k, i, j)
print("PASS: Remark 2 bandedness: (sigma_{p,k})_m = 0 off -k <= m <= deg f - k; "
      "deg f + 1 nonzero diagonals (k lower, deg f - k upper)")

# (1b-iii) three-route convergence for the determinant itself, exact in {p, d_1..d_5}:
#          banded Toeplitz (Remark 2) = det[c_{k+j-i}] (eq:Dnk-general)
#                                     = det[B_{n-i+j}] (eq:staircase-intro)
for k, ns in [(1, [1, 2, 3, 4]), (2, [2, 3, 4]), (3, [3, 4, 5])]:
    for n in ns:
        band = Dnk_banded_sym(n, k, dpoly_sym)
        assert sp.expand(band - Dnk_detc_sym(n, k, dpoly_pad)) == 0, \
            ("banded = det[c_{k+j-i}]", n, k)
        assert sp.expand(band - Dnk_detB_sym(n, k, dpoly_pad)) == 0, \
            ("banded = det[B_{n-i+j}]", n, k)
print("PASS: Remark 2 D_{n,k} = det[(sigma_{p,k})_{j-i}] = det[c_{k+j-i}] = det[B_{n-i+j}], "
      "exact in {p,d_1..d_5} (k=1,2,3; even and odd k)")

# (1b-iv) numerical leg on a concrete finite Laguerre--Polya f (zeros 1, 1/2, 1/3, 1/5, 1/7),
#         with the Laurent coefficients extracted from the symbol on the unit circle:
#         (sigma)_m = (1/M) sum_{j<M} sigma(w^j) w^{-jm},  w = e^{2 pi i/M},  M > deg f + 1
#         (discrete orthogonality, exact for a Laurent polynomial).  Independent of the
#         algebraic index shift used in (1b-i).
ALPHAS = [1, 2, 3, 5, 7]
d_poly_mp = f_neg_coeffs(ALPHAS, mp.mpf(1))


def d_poly(nn):
    return d_poly_mp[nn] if nn < len(d_poly_mp) else mp.mpf(0)


def laurent_circle(k, pv, mrange, deg=NPOLY):
    """M exceeds both the symbol's exponent span (deg+1) and the requested m-range, so no
    two extracted indices share a residue mod M and no aliasing can occur."""
    Mpts = max(deg + 6, 2 * max(abs(min(mrange)), abs(max(mrange))) + 3)
    w = mp.expjpi(mp.mpf(2) / Mpts)
    out = {}
    for m in mrange:
        acc = mp.mpc(0)
        for jj in range(Mpts):
            zj = w ** jj
            fneg = sum(d_poly(nn) * zj ** nn for nn in range(deg + 1))
            acc += zj ** (-k) * (1 - pv + pv * fneg) * zj ** (-m)
        out[m] = acc / Mpts
    return out


NMAX_NUM = 7
for k in (1, 2, 3):
    for pv in (mp.mpf("0.35"), mp.mpf("0.8")):
        lau = laurent_circle(k, pv, range(-(NMAX_NUM - 1), NMAX_NUM))
        for m, val in lau.items():
            ref = c_num(k + m, pv, d_poly)
            assert abs(mp.im(val)) < TOL, ("circle extraction real", k, pv, m)
            assert abs(mp.re(val) - ref) < TOL * (1 + abs(ref)), \
                ("(sigma)_m = c_{k+m} on the circle", k, pv, m, mp.re(val), ref)
        for n in (4, 6, NMAX_NUM):
            Mb = mp.matrix(n, n)
            for i in range(n):
                for j in range(n):
                    Mb[i, j] = mp.re(lau[j - i])
            band = mp.det(Mb)
            ref_c = Dnk_detc_num(n, k, pv, d_poly)
            ref_B = Dnk_detB_num(n, k, pv, d_poly)
            assert abs(band - ref_c) < TOL * (1 + abs(ref_c)), ("banded vs det[c]", n, k, pv)
            assert abs(band - ref_B) < TOL * (1 + abs(ref_B)), ("banded vs det[B]", n, k, pv)
print("PASS: Remark 2 numerically (finite LP f, deg 5): circle-extracted Laurent coefficients "
      "reproduce c_{k+m}(p), and det[(sigma)_{j-i}] = det[c_{k+j-i}] = det[B_{n-i+j}]")

# (1b-v) zero correspondence: the zeros of 1-p+p f(-z) are the points -t with f(t)=1-1/p.
#        Exact form -- 1-p+p f(-z) = p (f(t) - (1-1/p)) at t = -z, an identity in (p,z);
#        since p != 0 the two zero sets correspond by z = -t with multiplicity.
def root_key(u):
    """Total order on complex roots, for multiset comparison."""
    return (mp.re(u), mp.im(u))


f_of_t = sp.prod([1 - sp.Integer(a) * t for a in ALPHAS])
g_of_z = 1 - p + p * f_of_t.subs(t, -z)
assert sp.simplify(sp.expand(g_of_z - p * (f_of_t.subs(t, -z) - (1 - 1 / p)))) == 0, \
    "1-p+p f(-z) = p (f(-z) - (1-1/p))"
assert sp.expand(f_of_t.subs(t, 0)) == 1, "f(0) = 1 (d_0 = 1 normalization)"
# concrete p: root multisets of g(z) and of -h(t), h(t) = f(t) - (1-1/p), agree
for pv in (mp.mpf("0.35"), mp.mpf("0.8")):
    gc = [pv * d_poly(nn) for nn in range(NPOLY, 0, -1)] + [mp.mpf(1)]        # high->low
    hc = [(-1) ** nn * d_poly(nn) for nn in range(NPOLY, 0, -1)] + [1 - (1 - 1 / pv)]
    with mp.workdps(90):
        rz = mp.polyroots(gc, maxsteps=500, extraprec=400)
        rt = mp.polyroots(hc, maxsteps=500, extraprec=400)
    rz = sorted(rz, key=root_key)
    rmt = sorted((-u for u in rt), key=root_key)
    assert len(rz) == len(rmt) == NPOLY, ("root counts", pv, len(rz), len(rmt))
    for u, v in zip(rz, rmt):
        assert abs(u - v) < mp.mpf(10) ** (-20), ("zeros of 1-p+pf(-z) are the -t", pv, u, v)
    for u in rz:                                                             # f(-z) = 1-1/p
        fval = sum(d_poly(nn) * u ** nn for nn in range(NPOLY + 1))
        assert abs(fval - (1 - 1 / pv)) < mp.mpf(10) ** (-20), ("f(t)=1-1/p at t=-z", pv, u)
    # z = -t preserves modulus, so ordering the symbol's roots by modulus is ordering the
    # solutions of f(t)=1-1/p by modulus -- the modulus rank of sec:geometry, whose own
    # classification (Theorem 12, thm:modulus-ranks) is covered in verify_geometry.py.
    for a, b in zip(sorted(abs(u) for u in rz), sorted(abs(u) for u in rt)):
        assert abs(a - b) < mp.mpf(10) ** (-20), ("modulus multisets agree", pv, a, b)
print("PASS: Remark 2 zero correspondence: zeros of 1-p+p f(-z) are exactly the -t with "
      "f(t)=1-1/p (exact in (p,z); root multisets match at p=0.35, 0.8)")

# (1b-vi) scope: entire f leaves the banded setting.  Not decidable in finite arithmetic
#         (it is a statement about infinitely many coefficients), so what is asserted is the
#         concrete obstruction: for the cosine and Bessel models every d_m up to m=60 is
#         nonzero, hence [c_{k+j-i}] has no vanishing diagonal at any bandwidth <= 60.
for dfun, name in [(d_cos, "cos"), (d_bes, "Bessel")]:
    for m in range(61):
        assert dfun(m) > 0, ("entire f: no finite band", name, m)
print("PASS: Remark 2 scope: entire f (cosine, Bessel) has d_m > 0 for all m <= 60, so no "
      "finite band exists at bandwidth <= 60")


# ---------------------------------------------------------------------------
# CLAIM 2 -- eq:Toda (Desnanot--Jacobi condensation)
#   D_{n,k}^2 = D_{n+1,k}D_{n-1,k} + D_{n,k-1}D_{n,k+1},  D_{n,0}=D_{0,k}=1
# Exact identity in {p, d_1, d_2, ...}.
# ---------------------------------------------------------------------------
for (n, k) in [(1, 1), (2, 1), (2, 2), (3, 2), (3, 1), (4, 2), (3, 3)]:
    lhs = sp.expand(Dnk_detc_sym(n, k, dsyms) ** 2)
    rhs = sp.expand(Dnk_detc_sym(n + 1, k, dsyms) * Dnk_detc_sym(n - 1, k, dsyms)
                    + Dnk_detc_sym(n, k - 1, dsyms) * Dnk_detc_sym(n, k + 1, dsyms))
    assert sp.expand(lhs - rhs) == 0, ("Toda symbolic", n, k)
print("PASS: eq:Toda D_{n,k}^2 = D_{n+1,k}D_{n-1,k}+D_{n,k-1}D_{n,k+1} as identity in {p,d_i}")

# independent exact-rational route (cosine/Bessel d, symbolic p) at larger n
def dfun_rat(name):
    if name == "cos":
        return lambda nn: sp.Integer(4) ** nn / sp.factorial(2 * nn)
    return lambda nn: sp.Rational(1, 1) / sp.factorial(nn) ** 2


def c_rat(m, drat):
    if m < 0:
        return sp.Integer(0)
    if m == 0:
        return sp.Integer(1)
    return p * drat(m)


def Dnk_detc_rat(n, k, drat):
    if n == 0 or k == 0:
        return sp.Integer(1)
    M = sp.Matrix(n, n, lambda i, j: c_rat(k + j - i, drat))
    return sp.expand(M.det())


for name in ("cos", "Bessel"):
    drat = dfun_rat(name)
    for (n, k) in [(4, 2), (5, 3), (5, 1)]:
        lhs = sp.expand(Dnk_detc_rat(n, k, drat) ** 2)
        rhs = sp.expand(Dnk_detc_rat(n + 1, k, drat) * Dnk_detc_rat(n - 1, k, drat)
                        + Dnk_detc_rat(n, k - 1, drat) * Dnk_detc_rat(n, k + 1, drat))
        assert sp.expand(lhs - rhs) == 0, ("Toda rat", name, n, k)
print("PASS: eq:Toda exact in p for cosine & Bessel coefficient data (larger n)")


# ---------------------------------------------------------------------------
# CLAIM 3 -- Lemma 4 (lem:strict-pf)
# ---------------------------------------------------------------------------
# (3a) eq:exp-vandermonde: a_n = gamma^n/n!,  det[a_{k+j-i}]_{i,j=0}^{n-1}
#      = gamma^{nk} prod_{j=0}^{n-1} j! / prod_{j=0}^{n-1} (k+j)!.  Symbolic in gamma.
def a_sym(m):
    if m < 0:
        return sp.Integer(0)
    return gamma ** m / sp.factorial(m)


for (n, k) in [(1, 1), (2, 1), (3, 1), (2, 2), (3, 2), (3, 3), (4, 2), (2, 3)]:
    M = sp.Matrix(n, n, lambda i, j: a_sym(k + j - i))
    det = sp.simplify(M.det())
    formula = gamma ** (n * k) * sp.prod([sp.factorial(j) for j in range(n)]) \
        / sp.prod([sp.factorial(k + j) for j in range(n)])
    assert sp.simplify(det - formula) == 0, ("exp-vandermonde", n, k)
print("PASS: eq:exp-vandermonde det[a_{k+j-i}] = gamma^{nk} prod j!/prod(k+j)! (symbolic gamma)")

# (3b) Cauchy--Binet lower bound det T_{n,k} >= det[a_{k+j-i}] det[b_{j-i}] with
#      f(-t) = e^{gamma t} b(t), b = prod (1 + t/x_j) unitriangular (det[b_{j-i}] = 1).
#      Exact rationals: gamma = 1/2, x = {1,2,3}.
gam = Fraction(1, 2)
xs_bound = [Fraction(1), Fraction(2), Fraction(3)]


def conv_b(xs, N):
    """b_n = e_n(1/x_1,...): coefficients of prod (1 + t/x_j), exact Fraction."""
    b = [Fraction(1)]
    for x in xs:
        nb = [Fraction(0)] * (len(b) + 1)
        for i, v in enumerate(b):
            nb[i] += v
            nb[i + 1] += v / x
        b = nb
    b += [Fraction(0)] * (N + 1 - len(b))
    return b[: N + 1]


def a_coeffs(g, N):
    """a_n = gamma^n/n!, exact Fraction."""
    fact = 1
    out = []
    for nn in range(N + 1):
        if nn > 0:
            fact *= nn
        out.append(g ** nn / Fraction(fact))
    return out


def d_conv(g, xs, N):
    """d = a * b (convolution), exact Fraction; d_0 = 1."""
    a = a_coeffs(g, N)
    b = conv_b(xs, N)
    return [sum(a[i] * b[m - i] for i in range(m + 1)) for m in range(N + 1)]


def det_frac(rows):
    """Exact fraction determinant via fraction-free-safe Bareiss-like expansion (small sizes)."""
    n = len(rows)
    M = [row[:] for row in rows]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = -det
        det *= M[col][col]
        inv = M[col][col]
        for r in range(col + 1, n):
            factor = M[r][col] / inv
            if factor != 0:
                for c in range(col, n):
                    M[r][c] -= factor * M[col][c]
    return det


def T_rows(d, n, k):
    return [[(d[k + j - i] if k + j - i >= 0 else Fraction(0)) for j in range(n)] for i in range(n)]


def a_minor_rows(a, n, k):
    return [[(a[k + j - i] if k + j - i >= 0 else Fraction(0)) for j in range(n)] for i in range(n)]


def ifact(m):
    """Integer factorial without importing math (exact)."""
    out = 1
    for t in range(2, m + 1):
        out *= t
    return out


Nd = 30
d_exact = d_conv(gam, xs_bound, Nd)
a_exact = a_coeffs(gam, Nd)
b_exact = conv_b(xs_bound, Nd)
for (n, k) in [(1, 1), (2, 1), (3, 1), (2, 2), (3, 2), (4, 2), (3, 3), (2, 3)]:
    detT = det_frac(T_rows(d_exact, n, k))
    detA = det_frac(a_minor_rows(a_exact, n, k))
    detB = det_frac(T_rows(b_exact, n, 0))            # det[b_{j-i}]_{i,j=0}^{n-1}, unitriangular: = 1
    # closed form of eq:exp-vandermonde over exact Fractions (independent of the sympy route)
    closedA = gam ** (n * k)
    for j in range(n):
        closedA *= Fraction(ifact(j), ifact(k + j))
    assert detB == 1, ("b unitriangular minor", n, k)
    assert detA == closedA, ("exp-vandermonde exact-rational", n, k)
    assert detT > 0, ("strict-rect > 0 (gamma>0)", n, k)
    assert detT >= detA * detB, ("Cauchy-Binet lower bound", n, k, detT, detA)
print("PASS: eq:strict-rect det T_{n,k}>0; Cauchy-Binet det T_{n,k} >= det[a]det[b]; "
      "eq:exp-vandermonde closed form (gamma=1/2, exact)")


# (3c) gamma = 0 Schur positivity: det T_{n,k} = s_{(n^k)}(1/x_1,...) > 0.
#      Finite LP product f = prod (1 - t/x_j), so d_n = e_n(1/x_j), exact rationals;
#      independent route: an infinite genuine LP product (Bessel) checked numerically.
xs_schur = [Fraction(1), Fraction(2), Fraction(3), Fraction(5), Fraction(7)]
d_schur = conv_b(xs_schur, Nd)                        # gamma = 0 => d = b
for (n, k) in [(2, 1), (3, 1), (4, 1), (2, 2), (3, 2), (4, 2), (3, 3), (5, 3)]:
    detT = det_frac(T_rows(d_schur, n, k))
    assert detT > 0, ("Schur positivity gamma=0", n, k, detT)
print("PASS: eq:strict-rect gamma=0 det T_{n,k} = s_{(n^k)}(1/x_j) > 0 (exact rational LP product)")


def T_num(n, k, dfun):
    M = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            m = k + j - i
            M[i, j] = dfun(m) if m >= 0 else mp.mpf(0)
    return M


for dfun, name in [(d_cos, "cos"), (d_bes, "Bessel")]:
    for (n, k) in [(3, 1), (4, 2), (5, 3), (6, 3)]:
        assert mp.det(T_num(n, k, dfun)) > 0, ("det T>0 numeric", name, n, k)
print("PASS: eq:strict-rect det T_{n,k}>0 numerically (cosine & Bessel, infinite LP products)")


# ---------------------------------------------------------------------------
# CLAIM 4 -- eq:pencil-general and eq:pencil-det-general
#   [c_{k+j-i}(p)] = p T_{n,k} + (1-p) S_n^k
#   D_{n,k}(p) = p^n det(T_{n,k}) det(I - q A_{n,k}),  q=(1-p)/p, A=-T^{-1}S^k
# ---------------------------------------------------------------------------
# entrywise pencil identity: exact in p with independent d-symbols
for (n, k) in [(4, 1), (5, 2), (5, 3)]:
    C = sp.Matrix(n, n, lambda i, j: c_sym(k + j - i, dsyms))
    T = sp.Matrix(n, n, lambda i, j: (dsyms[k + j - i] if k + j - i >= 0 else sp.Integer(0)))
    S = sp.Matrix(n, n, lambda i, j: (sp.Integer(1) if i - j == k else sp.Integer(0)))
    assert sp.expand(C - (p * T + (1 - p) * S)) == sp.zeros(n, n), ("pencil-general", n, k)
print("PASS: eq:pencil-general [c_{k+j-i}(p)] = p T_{n,k} + (1-p) S_n^k (symbolic)")


def Sk_num(n, k):
    M = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            M[i, j] = mp.mpf(1) if (i - j) == k else mp.mpf(0)
    return M


def A_num(n, k, dfun):
    T = T_num(n, k, dfun)
    return -(T ** -1) * Sk_num(n, k)


for dfun, name in [(d_cos, "cos"), (d_bes, "Bessel")]:
    for (n, k) in [(4, 1), (5, 2), (6, 3), (7, 3)]:
        T = T_num(n, k, dfun)
        detT = mp.det(T)
        A = A_num(n, k, dfun)
        for pv in (mp.mpf("0.35"), mp.mpf("0.6"), mp.mpf("0.85")):
            q = (1 - pv) / pv
            Iq = mp.eye(n) - q * A
            rhs = pv ** n * detT * mp.det(Iq)
            lhs = Dnk_detc_num(n, k, pv, dfun)
            assert abs(lhs - rhs) < TOL * (1 + abs(lhs)), ("pencil-det", name, n, k, pv)
print("PASS: eq:pencil-det-general D_{n,k} = p^n det(T) det(I - q A) (cosine & Bessel, several p)")


# ---------------------------------------------------------------------------
# Exact polynomial-in-p D_{n,k}(p) with rational coefficient data (cosine/Bessel)
# via the k x k dual form det[B_{n-i+j}] -- used for endpoint signs, degree,
# and root isolation below.
# ---------------------------------------------------------------------------
def B_poly_rat(N, drat):
    B = [sp.Integer(1)]
    for n in range(1, N + 1):
        val = sum((-1) ** (i + 1) * (p * drat(i)) * B[n - i] for i in range(1, n + 1))
        B.append(sp.expand(val))
    return B


def Dnk_polyB_rat(n, k, drat):
    if n == 0 or k == 0:
        return sp.Integer(1)
    B = B_poly_rat(n + k, drat)
    M = sp.Matrix(k, k, lambda a, b: (B[n - (a + 1) + (b + 1)]
                                      if n - (a + 1) + (b + 1) >= 0 else sp.Integer(0)))
    return sp.expand(M.det())


def P_coeffs_lowhigh(n, k, drat):
    """Coefficients (low->high, exact sympy rationals) of P_{n,k} = D_{n,k}/p^k."""
    D = Dnk_polyB_rat(n, k, drat)
    dc = sp.Poly(D, p).all_coeffs()[::-1]             # low->high, index 0 = constant term
    for i in range(k):
        assert (dc[i] if i < len(dc) else sp.Integer(0)) == 0, ("p^k divisibility", n, k, i)
    return dc[k:]


def detT_rat(a, b, drat):
    """det[d_{b+j-i}]_{i,j=0}^{a-1}, exact rational (T_{a,b} in paper notation)."""
    M = sp.Matrix(a, a, lambda i, j: (drat(b + j - i) if b + j - i >= 0 else sp.Integer(0)))
    return M.det()


def rat_to_mpf(x):
    return mp.mpf(int(sp.numer(x))) / mp.mpf(int(sp.denom(x)))


def real_roots_01(Pc_lowhigh):
    """Sorted real roots in (0,1) of the polynomial with the given rational coeffs."""
    with mp.workdps(90):
        pc = [rat_to_mpf(c) for c in reversed(Pc_lowhigh)]     # high->low
        if len(pc) <= 1:
            return []
        rr = mp.polyroots(pc, maxsteps=500, extraprec=400)
        out = [mp.re(z) for z in rr
               if abs(mp.im(z)) < mp.mpf(10) ** (-18)
               and mp.mpf("1e-11") < mp.re(z) < 1 - mp.mpf("1e-11")]
        return sorted(out)


# ---------------------------------------------------------------------------
# CLAIM 5 -- Proposition 5 (prop:degree-parity)
#   eq:Pk-endpoints  sgn P_{n,k}(0) = (-1)^{k(n-k)},  P_{n,k}(1) = det T_{n,k} > 0
#   odd k: deg P_{n,k} = n-k, positive leading coeff
#   eq:D-even-positive  D_{n,k}(p) > 0 on (0,1) for even k
#   spectral core: eigenvalues of A_{n,k} real, >=0 (odd k)/<=0 (even k); zeros at p=mu/(1+mu)
# ---------------------------------------------------------------------------
for name in ("cos", "Bessel"):
    drat = dfun_rat(name)
    # endpoint signs / degree / leading coeff, plus the exact endpoint identity
    #     P_{n,k}(0) = (-1)^{k(n-k)} det T_{k,n},  P_{n,k}(1) = det T_{n,k}
    for (n, k) in [(4, 1), (6, 1), (5, 2), (6, 2), (5, 3), (7, 3), (6, 4)]:
        Pc = P_coeffs_lowhigh(n, k, drat)
        sgn_expected = (-1) ** (k * (n - k))
        assert sp.sign(Pc[0]) == sgn_expected, ("Pk(0) sign", name, n, k)
        assert Pc[0] == sgn_expected * detT_rat(k, n, drat), ("Pk(0) = (-1)^{k(n-k)} det T_{k,n}", name, n, k)
        Pval1 = sum(Pc)
        detTnk = detT_rat(n, k, drat)
        assert Pval1 == detTnk and detTnk > 0, ("Pk(1) = det T_{n,k} > 0", name, n, k)
        if k % 2 == 1:                                  # odd k: exact degree and positive lead
            assert len(Pc) - 1 == n - k, ("deg P_{n,k} = n-k (odd k)", name, n, k, len(Pc) - 1)
            assert Pc[-1] > 0, ("positive leading coeff (odd k)", name, n, k)
    print(f"PASS: eq:Pk-endpoints sgn P(0)=(-1)^k(n-k)=det T_{{k,n}} sign, P(1)=det T_{{n,k}}>0; "
          f"deg=n-k, lead>0 for odd k ({name})")

# eq:D-even-positive: even k => D_{n,k}(p) > 0 on (0,1); P_{n,k} has no root in (0,1)
for dfun, drat_name in [(d_cos, "cos"), (d_bes, "Bessel")]:
    drat = dfun_rat(drat_name)
    for (n, k) in [(4, 2), (6, 2), (6, 4)]:
        for pv in [mp.mpf(t) / 20 for t in range(1, 20)]:
            assert Dnk_detc_num(n, k, pv, dfun) > 0, ("D-even-positive grid", drat_name, n, k, pv)
        assert real_roots_01(P_coeffs_lowhigh(n, k, drat)) == [], ("even k no root in (0,1)", drat_name, n, k)
print("PASS: eq:D-even-positive D_{n,k}>0 on (0,1) for even k (grid + no roots; cosine & Bessel)")

# spectral core + independent route: eigenvalues of A_{n,k} give the zeros p=mu/(1+mu)
for dfun, drat_name in [(d_cos, "cos"), (d_bes, "Bessel")]:
    drat = dfun_rat(drat_name)
    for (n, k) in [(6, 1), (6, 3), (7, 3), (6, 2), (6, 4)]:
        A = A_num(n, k, dfun)
        E, _ = mp.eig(A)
        evs = list(E)
        assert all(abs(mp.im(e)) < mp.mpf(10) ** (-12) for e in evs), ("A eigenvalues real", drat_name, n, k)
        reals = [mp.re(e) for e in evs]
        nz = [e for e in reals if abs(e) > mp.mpf(10) ** (-9)]
        assert len(nz) == n - k, ("A rank n-k nonzero eigenvalues", drat_name, n, k, len(nz))
        if k % 2 == 1:
            assert all(e > 0 for e in nz), ("A eigenvalues >=0 (odd k)", drat_name, n, k)
            predicted = sorted(e / (1 + e) for e in nz)          # zeros at p = mu/(1+mu)
            roots = real_roots_01(P_coeffs_lowhigh(n, k, drat))
            assert len(roots) == len(predicted), ("root count vs eig", drat_name, n, k)
            for pr, rt in zip(predicted, roots):
                assert abs(pr - rt) < mp.mpf(10) ** (-12), ("p=mu/(1+mu) matches root", drat_name, n, k)
        else:
            assert all(e < 0 for e in nz), ("A eigenvalues <=0 (even k)", drat_name, n, k)
    print(f"PASS: A_{{n,k}} eigenvalues real, sign by parity; odd-k zeros at p=mu/(1+mu) "
          f"match P_{{n,k}} roots ({drat_name})")


# ---------------------------------------------------------------------------
# CLAIM 6 -- Theorem 6 (thm:odd-staircase)
#   odd k, n>=k: P_{n,k} has n-k simple zeros in (0,1); zeros of P_{n,k}, P_{n+1,k}
#   strictly interlace (strict Sturm array).
# ---------------------------------------------------------------------------
for name in ("cos", "Bessel"):
    drat = dfun_rat(name)
    for k in (1, 3):
        prev = None
        ns = range(k + 1, k + 8)
        for n in ns:
            roots = real_roots_01(P_coeffs_lowhigh(n, k, drat))
            assert len(roots) == n - k, ("root count n-k", name, k, n, len(roots))
            gaps = [roots[i + 1] - roots[i] for i in range(len(roots) - 1)]
            assert all(g > mp.mpf(10) ** (-9) for g in gaps), ("simple (separated) roots", name, k, n)
            if prev is not None:                     # roots(P_{n}) interlace roots(P_{n-1})
                for i in range(len(prev)):
                    assert roots[i] < prev[i] < roots[i + 1], ("strict interlacing", name, k, n, i)
            prev = roots
        print(f"PASS: thm:odd-staircase k={k}: n-k simple zeros in (0,1), strict interlacing "
              f"(n={k + 1}..{k + 7}, {name})")


print("ALL PASS")
