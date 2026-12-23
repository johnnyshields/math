#!/usr/bin/env python3
r"""Section 10 "Exact identities at exterior rank one" (\label{sec:scalar}).

Everything is re-derived from the pencil generating function
        sum_n B_n(p) t^n = 1/(1-p+p f(t)),   h = 1-f,   chi = h^{-1},   V = t/h,
so the identities are pinned to the objects that define them.  chi(w) is built
two independent ways -- order-by-order series reversion of h, and the Lagrange
inversion formula chi_k = (1/k)[t^{k-1}] V^k -- and the two are cross-checked.

Model conventions.  f(t) = 0F1(;a;-t) = sum_j (-1)^j d_j t^j, d_j = 1/(j!(a)_j),
so h[n] = (-1)^{n+1} d_n and d_1 != 0.  Three neutral/Bessel instances are used:
a = 1/2 gives f = cos(2 sqrt t) (d_n = 4^n/(2n)!, closed inverse
chi(w) = arcsin^2 sqrt(w/2)); a = 1 gives f = J_0(2 sqrt t) (d_n = 1/(n!)^2);
general symbolic a supplies the centroid / second-moment closed forms.

Verified labels / equations (Section 10):
  * Lemma 36 (lem:reversed-inverse):
      - R_n(w) = w^{n-1} Q_n(1/w) = prod_j (1 - rho_{n,j} w), built from the exact
        B_n recurrence, with the auxiliary identity B_n(p) = sum_ell p^ell [t^n] h^ell.
      - coefficient identity [w^j] R_n = d_1^{-n} [t^n] h^{n-j}, 0<=j<=n (both vanish j=n).
      - residue substitution [t^n] h^{n-j} = [w^j] w^{n+1} chi'/chi^{n+1}.
      - eq:reversed-inverse-congruence  R_n(w) = w^{n+1} chi'/(d_1^n chi^{n+1}) + O(w^{n+1}).
      - eq:log-reversed-inverse  log R_n = n log(w/(d_1 chi)) + log(w chi'/chi) + O(w^{n+1}).
  * Theorem 37 (thm:scalar-exact):
      - eq:scalar-moments  m_ell = ell[w^ell]log(d_1 chi/w) = [t^ell] V^ell
        = [t^{ell-1}] V' V^{ell-1}  (Lagrange middle form); gamma_ell = -ell[w^ell]log(w chi'/chi).
      - eq:exact-power-sums  sum_j rho_{n,j}^ell = n m_ell + gamma_ell for 1<=ell<=n,
        checked against the ACTUAL roots of Q_n (mpmath) and against exact Newton sums.
      - exterior inverse frak_R_1(z) = chi(1/z) solves 1 - f(t) = 1/z; Stieltjes law
        G_{f,1}(z) = -d/dz log chi(1/z) = sum_ell m_ell z^{-ell-1} (moment gen. M(w) = w chi'/chi).
  * Corollary 38 (cor:exact-centroid):
      - (1/(n-1)) sum_j rho_{n,j} = d_2/d_1^2 for n>=2; chi(w) = w/d_1 + (d_2/d_1^3)w^2 + O(w^3);
        m_1 = d_2/d_1^2, gamma_1 = -d_2/d_1^2.  0F1: centroid = a/(2(a+1)).
      - second moment m_2 = 3 d_2^2/d_1^4 - 2 d_3/d_1^3;  0F1: a^2(5a+14)/(12(a+1)^2(a+2)).

Run:  python3 verify_scalar_rank_one.py
"""
import sympy as sp
import mpmath as mp

mp.mp.dps = 45
w = sp.symbols('w')


# ---------------- exact truncated power-series helpers (coeff lists c_0..c_N) --------------
def spad(A, N):
    A = list(A[:N + 1]) + [sp.Integer(0)] * (N + 1 - len(A))
    return A[:N + 1]

def sscale(A, c):                                 # scalar c times the series A
    return [c * x for x in A]

def to_mpf(x):                                     # exact sympy rational -> mpf (all params rational)
    r = sp.Rational(sp.cancel(x))
    return mp.mpf(int(r.p)) / mp.mpf(int(r.q))

def smul(A, B, N):
    A, B = spad(A, N), spad(B, N)
    C = [sp.Integer(0)] * (N + 1)
    for i in range(N + 1):
        if A[i] == 0:
            continue
        for j in range(N + 1 - i):
            if B[j] != 0:
                C[i + j] += A[i] * B[j]
    return C

def sinv(A, N):                                   # 1/A, requires A[0] != 0
    A = spad(A, N)
    assert A[0] != 0
    B = [sp.Integer(0)] * (N + 1)
    B[0] = 1 / A[0]
    for n in range(1, N + 1):
        s = sum(A[i] * B[n - i] for i in range(1, n + 1))
        B[n] = -s / A[0]
    return B

def spow(A, k, N):
    R = [sp.Integer(1)] + [sp.Integer(0)] * N
    for _ in range(k):
        R = smul(R, A, N)
    return R

def sderiv(A, N):                                 # d/dw, returned at length N+1
    A = spad(A, N + 1)
    return [(i + 1) * A[i + 1] for i in range(N + 1)]

def scompose(A, B, N):                            # A(B(w)), requires B[0] == 0
    A, B = spad(A, N), spad(B, N)
    assert B[0] == 0
    R = [A[0]] + [sp.Integer(0)] * N
    powB = [sp.Integer(1)] + [sp.Integer(0)] * N
    for m in range(1, N + 1):
        powB = smul(powB, B, N)
        if A[m] != 0:
            R = [R[i] + A[m] * powB[i] for i in range(N + 1)]
    return R

def slog(A, N):                                   # log A, requires A[0] == 1
    A = spad(A, N)
    assert sp.simplify(A[0] - 1) == 0
    q = smul(sderiv(A, N), sinv(A, N), N)          # A'/A
    L = [sp.Integer(0)] * (N + 1)
    for k in range(1, N + 1):
        L[k] = q[k - 1] / k
    return L


# ---------------- model series and its inverse ----------------
def model_series(a, N):
    """f = 0F1(;a;-t): d_n = 1/(n!(a)_n); h[n] = (-1)^{n+1} d_n, h[0] = 0."""
    d = [sp.Integer(1)] + [1 / (sp.factorial(n) * sp.RisingFactorial(a, n)) for n in range(1, N + 1)]
    h = [sp.Integer(0)] + [(-1) ** (n + 1) * d[n] for n in range(1, N + 1)]
    return d, h

def chi_revert(h, N):
    """chi = h^{-1} by order-by-order reversion: solve h(chi(w)) = w, chi[0] = 0."""
    c = [sp.Integer(0)] * (N + 1)
    c[1] = 1 / h[1]
    for k in range(2, N + 1):
        comp = scompose(h, c, N)                    # h(chi) with current c (c[k] still 0)
        c[k] = c[k] - comp[k] / h[1]                # linear term of comp[k] in c[k] is h[1]
    return c

def chi_lagrange(h, N):
    """chi_k = (1/k)[t^{k-1}] V^k, V = t/h (independent route).

    Needs h through order N+1 for V to be exact through order N.
    """
    Ht = [h[i + 1] if i + 1 < len(h) else sp.Integer(0) for i in range(N + 1)]   # h/t, const term d_1
    V = sinv(Ht, N)                               # V = t/h
    c = [sp.Integer(0)] * (N + 1)
    for k in range(1, N + 1):
        c[k] = spow(V, k, N)[k - 1] / k
    return c, V


# ---------------- exact B_n(p) recurrence and Q_n coefficients ----------------
p = sp.symbols('p')

def Bn_poly(d, n):
    """B_0 = 1, B_n(p) = p sum_{j=1}^n (-1)^{j+1} d_j B_{n-j}(p) as a sympy poly in p."""
    B = [sp.Integer(1)]
    for m in range(1, n + 1):
        s = sum((-1) ** (j + 1) * d[j] * B[m - j] for j in range(1, m + 1))
        B.append(sp.expand(p * s))
    return B[n]

def Qn_monic_coeffs(d, n):
    """Q_n(p) = B_n(p)/(p d_1^n), monic of degree n-1; returns [q_0,...,q_{n-1}], q_{n-1}=1."""
    Bn = Bn_poly(d, n)
    Q = sp.expand(Bn / (p * d[1] ** n))
    poly = sp.Poly(Q, p)
    coeffs = [poly.nth(i) for i in range(n)]         # q_0..q_{n-1}
    assert sp.simplify(coeffs[n - 1] - 1) == 0, ('Q_n not monic', n)
    return coeffs

def newton_power_sums(qcoeffs, L):
    """Power sums p_1..p_L of the monic poly sum_i q_i x^i (deg D=len-1), via Newton."""
    D = len(qcoeffs) - 1
    e = [sp.Integer(0)] * (L + 1); e[0] = sp.Integer(1)
    for k in range(1, L + 1):
        e[k] = (-1) ** k * qcoeffs[D - k] if k <= D else sp.Integer(0)   # q_{D-k}=(-1)^k e_k
    ps = [sp.Integer(0)] * (L + 1)
    for k in range(1, L + 1):
        s = (-1) ** (k - 1) * k * e[k]
        for i in range(1, k):
            s += (-1) ** (i - 1) * e[i] * ps[k - i]
        ps[k] = sp.expand(s)
    return ps


def critical_pc(a):
    """p_c = 1/(1 - f(tau_1)), tau_1 the first positive critical point of f = 0F1(;a;-t)."""
    if a == sp.Rational(1, 2):
        return mp.mpf(1) / 2                          # f=cos(2 sqrt t): tau_1=pi^2/4, f=-1, p_c=1/2
    av = to_mpf(a)
    tau = mp.besseljzero(av, 1) ** 2 / 4              # first positive critical point of 0F1(;a;-t)
    m = mp.hyp0f1(av, -tau)
    return 1 / (1 - m)


# =========================================================================================
# (0) chi is well defined: two constructions agree, and h(chi(w)) = w
# =========================================================================================
# Lemma 36 / Theorem 37 setup (sec:scalar): chi = h^{-1}, chi(w) = w/d_1 + O(w^2)
print("=== (0) chi = h^{-1}: reversion vs Lagrange, and closed form for a=1/2 ===")
for a in [sp.Rational(1, 2), sp.Integer(1), sp.Integer(2)]:
    N = 8
    d, h = model_series(a, N + 1)
    c_rev = chi_revert(h, N)
    c_lag, _ = chi_lagrange(h, N)
    for k in range(N + 1):
        assert sp.simplify(c_rev[k] - c_lag[k]) == 0, (a, 'chi reversion != Lagrange', k)
    assert sp.simplify(c_rev[1] - 1 / d[1]) == 0, (a, 'chi_1 = 1/d_1')
    # h(chi(w)) = w exactly through order N
    hchi = scompose(h, c_rev, N)
    assert sp.simplify(hchi[1] - 1) == 0 and all(sp.simplify(hchi[k]) == 0 for k in [0] + list(range(2, N + 1)))
    print("  a=%s: series reversion == Lagrange inversion; h(chi)=w through order %d" % (a, N))

# a=1/2 closed form chi(w) = arcsin^2 sqrt(w/2): series match + numeric inverse
a = sp.Rational(1, 2)
d, h = model_series(a, 8)
c_rev = chi_revert(h, 8)
chi_closed = sp.asin(sp.sqrt(w / 2)) ** 2
closed_series = [sp.series(chi_closed, w, 0, 9).removeO().coeff(w, k) for k in range(9)]
for k in range(9):
    assert sp.simplify(c_rev[k] - closed_series[k]) == 0, ('a=1/2 chi vs arcsin^2', k)
def h_num_half(t): return 1 - mp.cos(2 * mp.sqrt(t))
def chi_num_half(ww): return mp.asin(mp.sqrt(ww / 2)) ** 2
for wv in (mp.mpf('0.2'), mp.mpf('0.6'), mp.mpf('1.3')):
    assert abs(h_num_half(chi_num_half(wv)) - wv) < mp.mpf(10) ** (-38), ('a=1/2 h(chi)=w numeric', wv)
print("  a=1/2: chi(w)=arcsin^2 sqrt(w/2) matches reversion; h(chi(w))=w to 1e-38")
print("PASS: chi well defined (two independent constructions + closed form)")


# =========================================================================================
# (A) Lemma 36 (lem:reversed-inverse): coefficient identity, residue substitution,
#     eq:reversed-inverse-congruence, eq:log-reversed-inverse
# =========================================================================================
print("\n=== (A) Lemma 36: reversed-polynomial congruence (eq:reversed-inverse-congruence) ===")
for a in [sp.Rational(1, 2), sp.Integer(1)]:
    for n in (2, 3, 4, 5, 6):
        N = n + 1
        d, h = model_series(a, N)
        d1 = d[1]
        chi = chi_revert(h, N)
        U = chi[1:]                                    # chi/w, U[0] = 1/d_1
        chip = sderiv(chi, N)                          # chi'
        # RHS_n[j] = [w^j] w^{n+1} chi'/chi^{n+1} = [w^j] chi'/U^{n+1}
        rhs = smul(chip, sinv(spow(U, n + 1, N), N), N)

        # R_n from the exact B_n recurrence: [w^j]R_n = q_{n-1-j}
        q = Qn_monic_coeffs(d, n)                       # q_0..q_{n-1}
        Rn = [q[n - 1 - j] for j in range(n)] + [sp.Integer(0)]   # length n+1, R_n[n]=0

        # auxiliary identity  B_n(p) = sum_{ell=1}^n p^ell [t^n] h^ell
        Bn = sp.Poly(Bn_poly(d, n), p)
        hpow = [sp.Integer(1)] + [sp.Integer(0)] * N     # h^0
        tn_hpow = {}
        for ell in range(1, n + 1):
            hpow = smul(hpow, h, N)
            tn_hpow[ell] = hpow[n]                        # [t^n] h^ell
            assert sp.simplify(Bn.nth(ell) - tn_hpow[ell]) == 0, (a, n, ell, 'B_n = sum p^ell [t^n]h^ell')

        # coefficient identity + residue substitution, 0<=j<=n
        for j in range(n + 1):
            hnj = tn_hpow[n - j] if n - j >= 1 else (sp.Integer(1) if n - j == 0 else None)
            if n - j == 0:
                hnj = sp.Integer(0) if n >= 1 else sp.Integer(1)   # [t^n] h^0 = [t^n]1 = 0 (n>=1)
            # coefficient identity  [w^j]R_n = d_1^{-n}[t^n]h^{n-j}
            assert sp.simplify(Rn[j] - hnj / d1 ** n) == 0, (a, n, j, 'coeff identity')
            # residue substitution  [t^n]h^{n-j} = [w^j] w^{n+1}chi'/chi^{n+1}  (rhs carries no d_1)
            assert sp.simplify(hnj - rhs[j]) == 0, (a, n, j, 'residue substitution')
            # the congruence itself, R_n[j] == RHS_n[j] = d_1^{-n}[w^j]w^{n+1}chi'/chi^{n+1}
            assert sp.simplify(Rn[j] - rhs[j] / d1 ** n) == 0, (a, n, j, 'eq:reversed-inverse-congruence')
        assert sp.simplify(Rn[n]) == 0 and sp.simplify(rhs[n]) == 0, (a, n, 'both vanish at j=n')

        # eq:log-reversed-inverse: log R_n = n log(w/(d_1 chi)) + log(w chi'/chi) + O(w^{n+1})
        d1U = sscale(U, d1)                              # d_1 * chi/w, constant term 1
        term1 = [-n * x for x in slog(d1U, N)]           # n log(w/(d_1 chi)) = -n log(d_1 chi/w)
        term2 = slog(smul(chip, sinv(U, N), N), N)        # log(w chi'/chi) = log(chi'/U)
        logR = slog(Rn, N)
        for j in range(n + 1):
            assert sp.simplify(logR[j] - (term1[j] + term2[j])) == 0, (a, n, j, 'eq:log-reversed-inverse')
    print("  a=%s: R_n congruence + log form + coeff identity + residue subst. exact (n=2..6)" % a)
print("PASS: Lemma 36 (lem:reversed-inverse) verified symbolically")

# symbolic-a spot check of the congruence at small n (identity is not tied to a specific a)
print("--- symbolic-a check of eq:reversed-inverse-congruence (n=2,3) ---")
asym = sp.symbols('a', positive=True)
for n in (2, 3):
    N = n + 1
    d, h = model_series(asym, N)
    d1 = d[1]
    chi = chi_revert(h, N)
    U = chi[1:]                                    # chi/w, U[0] = 1/d_1
    chip = sderiv(chi, N)
    rhs = smul(chip, sinv(spow(U, n + 1, N), N), N)
    q = Qn_monic_coeffs(d, n)
    Rn = [q[n - 1 - j] for j in range(n)] + [sp.Integer(0)]
    for j in range(n + 1):
        assert sp.simplify(Rn[j] - rhs[j] / d1 ** n) == 0, ('symbolic a', n, j)
print("PASS: congruence holds for symbolic a (n=2,3)")


# =========================================================================================
# (B) Theorem 37 (thm:scalar-exact) eq:scalar-moments: three forms of m_ell agree; gamma_ell
# =========================================================================================
print("\n=== (B) Theorem 37 (eq:scalar-moments): m_ell three forms + gamma_ell ===")
for a in [sp.Rational(1, 2), sp.Integer(1), sp.Integer(2)]:
    N = 6
    d, h = model_series(a, N + 1)
    d1 = d[1]
    chi = chi_revert(h, N + 1)                       # chi to order N+1 so U = chi[1:] is exact to N
    _, V = chi_lagrange(h, N)
    U = chi[1:]                                    # chi/w, U[0] = 1/d_1
    chip = sderiv(chi, N)
    d1U = sscale(U, d1)                                  # d_1 chi/w
    log_d1U = slog(d1U, N)
    for ell in range(1, N + 1):
        m_log = ell * log_d1U[ell]                        # ell[w^ell]log(d_1 chi/w)
        m_lag = spow(V, ell, N)[ell]                    # [t^ell] V^ell
        m_mid = spow(V, ell - 1, N)                     # [t^{ell-1}] V' V^{ell-1}
        m_mid = smul(sderiv(V, N), m_mid, N)[ell - 1]
        assert sp.simplify(m_log - m_lag) == 0, (a, ell, 'm_ell: log form vs [t]V^ell')
        assert sp.simplify(m_log - m_mid) == 0, (a, ell, 'm_ell: Lagrange middle form')
    print("  a=%s: m_ell = ell[w^ell]log(d_1 chi/w) = [t^ell]V^ell = [t^{ell-1}]V'V^{ell-1} (ell=1..6)" % a)
print("PASS: eq:scalar-moments (three equivalent forms of m_ell)")


# =========================================================================================
# (C) Theorem 37 eq:exact-power-sums: sum rho^ell = n m_ell + gamma_ell for 1<=ell<=n.
#     Independent routes: (1) series formula, (2) ACTUAL roots of Q_n (mpmath), (3) exact Newton.
# =========================================================================================
print("\n=== (C) eq:exact-power-sums: sum_j rho_{n,j}^ell = n m_ell + gamma_ell ===")
for a in [sp.Rational(1, 2), sp.Integer(1), sp.Integer(2)]:
    Nser = 4
    d, h = model_series(a, Nser + 1)
    d1 = d[1]
    chi = chi_revert(h, Nser + 1)                    # order Nser+1 so U = chi[1:] is exact to Nser
    U = chi[1:]                                    # chi/w, U[0] = 1/d_1
    chip = sderiv(chi, Nser)
    d1U = sscale(U, d1)                                  # d_1 chi/w
    log_d1U = slog(d1U, Nser)
    log_wchip = slog(smul(chip, sinv(U, Nser), Nser), Nser)     # log(w chi'/chi)
    m = {ell: ell * log_d1U[ell] for ell in range(1, Nser + 1)}
    gamma = {ell: -ell * log_wchip[ell] for ell in range(1, Nser + 1)}

    pc = critical_pc(a)
    d_big, _ = model_series(a, 8)                    # d to order n for the Q_n recurrence
    for n in (4, 6, 8):
        # route (3): exact Newton power sums from the exact Q_n coefficients
        qc = Qn_monic_coeffs(d_big, n)
        ps_newton = newton_power_sums(qc, 3)
        # route (2): actual roots of Q_n via mpmath (root isolation in (0,p_c))
        hi_to_lo = [to_mpf(qc[i]) for i in range(n - 1, -1, -1)]      # [1, q_{n-2},...,q_0]
        roots = mp.polyroots(hi_to_lo, maxsteps=2000, extraprec=300)
        assert len(roots) == n - 1, (a, n, 'root count')
        rr = []
        for z in roots:
            assert abs(mp.im(z)) < mp.mpf(10) ** (-30), (a, n, 'root not real', z)
            re = mp.re(z)
            assert mp.mpf(0) < re < pc, (a, n, 'root outside (0,p_c)', float(re), float(pc))
            rr.append(re)
        rr.sort(reverse=True)                                     # rho_{n,1} > ... > rho_{n,n-1}
        for ell in (1, 2, 3):
            rhs_series = n * m[ell] + gamma[ell]                  # route (1)
            assert sp.simplify(ps_newton[ell] - rhs_series) == 0, (a, n, ell, 'Newton vs series')
            ssum = mp.fsum(x ** ell for x in rr)                  # route (2)
            assert abs(ssum - to_mpf(rhs_series)) < mp.mpf(10) ** (-28), \
                (a, n, ell, 'actual roots vs n m_ell + gamma_ell', float(ssum))
    print("  a=%s: sum rho^ell = n m_ell + gamma_ell exact for n=4,6,8, ell=1,2,3 "
          "(series == Newton == actual roots)" % a)
print("PASS: eq:exact-power-sums (three independent routes)")


# =========================================================================================
# (D) Corollary 38 (cor:exact-centroid): centroid = d_2/d_1^2; chi expansion; m_1, gamma_1
# =========================================================================================
print("\n=== (D) Corollary 38 (cor:exact-centroid) ===")
# symbolic a: chi = w/d_1 + (d_2/d_1^3) w^2 + O(w^3); m_1 = d_2/d_1^2 = a/(2(a+1)); gamma_1 = -d_2/d_1^2
d, h = model_series(asym, 4)
d1, d2 = d[1], d[2]
chi = chi_revert(h, 4)
assert sp.simplify(chi[1] - 1 / d1) == 0, 'chi_1 = 1/d_1'
assert sp.simplify(chi[2] - d2 / d1 ** 3) == 0, 'chi_2 = d_2/d_1^3'
U = chi[1:]                                        # chi/w, U[0] = 1/d_1
log_d1U = slog(sscale(U, d1), 4)
chip = sderiv(chi, 4)
log_wchip = slog(smul(chip, sinv(U, 4), 4), 4)
m1 = 1 * log_d1U[1]
gamma1 = -1 * log_wchip[1]
assert sp.simplify(m1 - d2 / d1 ** 2) == 0, 'm_1 = d_2/d_1^2'
assert sp.simplify(gamma1 + d2 / d1 ** 2) == 0, 'gamma_1 = -d_2/d_1^2'
centroid_sym = sp.simplify(d2 / d1 ** 2)
assert sp.simplify(centroid_sym - asym / (2 * (asym + 1))) == 0, '0F1 centroid = a/(2(a+1))'
print("  symbolic a: chi=w/d_1+(d_2/d_1^3)w^2+...; m_1=d_2/d_1^2=a/(2(a+1)); gamma_1=-d_2/d_1^2")

# numeric: (1/(n-1)) sum rho = d_2/d_1^2 against actual roots
for a in [sp.Rational(1, 2), sp.Integer(1), sp.Integer(2)]:
    dn, _ = model_series(a, 13)                      # d to order n for the Q_n recurrence
    cent = sp.cancel(dn[2] / dn[1] ** 2)
    pc = critical_pc(a)
    for n in (5, 9, 13):
        qc = Qn_monic_coeffs(dn, n)
        hi_to_lo = [to_mpf(qc[i]) for i in range(n - 1, -1, -1)]
        roots = mp.polyroots(hi_to_lo, maxsteps=2000, extraprec=300)
        rr = [mp.re(z) for z in roots]
        assert all(mp.mpf(0) < x < pc for x in rr), (a, n, 'centroid roots range')
        emp = mp.fsum(rr) / (n - 1)
        assert abs(emp - to_mpf(cent)) < mp.mpf(10) ** (-28), (a, n, 'centroid', float(emp), float(cent))
    print("  a=%s: (1/(n-1)) sum rho = d_2/d_1^2 = %s exact (n=5,9,13)"
          % (a, mp.nstr(to_mpf(cent), 12)))
print("PASS: Corollary 38 (exact centroid)")


# =========================================================================================
# (E) Second moment m_2 = 3 d_2^2/d_1^4 - 2 d_3/d_1^3;  0F1: a^2(5a+14)/(12(a+1)^2(a+2))
# =========================================================================================
print("\n=== (E) second moment m_2 (Section 10 closed form) ===")
d, h = model_series(asym, 5)
d1, d2, d3 = d[1], d[2], d[3]
_, V = chi_lagrange(h, 4)
m2_lag = spow(V, 2, 4)[2]                                        # [t^2] V^2
m2_d = 3 * d2 ** 2 / d1 ** 4 - 2 * d3 / d1 ** 3
m2_0f1 = asym ** 2 * (5 * asym + 14) / (12 * (asym + 1) ** 2 * (asym + 2))
assert sp.simplify(m2_lag - m2_d) == 0, 'm_2: Lagrange vs d-formula'
assert sp.simplify(m2_lag - m2_0f1) == 0, 'm_2: closed 0F1 form'
print("  symbolic a: m_2 = [t^2]V^2 = 3 d_2^2/d_1^4 - 2 d_3/d_1^3 = a^2(5a+14)/(12(a+1)^2(a+2))")
# spot values against the second power sum / (n-1) -> m_2 limit trend (a=1)
for a in [sp.Rational(1, 2), sp.Integer(1), sp.Integer(3)]:
    val = to_mpf(m2_0f1.subs(asym, a))
    dn, hn = model_series(a, 3)
    _, Vn = chi_lagrange(hn, 2)
    assert abs(to_mpf(spow(Vn, 2, 2)[2]) - val) < mp.mpf(10) ** (-35), (a, 'm2 spot')
    print("  a=%s: m_2 = %s" % (a, mp.nstr(val, 12)))
print("PASS: second moment closed form")


# =========================================================================================
# (F) exterior inverse frak_R_1(z) = chi(1/z) and Stieltjes law G_{f,1}(z) = -d/dz log chi(1/z)
# =========================================================================================
print("\n=== (F) frak_R_1(z)=chi(1/z); G_{f,1}(z) = -d/dz log chi(1/z) = sum m_ell z^{-ell-1} ===")
# moment generating function M(w) = w chi'/chi = sum_{ell>=0} m_ell w^ell (symbolic)
for a in [sp.Rational(1, 2), sp.Integer(1)]:
    N = 6
    d, h = model_series(a, N + 1)
    d1 = d[1]
    chi = chi_revert(h, N + 1)                       # order N+1 so U = chi[1:] is exact to N
    U = chi[1:]                                    # chi/w, U[0] = 1/d_1
    chip = sderiv(chi, N)
    Mser = smul(chip, sinv(U, N), N)                              # w chi'/chi = chi'/U
    log_d1U = slog(sscale(U, d1), N)
    assert sp.simplify(Mser[0] - 1) == 0, (a, 'M(0)=m_0=1')
    for ell in range(1, N + 1):
        assert sp.simplify(Mser[ell] - ell * log_d1U[ell]) == 0, (a, ell, 'M(w)=sum m_ell w^ell')
    print("  a=%s: M(w)=w chi'/chi has [w^ell] = m_ell (ell=0..6)" % a)

# a=1/2 numeric: G(z) = -d/dz log chi(1/z) equals sum m_ell z^{-ell-1}, and chi(1/z) solves 1-f=1/z
a = sp.Rational(1, 2)
N = 30
d, h = model_series(a, N + 1)
chi = chi_revert(h, N + 1)                          # order N+1 so U = chi[1:] is exact to N
U = chi[1:]                                        # chi/w, U[0] = 1/d_1
log_d1U = slog(sscale(U, d[1]), N)
mvals = [mp.mpf(1)] + [to_mpf(ell * log_d1U[ell]) for ell in range(1, N + 1)]
def chi_of(ww): return mp.asin(mp.sqrt(ww / 2)) ** 2             # closed chi for a=1/2
def G_exact(z): return -mp.diff(lambda zz: mp.log(chi_of(1 / zz)), z)
def f_half(t): return mp.cos(2 * mp.sqrt(t))
for z in (mp.mpf(4), mp.mpf(8)):
    # exterior inverse solves 1 - f(t) = 1/z at t = chi(1/z)
    t = chi_of(1 / z)
    assert abs((1 - f_half(t)) - 1 / z) < mp.mpf(10) ** (-38), ('frak_R_1 solves 1-f=1/z', float(z))
    Gz = G_exact(z)
    approx = mp.fsum(mvals[ell] * z ** (-ell - 1) for ell in range(N + 1))
    assert abs(Gz - approx) < mp.mpf(10) ** (-20), ('Stieltjes law', float(z), float(Gz), float(approx))
    # tail shrinks as more moments are added (convergence of the moment series)
    part = [abs(Gz - mp.fsum(mvals[ell] * z ** (-ell - 1) for ell in range(L + 1))) for L in (6, 12, 24)]
    assert part[0] > part[1] > part[2], ('moment series converges', float(z), [float(x) for x in part])
print("  a=1/2: chi(1/z) solves 1-f(t)=1/z; -d/dz log chi(1/z) = sum m_ell z^{-ell-1} (converges)")
print("PASS: exterior inverse and rank-one Stieltjes law")


# =========================================================================================
# (G) Corollary 39 (cor:scalar-rigidity): the reconstruction transform Xi_mu
# =========================================================================================
#   Xi_mu(w) = w exp{ -int log(1-wp) dmu(p) },
#   Xi_{mu_{f,1}}(w) = d_1 chi(w),        f(u/d_1) = 1 - Xi^{<-1>}(u)   (germs at 0),
# and hence  mu_{f,1} = mu_{g,1}  <=>  g(ct) = f(t) for some c > 0, with p_r and C_r
# dilation-invariant.
print("\n=== (G) Corollary 39 (cor:scalar-rigidity): Xi_mu, reconstruction, dilation rigidity ===")


def sexp(A, N):
    """exp A for a series with A[0] = 0, via E' = A' E, E[0] = 1."""
    A = spad(A, N)
    assert sp.simplify(A[0]) == 0, "sexp needs A[0] = 0"
    E = [sp.Integer(1)] + [sp.Integer(0)] * N
    for n in range(1, N + 1):
        E[n] = sum(k * A[k] * E[n - k] for k in range(1, n + 1)) / n
    return E


def srevert(A, N):
    """Compositional inverse of A with A[0] = 0, A[1] != 0 (same scheme as chi_revert)."""
    A = spad(A, N)
    assert sp.simplify(A[0]) == 0 and A[1] != 0, "srevert needs A[0]=0, A[1]!=0"
    c = [sp.Integer(0)] * (N + 1)
    c[1] = 1 / A[1]
    for k in range(2, N + 1):
        comp = scompose(A, c, N)
        c[k] = c[k] - comp[k] / A[1]
    return c


# (G-i) the step from the DEFINITION of Xi to its moment series is asserted, not assumed:
#       -log(1-wp) = sum_{ell>=1} (wp)^ell/ell, so -int log(1-wp) dmu = sum_ell m_ell w^ell/ell.
NG = 8
pp = sp.symbols('pp')
neg_log = [sp.Integer(0)] + [pp ** ell / ell for ell in range(1, NG + 1)]      # -log(1-wp) in w
lg = slog([sp.Integer(1)] + [-pp] + [sp.Integer(0)] * (NG - 1), NG)            # log(1-wp)
for ell in range(NG + 1):
    assert sp.simplify(lg[ell] + neg_log[ell]) == 0, ("-log(1-wp) expansion", ell)
print("  (G-i) -log(1-wp) = sum_{ell>=1}(wp)^ell/ell, so the Xi exponent is sum m_ell w^ell/ell")

# (G-ii) Xi_{mu_{f,1}} = d_1 chi, exactly, for both models and for symbolic a.
for a in [sp.Rational(1, 2), sp.Integer(1), sp.symbols('a', positive=True)]:
    N = NG
    d, h = model_series(a, N + 1)
    d1 = d[1]
    chi = chi_revert(h, N + 1)
    U = chi[1:]                                                  # chi/w, U[0] = 1/d_1
    m = [sp.Integer(1)] + [ell * slog(sscale(U, d1), N)[ell] for ell in range(1, N + 1)]
    S = [sp.Integer(0)] + [m[ell] / ell for ell in range(1, N + 1)]   # the Xi exponent
    Xi = smul([sp.Integer(0), sp.Integer(1)] + [sp.Integer(0)] * (N - 1), sexp(S, N), N)
    d1chi = sscale(spad(chi, N), d1)
    for ell in range(N + 1):
        assert sp.simplify(Xi[ell] - d1chi[ell]) == 0, (a, ell, "Xi_mu = d_1 chi")
    assert sp.simplify(Xi[1] - 1) == 0, (a, "Xi(w) = w + O(w^2)")

    # (G-iii) reconstruction f(u/d_1) = 1 - Xi^{<-1>}(u).
    Xinv = srevert(Xi, N)
    f_series = [sp.Integer(1)] + [-h[n] for n in range(1, N + 1)]     # f = 1 - h
    f_scaled = [f_series[n] / d1 ** n for n in range(N + 1)]          # f(u/d_1)
    recon = [sp.Integer(1) - Xinv[0]] + [-Xinv[n] for n in range(1, N + 1)]
    for ell in range(N + 1):
        assert sp.simplify(f_scaled[ell] - recon[ell]) == 0, \
            (a, ell, "f(u/d_1) = 1 - Xi^{<-1>}(u)")
print("  (G-ii,iii) Xi_mu = d_1 chi and f(u/d_1) = 1 - Xi^{-1}(u), exact (a=1/2, 1, symbolic a)")

# (G-iv) dilation rigidity, forward: g(ct) = f(t) => same moments, same d_1 chi.
#        g(t) = f(t/c) has d_n(g) = d_n/c^n, so d_1(f) = c d_1(g) and chi[g] = c chi[f].
for a in [sp.Rational(1, 2), sp.Integer(1)]:
    for c in [sp.Integer(3), sp.Rational(2, 5)]:
        N = NG
        d, h = model_series(a, N + 1)
        hg = [h[n] / c ** n for n in range(len(h))]                  # h_g(t) = h(t/c)
        chi_f, chi_g = chi_revert(h, N + 1), chi_revert(hg, N + 1)
        d1f, d1g = d[1], d[1] / c
        assert sp.simplify(d1f - c * d1g) == 0, (a, c, "d_1(f) = c d_1(g)")
        for ell in range(1, N + 1):
            assert sp.simplify(chi_g[ell] - c * chi_f[ell]) == 0, (a, c, ell, "chi[g] = c chi[f]")
        Uf, Ug = chi_f[1:], chi_g[1:]
        mf = [ell * slog(sscale(Uf, d1f), N)[ell] for ell in range(1, N + 1)]
        mg = [ell * slog(sscale(Ug, d1g), N)[ell] for ell in range(1, N + 1)]
        for i in range(N):
            assert sp.simplify(mf[i] - mg[i]) == 0, (a, c, i + 1, "dilation preserves m_ell")
print("  (G-iv) g(ct)=f(t) => d_1(f)chi[f] = d_1(g)chi[g] and every m_ell agrees (c=3, 2/5)")

# (G-v) the converse is load-bearing: symbols NOT related by a dilation are separated by
#       the measure.  m_1 = d_2/d_1^2 = a/(2(a+1)) is itself dilation-invariant, so a
#       difference in m_1 rules out every c > 0 at once.
N = NG
mm = {}
for a in [sp.Rational(1, 2), sp.Integer(1), sp.Integer(2)]:
    d, h = model_series(a, N + 1)
    U = chi_revert(h, N + 1)[1:]
    mm[a] = slog(sscale(U, d[1]), N)[1]
    assert sp.simplify(mm[a] - a / (2 * (a + 1))) == 0, (a, "m_1 = a/(2(a+1))")
avals = list(mm)
for i in range(len(avals)):
    for j in range(i + 1, len(avals)):
        assert sp.simplify(mm[avals[i]] - mm[avals[j]]) != 0, \
            (avals[i], avals[j], "distinct symbols must have distinct measures")
print("  (G-v) m_1 = a/(2(a+1)) is dilation-invariant and separates a=1/2, 1, 2, so the")
print("        equivalence is not vacuous: non-dilates have different mu_{f,1}")

# (G-vi) the dilation acts trivially on p_r and C_r, and scales tauhat_r by c.
#        Neutral cosine, r=1: tauhat = pi^2/4, m = -1, p_1 = 1/2, C_1 = pi^4/32.
def f_dil(t, c): return mp.cos(2 * mp.sqrt(t / c))
for c in (mp.mpf(3), mp.mpf("0.4")):
    tau_f = mp.pi ** 2 / 4
    tau_g = c * tau_f                                        # critical point scales by c
    assert abs(mp.diff(lambda t: f_dil(t, c), tau_g)) < mp.mpf(10) ** (-30), \
        ("tauhat_r(g) = c tauhat_r(f)", float(c))
    m_f, m_g = mp.cos(2 * mp.sqrt(tau_f)), f_dil(tau_g, c)
    assert abs(m_f - m_g) < mp.mpf(10) ** (-35), ("m_r dilation-invariant", float(c))
    p_f, p_g = 1 / (1 - m_f), 1 / (1 - m_g)
    assert abs(p_f - p_g) < mp.mpf(10) ** (-35) and abs(p_f - mp.mpf(1) / 2) < mp.mpf(10) ** (-35), \
        ("p_r dilation-invariant", float(c))
    # kappa picks up c^{-2} and tauhat^2 picks up c^2, so C_r is unchanged.
    k_f = mp.diff(lambda t: mp.cos(2 * mp.sqrt(t)), tau_f, 2) / 2
    k_g = mp.diff(lambda t: f_dil(t, c), tau_g, 2) / 2
    assert abs(k_g - k_f / c ** 2) < mp.mpf(10) ** (-28), ("kappa_r scales by c^-2", float(c))
    C_f = mp.pi ** 2 * k_f * p_f ** 2 * tau_f ** 2
    C_g = mp.pi ** 2 * k_g * p_g ** 2 * tau_g ** 2
    assert abs(C_f - C_g) < mp.mpf(10) ** (-25) * abs(C_f), ("C_r dilation-invariant", float(c))
    assert abs(C_f - mp.pi ** 4 / 32) < mp.mpf(10) ** (-30), "C_1 = pi^4/32 for the cosine"
print("  (G-vi) dilation: tauhat_r -> c tauhat_r, kappa_r -> kappa_r/c^2, while m_r, p_r=1/2")
print("         and C_1=pi^4/32 are unchanged (c = 3, 2/5)")


# (G-vii) cor:scalar-rigidity also claims beta_r exactly, so beta_r must be dilation
# invariant.  The derivative term carries (c tauhat)(f'''/c^3)/(3 f''/c^2) and the
# inner-pole term 2(c tauhat) * (1/c) sum, so both are unchanged; this checks it.
def beta_neutral_dil(c, r):
    r"""eq:staircase-beta for g(t)=cos(2 sqrt(t/c)) at odd rank k=2r-1.

    At p_r=1/2 every inner critical point is a DOUBLE root of f(t)=-1, so the 2r-2
    inner poles are the varpi_s^2 for s<r, each taken twice (cf. the double
    occurrence recorded in cor:neutral-staircase-global's proof).
    """
    varpi = lambda j: (2 * j - 1) * mp.pi / 2
    tau = c * varpi(r) ** 2
    g = lambda t: mp.cos(2 * mp.sqrt(t / c))
    f2, f3 = mp.diff(g, tau, 2), mp.diff(g, tau, 3)
    eta = [c * varpi(s) ** 2 for s in range(1, r) for _ in (0, 1)]
    inner = mp.fsum(1 / (e - tau) for e in eta) if eta else mp.mpf(0)
    return (2 * r - 1) + tau * f3 / (3 * f2) + 2 * tau * inner


for _r in (1, 2, 3):
    _ref = beta_neutral_dil(mp.mpf(1), _r)
    for _c in (mp.mpf(3), mp.mpf("0.4")):
        assert abs(beta_neutral_dil(_c, _r) - _ref) < mp.mpf(10) ** (-12) * max(1, abs(_ref)), \
            ("beta_r dilation-invariant", _r, float(_c))
# pinned to the closed form of eq:neutral-staircase-beta: 1/2, -2, -71/12
assert abs(beta_neutral_dil(mp.mpf(1), 1) - mp.mpf(1) / 2) < mp.mpf(10) ** (-15)
assert abs(beta_neutral_dil(mp.mpf(1), 2) + 2) < mp.mpf(10) ** (-13)
print("  (G-vii) beta_r is dilation-invariant at r=1,2,3 (c = 3, 2/5), and equals")
print("          1/2 and -2 at r=1,2, so cor:scalar-rigidity may claim it")
print("PASS: cor:scalar-rigidity  Xi_mu reconstruction and dilation rigidity")


print("\nALL PASS  (Section 10 exact rank-one identities; dps=%d)" % mp.mp.dps)
