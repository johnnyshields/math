r"""Paper section 5 (The scalar-to-exterior spectral transform) -- thm:moment-Toeplitz,
rem:beyond-survival, cor:functor-limit, prop:no-Markov.

Can the survival hypothesis be dropped from the measure clause of thm:moment-Toeplitz?

The theorem's first clause -- pencil eq:Pi-mu and P_{n,k} of eq:Pnk share a zero
multiset -- already carries no survival hypothesis.  Survival appears only in the
measure clause eq:finite-mu-transform, as "surviving odd rank".  rem:beyond-survival
asserts the clause holds at every (n,k) with a nonvanishing pencil, surviving or not,
and names the two inputs its proof consumes.  This file checks both inputs, exhibits
the separation between the two hypotheses, and probes the three facts the measure
clause needs beyond the two named inputs.

Checks:
  W1  dhat_r(mu_f) = d_r / d_1^r, from eq:moments and eq:dhat-mu    (first named input)
  W2  Pi^mu_{n,k}(p) = d_1^{-kn} P_{n,k}(p) identically in p,       (second named input)
      the constant nonzero and free of p
  W3  Delta_{n,k} = cD_{n,k}(1), and Delta_{k,n}(D) = Delta_{n,k}(D^vee)
  W4  Non-vacuity: odd k, pencil not identically zero, rank k NOT surviving at
      degree n.  At every such witness deg P_{n,k} = n-k, all zeros real, all in
      [0,1], and the two normalized zero measures agree
  W5  Survival implies a nonvanishing pencil across the sweep, so the pencil
      condition is strictly weaker and the widening is not empty
  W6  Parity: at even k every zero of a nonvanishing pencil lying in [0,1] is
      structural (0 or 1), and the count deg P_{n,k} = n-k can fail there
  W7  prop:no-Markov's balanced terminal stratum a=b=k SURVIVES at every degree,
      so it reaches the measure clause without the widening; the closed form
      Delta_{n,R} = K_{A,C} A_*^{n-R} follows from eq:balanced-collapse at p=1

Definitions (paper):
  D(z) = e^{gamma z} prod_i (1+alpha_i z) / prod_j (1-beta_j z) = sum_n d_n z^n,  d_0 = 1
  f(t) = D(-t),  h(t) = 1 - f(t),  d_1 = gamma + sum alpha_i + sum beta_j
  a = #{alpha_i > 0},  b = #{beta_j > 0},  R = max(a,b)
  m_ell = [t^ell] (t/h(t))^ell                                        (eq:moments)
  dhat_0 = 1,  dhat_r = ((-1)^{r+1}/r) [w^{r-1}] exp{-r sum_l (m_l/l) w^l}
                                                                      (eq:dhat-mu)
  c_0(p) = 1,  c_m(p) = p d_m  (m >= 1),  cD_{n,k} = det[c_{k+j-i}(p)]_{i,j=0}^{n-1}
  P_{n,k}   = cD_{n,k} / p^k                                          (eq:Pnk)
  T_{n,k}   = [d_{k+j-i}]_{i,j=0}^{n-1},   Delta_{n,k} = det T_{n,k}  (eq:pencil-matrix)
  T^mu_{n,k}= [dhat_{k+j-i}]_{i,j=0}^{n-1}                            (eq:T-mu)
  Pi^mu_{n,k}(p) = p^{-k} det(p T^mu_{n,k} + (1-p) S_n^k)             (eq:Pi-mu)
  rank k survives at degree n  <=>  Delta_{n,k} > 0 and Delta_{k,n} > 0
  D^vee(z) = 1/D(-z), the Edrei reflection                            (eq:reflection)

Run: python3 check_survival_widen.py
"""

import sympy as sp

p, w = sp.symbols("p w")

NMAX = 22          # length of every coefficient list
NTOP = 8           # largest block size swept
KTOP = 5           # largest shift swept


# ---------------------------------------------------------------------------
# Exact power series as coefficient lists over the rationals.
# ---------------------------------------------------------------------------
def conv(a, b, N):
    out = [sp.Integer(0)] * (N + 1)
    for i in range(min(len(a), N + 1)):
        if a[i] == 0:
            continue
        for j in range(min(len(b), N + 1 - i)):
            out[i + j] += a[i] * b[j]
    return out


def dcoeffs(gamma, alphas, betas, N=NMAX):
    """Coefficients d_0..d_N of eq:SE-symbol, exactly."""
    g = sp.Rational(gamma)
    if g == 0:
        d = [sp.Integer(1)] + [sp.Integer(0)] * N
    else:
        d = [g**m / sp.factorial(m) for m in range(N + 1)]
    for al in alphas:
        d = conv(d, [sp.Integer(1), sp.Rational(al)], N)
    for be in betas:
        d = conv(d, [sp.Rational(be) ** m for m in range(N + 1)], N)
    return d


def reflect(gamma, alphas, betas):
    """D^vee = 1/D(-z) interchanges the alphas with the betas and fixes gamma."""
    return (gamma, list(betas), list(alphas))


def dget(d, m):
    if m < 0:
        return sp.Integer(0)
    return d[m] if m < len(d) else sp.Integer(0)


def Delta(d, size, shift):
    """Delta_{size,shift} = det[d_{shift+j-i}]_{i,j=0}^{size-1}."""
    M = sp.zeros(size, size)
    for i in range(size):
        for j in range(size):
            M[i, j] = dget(d, shift + j - i)
    return sp.expand(M.det())


def cD(d, n, k):
    """cD_{n,k}(p) of eq:candD, built on the coefficient list d."""
    M = sp.zeros(n, n)
    for i in range(n):
        for j in range(n):
            m = k + j - i
            if m < 0:
                M[i, j] = sp.Integer(0)
            elif m == 0:
                M[i, j] = sp.Integer(1)
            else:
                M[i, j] = p * dget(d, m)
    return sp.expand(M.det())


def stair(d, n, k):
    """P_{n,k} of eq:Pnk, or the zero polynomial when the pencil vanishes."""
    c = cD(d, n, k)
    if c == 0:
        return sp.Integer(0)
    q = sp.cancel(c / p**k)
    assert sp.expand(q * p**k - c) == 0, "division by p^k was not exact"
    return sp.expand(q)


# ---------------------------------------------------------------------------
# The moment route of eq:moments and eq:dhat-mu.
# ---------------------------------------------------------------------------
def hseries(d, N=NMAX):
    """h(t) = 1 - D(-t) = sum_{n>=1} (-1)^{n+1} d_n t^n."""
    return [sp.Integer(0)] + [(-1) ** (n + 1) * d[n] for n in range(1, N + 1)]


def pdiv(a, b, N):
    """Power-series quotient a/b with b[0] != 0."""
    assert b[0] != 0
    out = [sp.Integer(0)] * (N + 1)
    for i in range(N + 1):
        s = a[i] if i < len(a) else sp.Integer(0)
        for j in range(1, i + 1):
            s -= b[j] * out[i - j]
        out[i] = sp.together(s / b[0])
    return out


def moments(d, L):
    """m_ell = [t^ell] (t/h(t))^ell for 1 <= ell <= L, by eq:moments."""
    h = hseries(d, NMAX)
    g = pdiv([sp.Integer(1)] + [sp.Integer(0)] * NMAX, h[1:] + [sp.Integer(0)], NMAX)
    out = {}
    acc = [sp.Integer(1)] + [sp.Integer(0)] * NMAX
    for ell in range(1, L + 1):
        acc = conv(acc, g, NMAX)
        out[ell] = sp.nsimplify(acc[ell])
    return out


def dhat_from_moments(d, R):
    """dhat_1..dhat_R by eq:dhat-mu, from the moments of mu_f alone."""
    m = moments(d, R + 1)
    out = {0: sp.Integer(1)}
    for r in range(1, R + 1):
        arg = -r * sum(sp.Rational(1, ell) * m[ell] * w**ell for ell in range(1, r + 1))
        ser = sp.series(sp.exp(arg), w, 0, r).removeO()
        coeff = sp.expand(ser).coeff(w, r - 1)
        out[r] = sp.nsimplify(sp.Rational((-1) ** (r + 1), r) * coeff)
    return out


def Pi_mu(dhat, n, k):
    """Pi^mu_{n,k} of eq:Pi-mu, built on the reconstructed coefficients."""
    dl = [dhat[i] for i in range(max(dhat) + 1)]
    return stair(dl, n, k)


# ---------------------------------------------------------------------------
# The symbol table.  Every entry is (gamma, alphas, betas) of eq:SE-symbol.
# ---------------------------------------------------------------------------
SYMBOLS = {
    "1/(1-2z)":                      (0, [], [2]),
    "1/((1-z)(1-2z))":               (0, [], [1, 2]),
    "1/((1-z)(1-2z)(1-3z))":         (0, [], [1, 2, 3]),
    "1/((1-z)(1-2z)(1-3z)(1-5z))":   (0, [], [1, 2, 3, 5]),
    "1/(1-z)^3":                     (0, [], [1, 1, 1]),
    "(1+z)^3":                       (0, [1, 1, 1], []),
    "(1+z)^4":                       (0, [1, 1, 1, 1], []),
    "(1+z)(1+5z)":                   (0, [1, 5], []),
    "1+z":                           (0, [1], []),
    "(1+z)/(1-z)":                   (0, [1], [1]),
    "(1+z)(1+2z)(1+3z)/(1-z)":       (0, [1, 2, 3], [1]),
    "(1+z)^3/(1-2z)":                (0, [1, 1, 1], [2]),
    "(1+z)^3/(1-z)^3":               (0, [1, 1, 1], [1, 1, 1]),
    "(1+z)^5/(1-z)^2":               (0, [1] * 5, [1, 1]),
    "(1+7z)(1+z)^2/((1-z)(1-9z))":   (0, [7, 1, 1], [1, 9]),
    "(1+z/3)(1+2z)^2/(1-z/5)^4":     (0, [sp.Rational(1, 3), 2, 2], [sp.Rational(1, 5)] * 4),
    "e^z/(1-z)":                     (1, [], [1]),
    "e^z":                           (1, [], []),
    "e^{z/2}(1+3z)/(1-z)^2":         (sp.Rational(1, 2), [3], [1, 1]),
    "e^z(1+z)^3":                    (1, [1, 1, 1], []),
}

FAILURES = []


def check(cond, label):
    print(f"  [{'ok' if cond else 'FAIL'}] {label}")
    if not cond:
        FAILURES.append(label)
    return bool(cond)


def rmult(pol):
    """Root multiplicities of a rational polynomial, as a sorted list of pairs."""
    _, facs = sp.factor_list(pol, p)
    out = []
    for f, e in facs:
        fp = sp.Poly(f, p)
        if fp.degree() == 0:
            continue
        for r in sp.roots(fp, multiple=True):
            out.append((sp.nsimplify(r), e))
    return sorted(out, key=str)


# ===========================================================================
print("=" * 74)
print("W1  dhat_r(mu_f) = d_r / d_1^r, by eq:moments and eq:dhat-mu")
print("=" * 74)
W1_CASES = ["1/((1-z)(1-2z))", "(1+z)^3/(1-z)^3", "(1+z)(1+2z)(1+3z)/(1-z)",
            "e^z/(1-z)", "e^{z/2}(1+3z)/(1-z)^2", "1+z"]
RHAT = 8
for name in W1_CASES:
    d = dcoeffs(*SYMBOLS[name])
    dh = dhat_from_moments(d, RHAT)
    d1 = d[1]
    ok = all(sp.simplify(dh[r] - d[r] / d1**r) == 0 for r in range(1, RHAT + 1))
    check(ok, f"{name}: dhat_r == d_r/d_1^r for r <= {RHAT}  (d_1 = {d1})")

# ===========================================================================
print()
print("=" * 74)
print("W2  Pi^mu_{n,k}(p) = d_1^{-kn} P_{n,k}(p), the constant nonzero and free of p")
print("=" * 74)
W2_CASES = [("1/((1-z)(1-2z))", 4, 1), ("1/((1-z)(1-2z))", 5, 2),
            ("(1+z)^3/(1-z)^3", 5, 3), ("(1+z)(1+2z)(1+3z)/(1-z)", 5, 3),
            ("e^z/(1-z)", 4, 1), ("1/((1-z)(1-2z)(1-3z))", 5, 1)]
for name, n, k in W2_CASES:
    d = dcoeffs(*SYMBOLS[name])
    dh = dhat_from_moments(d, n + k + 1)
    P = stair(d, n, k)
    Pi = Pi_mu(dh, n, k)
    const = d[1] ** (-k * n)
    ok = sp.expand(Pi - const * P) == 0 and const != 0 and sp.diff(const, p) == 0
    check(ok, f"{name} at (n,k)=({n},{k}): Pi^mu == d_1^(-kn) P_(n,k), d_1^(-kn) = {const}")

# ===========================================================================
print()
print("=" * 74)
print("W3  Delta_{n,k} = cD_{n,k}(1), and Delta_{k,n}(D) = Delta_{n,k}(D^vee)")
print("=" * 74)
for name in ["1/((1-z)(1-2z))", "(1+z)^3/(1-z)^3", "(1+z)^3/(1-2z)",
             "e^{z/2}(1+3z)/(1-z)^2"]:
    g, al, be = SYMBOLS[name]
    d = dcoeffs(g, al, be)
    dv = dcoeffs(*reflect(g, al, be))
    ok_eval = all(sp.expand(cD(d, n, k).subs(p, 1) - Delta(d, n, k)) == 0
                  for n in range(2, 7) for k in range(1, n))
    ok_dual = all(sp.expand(Delta(d, k, n) - Delta(dv, n, k)) == 0
                  for n in range(2, 7) for k in range(1, n))
    check(ok_eval, f"{name}: Delta_(n,k) == cD_(n,k)(1) for 1 <= k < n <= 6")
    check(ok_dual, f"{name}: Delta_(k,n)(D) == Delta_(n,k)(D^vee) for 1 <= k < n <= 6")

# ===========================================================================
print()
print("=" * 74)
print(f"W4/W5/W6  sweep: {len(SYMBOLS)} symbols, 1 <= k <= {KTOP}, k < n <= {NTOP}")
print("=" * 74)
witnesses, surv_but_zero, even_bad, even_degfail = [], [], [], []
odd_bad, odd_total, surviving_odd = [], 0, 0
for name, spec in SYMBOLS.items():
    d = dcoeffs(*spec)
    for k in range(1, KTOP + 1):
        for n in range(k + 1, NTOP + 1):
            if n + k + 1 > NMAX:
                continue
            surv = (Delta(d, n, k) > 0) and (Delta(d, k, n) > 0)
            P = stair(d, n, k)
            if P == 0:
                if surv:
                    surv_but_zero.append((name, n, k))
                continue
            pol = sp.Poly(P, p)
            deg = pol.degree()
            rr = sp.real_roots(pol)
            allreal = len(rr) == deg
            in01 = allreal and all((r >= 0) == True and (r <= 1) == True for r in rr)
            if k % 2 == 1:
                odd_total += 1
                if surv:
                    surviving_odd += 1
                good = (deg == n - k) and allreal and in01
                if not good:
                    odd_bad.append((name, n, k, surv, deg, allreal, in01))
                elif not surv:
                    witnesses.append((name, n, k))
            else:
                nonstructural_in01 = [r for r in rr if r != 0 and r != 1
                                      and (r >= 0) == True and (r <= 1) == True]
                if nonstructural_in01:
                    even_bad.append((name, n, k, nonstructural_in01))
                if deg != n - k:
                    even_degfail.append((name, n, k, deg, n - k))

print(f"  odd-k pairs with a nonvanishing pencil: {odd_total}"
      f"   (of which surviving: {surviving_odd})")
check(not odd_bad,
      "W4a odd k, pencil nonzero: deg P_(n,k) = n-k, all zeros real, all in [0,1], "
      f"no exception ({len(odd_bad)} found)")
for r in odd_bad:
    print("        exception:", r)

check(len(witnesses) >= 20,
      f"W4b non-vacuity: {len(witnesses)} odd-k pairs where survival FAILS at degree n "
      "and the pencil does not vanish")
by_symbol = {}
for name, n, k in witnesses:
    by_symbol.setdefault(name, []).append((n, k))
for name in sorted(by_symbol):
    print(f"        {name}: {by_symbol[name]}")

# The witness cor:functor-limit's rational branch actually needs: rational symbol,
# odd k >= 3 with k < R, so cor:atomic-compactification applies, yet survival fails.
NEED = ("1/((1-z)(1-2z)(1-3z)(1-5z))", 3)      # a=0, b=R=4, k=3 < R
have = [(n, k) for (nm, n, k) in witnesses if nm == NEED[0] and k == NEED[1]]
check(bool(have),
      f"W4c the branch cor:functor-limit consumes: {NEED[0]}, odd k=3 < R=4, "
      f"survival fails at n in {[n for n, _ in have]}")

check(not surv_but_zero,
      f"W5 survival implies a nonvanishing pencil across the sweep, so the pencil "
      f"condition is strictly weaker ({len(surv_but_zero)} counterexamples)")

check(not even_bad,
      f"W6a even k: every zero of a nonvanishing pencil in [0,1] is structural "
      f"({len(even_bad)} nonstructural exceptions)")
for r in even_bad:
    print("        exception:", r)
check(bool(even_degfail),
      f"W6b even k: the count deg P_(n,k) = n-k genuinely fails somewhere "
      f"({len(even_degfail)} pairs), so the measure clause must keep odd k")
for r in even_degfail[:6]:
    print(f"        {r[0]} at (n,k)=({r[1]},{r[2]}): deg = {r[3]}, n-k = {r[4]}")

# ===========================================================================
print()
print("=" * 74)
print("W4d witness detail: the two normalized zero measures agree at a witness")
print("=" * 74)
for name, n, k in [("1/((1-z)(1-2z)(1-3z)(1-5z))", 6, 3),
                   ("1/((1-z)(1-2z)(1-3z))", 5, 1),
                   ("(1+z)^3", 5, 3)]:
    d = dcoeffs(*SYMBOLS[name])
    dh = dhat_from_moments(d, n + k + 1)
    P = stair(d, n, k)
    Pi = Pi_mu(dh, n, k)
    Dnk, Dkn = Delta(d, n, k), Delta(d, k, n)
    surv = (Dnk > 0) and (Dkn > 0)
    mP, mPi = rmult(sp.Poly(P, p)), rmult(sp.Poly(Pi, p))
    tot = sum(e for _, e in mP)
    check(not surv, f"{name} at (n,k)=({n},{k}): survival FAILS "
                    f"(Delta_({n},{k})={Dnk}, Delta_({k},{n})={Dkn})")
    check(Pi != 0, f"{name} at (n,k)=({n},{k}): Pi^mu not identically zero")
    check(mP == mPi and tot == n - k,
          f"{name} at (n,k)=({n},{k}): zero multisets agree, total {tot} = n-k = {n-k}")
    print(f"        P_({n},{k}) = {sp.factor(P)}")
    print(f"        zeros = {[(sp.N(sp.re(r), 10), e) for r, e in mP]}")

# ===========================================================================
print()
print("=" * 74)
print("W7  prop:no-Markov's balanced terminal stratum a=b=k survives at every degree")
print("=" * 74)
for k in (3, 5):
    for label, spec in [(f"D1 = ((1+z)/(1-z))^{k}", (0, [1] * k, [1] * k)),
                        (f"D2 = (1+z)^{k}/((1-2z)(1-z)^{k-1})",
                         (0, [1] * k, [2] + [1] * (k - 1)))]:
        g, al, be = spec
        d = dcoeffs(g, al, be)
        # K_{A,C} and A_*, B_* of eq:terminal-resultant; A(t) = prod_i (1 - alpha_i t)
        A = lambda t: sp.prod([1 - sp.Rational(x) * t for x in al])
        K_AC = sp.prod([sp.Rational(bj) ** k * A(-1 / sp.Rational(bj)) for bj in be])
        A_star = sp.prod([sp.Rational(x) for x in al])
        B_star = sp.prod([sp.Rational(bj) for bj in be])
        p_star = sp.Rational(B_star, A_star + B_star)
        rows, closed = [], []
        for n in range(k + 1, k + 6):
            if n + k + 1 > NMAX:
                continue
            Dnk, Dkn = Delta(d, n, k), Delta(d, k, n)
            rows.append((n, Dnk > 0 and Dkn > 0))
            closed.append(sp.simplify(Dnk - K_AC * A_star ** (n - k)) == 0)
            P = stair(d, n, k)
            assert sp.expand(P - sp.LC(sp.Poly(P, p)) * (p - p_star) ** (n - k)) == 0, \
                "eq:balanced-collapse should make every zero equal to p_*"
        check(all(s for _, s in rows),
              f"k=R={k}, {label}: rank k SURVIVES at n = {[n for n, _ in rows]}")
        check(all(closed),
              f"k=R={k}, {label}: Delta_(n,R) = K_AC * A_*^(n-R) = "
              f"{K_AC}*{A_star}^(n-{k}), and every zero of P_(n,R) is p_* = {p_star}")

# ===========================================================================
print()
print("=" * 74)
print("W8  the three scoped counterexamples of rem:beyond-survival, verbatim")
print("=" * 74)
# (1+z)^3, k=3: P_{5,3} = p^2, a double zero, survival failing.
d = dcoeffs(0, [1, 1, 1], [])
P = stair(d, 5, 3)
check(sp.expand(P - p**2) == 0, "D=(1+z)^3, k=3: P_(5,3) = p^2")
check(rmult(sp.Poly(P, p)) == [(sp.Integer(0), 2)], "  its zero is double")
# 1/(1-2z), k=1: P_{2,1} = 4(p-1) simple, although Delta_{2,1} = 0.
d = dcoeffs(0, [], [2])
P = stair(d, 2, 1)
check(sp.expand(P - 4 * (p - 1)) == 0, "D=1/(1-2z), k=1: P_(2,1) = 4(p-1)")
check(rmult(sp.Poly(P, p)) == [(sp.Integer(1), 1)], "  its zero is simple")
check(Delta(d, 2, 1) == 0, "  Delta_(2,1) = 0")
# (1+z)/(1-z), k=R=1 surviving at every degree: P_{3,1} = 2(2p-1)^2, a double zero.
d = dcoeffs(0, [1], [1])
P = stair(d, 3, 1)
check(sp.expand(P - 2 * (2 * p - 1) ** 2) == 0,
      "D=(1+z)/(1-z), k=R=1: P_(3,1) = 2(2p-1)^2")
check(rmult(sp.Poly(P, p)) == [(sp.Rational(1, 2), 2)], "  its zero is double")
check(all(Delta(d, n, 1) > 0 and Delta(d, 1, n) > 0 for n in range(2, 9)),
      "  rank 1 survives at every degree 2 <= n <= 8")

# ===========================================================================
print()
print("=" * 74)
print("W9  the exact domain the widening adds: rational, r < k <= R < n")
print("=" * 74)
# Criteria as printed in the companion classification:
#   thm:hook / eq:hook-criterion   Delta_{n,k} > 0  <=>  gamma>0 or k<=a or n<=b
#   cor:joint-minors               Delta_{n,k},Delta_{k,n} > 0
#                                    <=> gamma>0 or max(n,k)<=R or min(n,k)<=r
#   thm:rational-orders / eq:rational-cutoff
#                                  cD_{n,k} == 0  <=>  k>R and n>b
# With n > k these give survival <=> nonrational or n<=R or k<=r, and a
# nonvanishing pencil <=> nonrational or k<=R, so the pairs the widening adds
# are exactly the rational ones with r < k <= R < n.
bad_hook, bad_joint, bad_cutoff, bad_domain = [], [], [], []
n_added, n_nonrat_in_range = 0, 0
for name, spec in SYMBOLS.items():
    g, al, be = spec
    d = dcoeffs(*spec)
    a, b = len(al), len(be)
    R, r = max(a, b), min(a, b)
    rational = (g == 0)
    for k in range(1, KTOP + 1):
        for n in range(k + 1, NTOP + 1):
            if n + k + 1 > NMAX:
                continue
            Dnk, Dkn = Delta(d, n, k), Delta(d, k, n)
            surv = (Dnk > 0) and (Dkn > 0)
            nonzero = stair(d, n, k) != 0
            if (Dnk > 0) != (not rational or k <= a or n <= b):
                bad_hook.append((name, n, k))
            if surv != (not rational or max(n, k) <= R or min(n, k) <= r):
                bad_joint.append((name, n, k))
            if nonzero != (not rational or k <= R):
                bad_cutoff.append((name, n, k))
            in_range = rational and (r < k <= R < n)
            if (nonzero and not surv) != in_range:
                bad_domain.append((name, n, k, nonzero, surv, in_range))
            if in_range:
                n_added += 1
            if (not rational) and (r < k <= R < n):
                n_nonrat_in_range += 1

check(not bad_hook, f"W9a eq:hook-criterion holds pairwise ({len(bad_hook)} exceptions)")
check(not bad_joint, f"W9b cor:joint-minors == survival at degree n, i.e. "
                     f"nonrational or n<=R or k<=r ({len(bad_joint)} exceptions)")
check(not bad_cutoff, f"W9c eq:rational-cutoff: pencil nonzero <=> nonrational or k<=R "
                      f"({len(bad_cutoff)} exceptions)")
check(not bad_domain,
      "W9d the pairs with a nonvanishing pencil and NO survival are exactly the "
      f"rational ones with r < k <= R < n ({len(bad_domain)} exceptions, {n_added} pairs)")
for rec in bad_domain[:8]:
    print("        exception:", rec)
check(n_nonrat_in_range > 0,
      f"W9e the rationality guard is load-bearing: {n_nonrat_in_range} NONrational pairs "
      "satisfy r < k <= R < n and survive anyway")
# The added domain is empty for a balanced symbol, since a = b forces r = R.
bal = [nm for nm, (g, al, be) in SYMBOLS.items() if len(al) == len(be)]
check(all(not (min(len(SYMBOLS[nm][1]), len(SYMBOLS[nm][2]))
               < k <= max(len(SYMBOLS[nm][1]), len(SYMBOLS[nm][2])))
          for nm in bal for k in range(1, KTOP + 1)),
      f"W9f no balanced symbol contributes a pair (checked {len(bal)}: r = R)")
# Every added pair splits into k < R, covered by the reduced Sturm count, and
# k = R with n > R >= b, covered by the terminal factorization.
split = all(k < R or (k == R and n > max(len(SYMBOLS[nm][1]), len(SYMBOLS[nm][2]))
                      >= len(SYMBOLS[nm][2]))
            for nm, (g, al, be) in SYMBOLS.items() if g == 0
            for R in [max(len(al), len(be))]
            for k in range(1, KTOP + 1) for n in range(k + 1, NTOP + 1)
            if min(len(al), len(be)) < k <= R < n)
check(split, "W9g every added pair has k < R or (k = R and n >= b), so the reduced "
             "Sturm count and the terminal factorization exhaust the domain")

# ===========================================================================
print()
print("=" * 74)
if FAILURES:
    print(f"FAILURES ({len(FAILURES)}):")
    for f in FAILURES:
        print("   ", f)
    raise AssertionError(f"{len(FAILURES)} check(s) failed")
print("ALL CHECKS PASSED")
print("=" * 74)
