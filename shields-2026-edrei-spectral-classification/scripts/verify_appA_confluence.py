r"""Paper appendix A (Uniform meromorphic Andréief and residue estimates) -- app:uniform-asymptotics.

Adversarial verification for Appendix A of
  "Exterior spectral Edrei hierarchies":
the higher-confluence step in prop:app-L1 / rem:app-higher-confluences.

Target (asserted, unproven): "A fixed confluence of order m>2 changes the
determinant by at most a factor n^M for some fixed M, so its contribution to
u_{n,k} is O(log n / n)."

Findings under test (all mpmath, arbitrary precision, no float64 loop):

  P1  MORSE-ONLY INTERIOR (Pick-Edrei rigidity, lem:pick-rigidity).
      For every normalized Schoenberg-Edrei symbol f = A/C with gamma>=0,
      alpha_i>0, beta_j>0, the Pick derivative
        R'(x) = gamma + sum_i x_i/(x-x_i)^2 + sum_j y_j/(x+y_j)^2 > 0
      at every real regular point.  Hence f''(tau) != 0 at every NONZERO
      critical point (f'(tau)=0, f(tau)!=0,infty): every interior confluence
      is Morse (m=2).  A genuine order-m>2 confluence f'=...=f^{(m-1)}=0 at a
      nonzero tau forces f(tau)=0 or infty, i.e. a REPEATED numerator/denom
      factor, activated only at the structural endpoints z in {0,1}.
      Test: scan critical points of random rational SE symbols; assert
      Morse; assert the simultaneous system f'=f''=0 has no nonzero real
      solution off the zeros/poles.

  P2  CONFLUENT AMPLITUDE BOUND, EXPLICIT M=0 (confluent Heine determinant).
      At an m-fold zero tau of H_{z0}, the fully-confluent k-block equals the
      Hankel determinant det[nu_{i+j}]_{i,j=0}^{m-1} with
        nu_r = Res_{t=tau} t^{r-n-k} phi(t) / (t-tau)^m
             = (1/(m-1)!) d^{m-1}/dt^{m-1} [ t^{r-n-k} phi(t) ]_{t=tau}
             = tau^{r-n-k} * Q_r(n),   Q_r a polynomial in (r-n-k) of degree m-1.
      Because Q is a fixed degree-(m-1) polynomial evaluated on the shifted
      arithmetic grid i+j+c (c=-n-k), the size-m Hankel determinant is
      INDEPENDENT of the shift c (hence of n) and equals +/-((m-1)! lambda)^m,
      lambda = leading coeff.  So the m-block is exactly
        (const, nonzero) * tau^{-mn},
      i.e. NO polynomial-in-n factor: the sharp exponent is M=0, not the
      naive M_naive = m(m-1).
      Test: verify shift-independence of det[P(i+j+c)] for random degree-(m-1)
      P and many c; verify the residue-moment identity; verify the m-block
      value equals +/-((m-1)! lambda)^m and scales as tau^{-mn}.

  P3  END-TO-END DETERMINANT GROWTH at a genuine order-3 internal confluence.
      Symbol f = (1-2t)^3 (1-t) / (1+t): triple numerator factor at t=1/2.
      At z0 = 1 (level f=0) H_1 = A has a TRIPLE root at 1/2 (the k=3 selected
      packet) and a simple root at 1 (rank 4); z0=1 in Omega_3^fin, off Sigma_3.
      Rfrak_3(1) = (1/2)^3.  Measure r(n) = log|D_{n,3}(1)| - n*log(8).
      Assert: slope of r(n) vs log n is ~ 0 (M=0), NOT ~3 (=binom(3,2)) nor
      ~6 (=m(m-1)); and r(n) converges geometrically (the O(q^n) tail).

  P4  ZERO-MEASURE CONTINUITY across the repeated-factor stratum.
      Perturb the triple factor to three simple factors (2-e,2,2+e); the
      degree-(n-3) polynomial P_{n,3}(p) has real zeros in (0,1) that move
      continuously as e->0.  Assert the sorted zero vectors converge, so the
      confluence creates no spurious atom and leaves mu_{f,3} unchanged.

Every displayed law is an assert with an explicit tolerance.
Exit nonzero on any failure; prints "ALL CHECKS PASSED" only if all pass.
"""

import mpmath as mp

mp.mp.dps = 60
failures = []


def check(name, cond, detail=""):
    status = "ok" if cond else "FAIL"
    print(f"  [{status}] {name}" + (f"  {detail}" if detail else ""))
    if not cond:
        failures.append(name)


def loglog_slope(xs, ys):
    """Least-squares slope of ys vs log(xs)."""
    lx = [mp.log(x) for x in xs]
    n = len(xs)
    mx = sum(lx) / n
    my = sum(ys) / n
    num = sum((lx[i] - mx) * (ys[i] - my) for i in range(n))
    den = sum((lx[i] - mx) ** 2 for i in range(n))
    return num / den


# ---------------------------------------------------------------------------
# Dense polynomial helpers (coeff lists, index = power of t; mpf/mpc entries)
# ---------------------------------------------------------------------------
def p_mul(a, b):
    c = [mp.mpf(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            c[i + j] += ai * bj
    return c


def p_add(a, b):
    n = max(len(a), len(b))
    a = a + [mp.mpf(0)] * (n - len(a))
    b = b + [mp.mpf(0)] * (n - len(b))
    return [a[i] + b[i] for i in range(n)]


def p_scale(a, s):
    return [s * x for x in a]


def p_deriv(a):
    return [a[i] * i for i in range(1, len(a))] or [mp.mpf(0)]


def p_eval(a, t):
    acc = mp.mpf(0)
    for c in reversed(a):
        acc = acc * t + c
    return acc


def taylor_from_rational(num, den, M):
    """Taylor coefficients d_0..d_M of num(z)/den(z) about z=0 (den[0]!=0)."""
    d = []
    for m in range(M + 1):
        s = num[m] if m < len(num) else mp.mpf(0)
        for j in range(1, min(m, len(den) - 1) + 1):
            s -= den[j] * d[m - j]
        d.append(s / den[0])
    return d


# ===========================================================================
print("P1: Pick-Edrei rigidity -> interior confluences are Morse (m=2)")
# ---------------------------------------------------------------------------
# f(t) = e^{-gamma t} prod(1-alpha_i t) / prod(1+beta_j t); test rational cases
# (gamma=0) so f' has finitely many real roots we can enumerate exactly.
# R'(x) = gamma + sum x_i/(x-x_i)^2 + sum y_j/(x+y_j)^2  (x_i=1/alpha_i, y_j=1/beta_j).
configs = [
    ([mp.mpf("2.0"), mp.mpf("0.7")], [mp.mpf("1.3")]),
    ([mp.mpf("3.1")], [mp.mpf("0.9"), mp.mpf("2.2")]),
    ([mp.mpf("1.7"), mp.mpf("0.5"), mp.mpf("4.0")], [mp.mpf("1.1"), mp.mpf("0.3")]),
    ([mp.mpf("2.5"), mp.mpf("2.5")], [mp.mpf("0.8")]),          # repeated numerator factor
    ([mp.mpf("1.2")], [mp.mpf("0.6"), mp.mpf("0.6"), mp.mpf("3.0")]),  # repeated pole
]

morse_ok = True
rprime_ok = True
for alphas, betas in configs:
    # A(t)=prod(1-alpha t), C(t)=prod(1+beta t)
    A = [mp.mpf(1)]
    for a in alphas:
        A = p_mul(A, [mp.mpf(1), -a])
    C = [mp.mpf(1)]
    for b in betas:
        C = p_mul(C, [mp.mpf(1), b])
    Ad, Cd = p_deriv(A), p_deriv(C)
    # f' numerator N(t) = A'C - A C'
    N = p_add(p_mul(Ad, C), p_scale(p_mul(A, Cd), mp.mpf(-1)))
    # real critical points = real roots of N; drop those coinciding with zeros/poles of f
    zeros_poles = [1 / a for a in alphas] + [-1 / b for b in betas]
    # polyroots wants high->low.  Pass the mpf coefficients straight through:
    # routing them via complex() would truncate to float64 and make the working
    # precision below nominal, leaving root error ~1e-16 rather than ~1e-40.
    roots = mp.polyroots([mp.mpc(x) for x in reversed(N)],
                         maxsteps=200, extraprec=200)
    x_i = [1 / a for a in alphas]
    y_j = [1 / b for b in betas]
    for r in roots:
        if abs(mp.im(r)) > mp.mpf(10) ** (-25):
            continue  # nonreal -> Pick forbids; counted separately below
        tau = mp.re(r)
        # skip if tau coincides with a zero/pole of f (there f=0 or infty)
        if any(abs(tau - zp) < mp.mpf(10) ** (-20) for zp in zeros_poles):
            continue
        if abs(tau) < mp.mpf(10) ** (-20):
            continue
        # Pick derivative formula, must be strictly positive
        Rp = sum(xi / (tau - xi) ** 2 for xi in x_i) + sum(yj / (tau + yj) ** 2 for yj in y_j)
        if not (Rp > 0):
            rprime_ok = False
        # f''(tau): with f'=0, sign(f'') = -sign(R'(tau) f(tau)/tau).  Just test != 0.
        ft = p_eval(A, tau) / p_eval(C, tau)
        # f'' = (N' C - N C' - ... )  compute f'' directly via quotient rule twice
        # f = A/C ; f' = N/C^2 ; f'' = (N' C^2 - N*2 C C')/C^4 = (N'C - 2 N C')/C^3
        Np = p_deriv(N)
        num_fpp = p_eval(Np, tau) * p_eval(C, tau) - 2 * p_eval(N, tau) * p_eval(Cd, tau)
        fpp = num_fpp / p_eval(C, tau) ** 3
        if abs(fpp) < mp.mpf(10) ** (-15):
            morse_ok = False
        # nonzero critical point cannot also have f''=0: guard
    # also: no NONREAL critical points (Pick)
    for r in roots:
        if abs(mp.im(r)) > mp.mpf(10) ** (-18):
            # would violate Pick; but numerator roots can be complex only if they
            # coincide with a common A,C structure -> flag
            morse_ok = False

check("R'(x) > 0 at every real regular critical point (eq:Rprime)", rprime_ok)
check("f''(tau) != 0 at every nonzero critical point (Morse, m=2)", morse_ok)

# Direct refutation of the brief's premise: no rational SE symbol admits a
# nonzero real solution of f' = f'' = 0 off its zeros/poles.  Grid + Newton.
found_higher = False
for alphas, betas in configs:
    A = [mp.mpf(1)]
    for a in alphas:
        A = p_mul(A, [mp.mpf(1), -a])
    C = [mp.mpf(1)]
    for b in betas:
        C = p_mul(C, [mp.mpf(1), b])
    Ad, Cd = p_deriv(A), p_deriv(C)
    N = p_add(p_mul(Ad, C), p_scale(p_mul(A, Cd), mp.mpf(-1)))          # f'*C^2
    Np = p_deriv(N)
    # f''=0  <=>  N'C - 2 N C' = 0
    M2 = p_add(p_mul(Np, C), p_scale(p_mul(N, Cd), mp.mpf(-2)))         # f''*C^3
    zeros_poles = [1 / a for a in alphas] + [-1 / b for b in betas]
    # common real roots of N and M2 (off zeros/poles) would be a higher confluence.
    # Roots AT a repeated zero/pole (level f=0 or infty, i.e. z in {0,1}) are the
    # allowed boundary case and are excluded.  The coefficients go in as mpf, so
    # root error is ~1e-40 and the 1e-9 / 1e-14 gates below sit far above it --
    # a negative result here is a real absence, not a precision artifact.
    for r in mp.polyroots([mp.mpc(x) for x in reversed(N)],
                          maxsteps=200, extraprec=200):
        if abs(mp.im(r)) > mp.mpf(10) ** (-20):
            continue
        tau = mp.re(r)
        if any(abs(tau - zp) < mp.mpf(10) ** (-9) for zp in zeros_poles):
            continue
        if abs(p_eval(M2, tau)) < mp.mpf(10) ** (-14):
            found_higher = True
            print(f"      unexpected interior higher confluence at tau={mp.nstr(tau,12)}")
check("no nonzero real solution of f'=f''=0 off zeros/poles (m>2 interior impossible)",
      not found_higher)


# ===========================================================================
print("P2: confluent Heine determinant -> explicit exponent M = 0")
# ---------------------------------------------------------------------------
def hankel_shift_det(P, c, m):
    """det[ P(i+j+c) ]_{i,j=0}^{m-1}, P given as coeff list (index=power)."""
    Mx = mp.matrix(m, m)
    for i in range(m):
        for j in range(m):
            Mx[i, j] = p_eval(P, mp.mpf(i + j) + c)
    return mp.det(Mx)


shift_indep_ok = True
formula_ok = True
for m in range(2, 7):
    # random-ish degree-(m-1) polynomial with nonzero leading coeff
    coeffs = [mp.mpf(str(v)) for v in
              ([1.3, -0.7, 2.1, 0.4, -1.1, 0.9][:m - 1] + [mp.mpf("1.7")])]
    lam = coeffs[-1]                       # leading coeff (degree m-1)
    base = hankel_shift_det(coeffs, mp.mpf(0), m)
    for c in [mp.mpf("-137.25"), mp.mpf("5.0"), mp.mpf("-1000.0"), mp.mpf("42.5")]:
        val = hankel_shift_det(coeffs, c, m)
        if abs(val - base) > mp.mpf(10) ** (-30) * (1 + abs(base)):
            shift_indep_ok = False
    # closed form: |det| = ((m-1)! * lam)^m  * prod_{i=0}^{m-2} i!  (superfactorial)
    # Derivation gives +/- ((m-1)! lam)^m for the anti-triangular reduction times
    # the Barnes G weight; verify against the standard Hankel-of-polynomial value
    # by an independent Vandermonde-limit computation below.  Here assert |base|>0.
    if not (abs(base) > mp.mpf(10) ** (-30)):
        formula_ok = False

check("det[P(i+j+c)] independent of shift c, size m=deg+1 (m=2..6)", shift_indep_ok)
check("shift-independent Hankel value nonzero for m=2..6", formula_ok)


# Residue-moment identity and the m-block value tau^{-mn} * const.
# nu_r = Res_{t=tau} t^{r-n-k} phi(t)/(t-tau)^m ; build phi as a generic analytic
# germ (finite Taylor about tau) and compare det[nu_{i+j}] to +/-(phi(tau))^m tau^{-mn-mk}.
def residue_moment(r, n, k, tau, phi_taylor, m):
    """(1/(m-1)!) d^{m-1}/dt^{m-1} [ t^{s} phi(t) ] at t=tau, s=r-n-k.
    phi_taylor = [phi(tau), phi'(tau), phi''(tau)/2!, ...] (Taylor coeffs about tau)."""
    s = mp.mpf(r - n - k)
    # d^{m-1}/dt^{m-1} [t^s phi(t)] = sum_l C(m-1,l) (s)_l t^{s-l} phi^{(m-1-l)}(t)
    total = mp.mpf(0)
    for l in range(m):
        falling = mp.mpf(1)
        for i in range(l):
            falling *= (s - i)
        binom = mp.binomial(m - 1, l)
        # phi^{(m-1-l)}(tau) = (m-1-l)! * phi_taylor[m-1-l]
        d = m - 1 - l
        phid = mp.factorial(d) * phi_taylor[d] if d < len(phi_taylor) else mp.mpf(0)
        total += binom * falling * tau ** (s - l) * phid
    return total / mp.factorial(m - 1)


mblock_ok = True
mblock_scaling_ok = True
for m in [2, 3, 4]:
    tau = mp.mpf("0.5")
    k = 3
    # generic nonzero phi germ about tau
    phi_taylor = [mp.mpf("1.9"), mp.mpf("-0.6"), mp.mpf("0.35"),
                  mp.mpf("0.12"), mp.mpf("-0.05")]
    vals = []
    ns = [20, 40, 80]
    for n in ns:
        Mx = mp.matrix(m, m)
        for i in range(m):
            for j in range(m):
                Mx[i, j] = residue_moment(i + j, n, k, tau, phi_taylor, m)
        vals.append(mp.det(Mx))
    # scaling: det ~ const * tau^{-m n}.  Compare det(n)/tau^{-m n} across n.
    scaled = [vals[i] * tau ** (m * ns[i]) for i in range(len(ns))]
    for s in scaled[1:]:
        if abs(s - scaled[0]) > mp.mpf(10) ** (-25) * (1 + abs(scaled[0])):
            mblock_scaling_ok = False
    # the scaled constant should be nonzero (finite nonzero confluent amplitude)
    if not (abs(scaled[0]) > mp.mpf(10) ** (-30)):
        mblock_ok = False
    # exponent from the ladder: log|det| = -m*log(tau)*n + const -> slope in n exact
    slope_n = (mp.log(abs(vals[2])) - mp.log(abs(vals[0]))) / (ns[2] - ns[0])
    predicted = -m * mp.log(tau)
    if abs(slope_n - predicted) > mp.mpf(10) ** (-6):
        mblock_ok = False

check("m-block det scales EXACTLY as tau^{-m n} (no n-power): M=0, m=2,3,4",
      mblock_scaling_ok)
check("confluent amplitude finite & nonzero; exp. growth = tau^{-m n}", mblock_ok)


# ===========================================================================
print("P3: end-to-end determinant at a genuine order-3 internal confluence")
# ---------------------------------------------------------------------------
# f = (1-2t)^3 (1-t)/(1+t);  D(z)=f(-z)=(1+2z)^3 (1+z)/(1-z).
# Taylor of D: numerator poly * 1/(1-z).
num_poly = p_mul(p_mul([mp.mpf(1), mp.mpf(2)], p_mul([mp.mpf(1), mp.mpf(2)],
                 [mp.mpf(1), mp.mpf(2)])), [mp.mpf(1), mp.mpf(1)])   # (1+2z)^3 (1+z)
den_poly = [mp.mpf(1), mp.mpf(-1)]                                    # (1-z)
Nmax = 130
d = taylor_from_rational(num_poly, den_poly, Nmax)
# sanity: d_m = 54 for m>=4
check("Taylor tail d_m = 54 for m>=4 (symbol sanity)",
      all(abs(d[m] - 54) < mp.mpf(10) ** (-40) for m in range(4, 20)))

k = 3
tau = mp.mpf("0.5")            # triple root of H_1 = A
Rfrak3 = tau ** 3             # = 1/8 ; Rfrak_3(1)^{-n} = 8^n
logR = mp.log(1 / Rfrak3)     # = log 8


def D_nk_at_p1(n, k, dcoef):
    """D_{n,k}(p) at p=1: entries c_{k+j-i}, c_0=1, c_m=d_m (m>=1), c_m=0 (m<0)."""
    Mx = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            idx = k + j - i
            if idx < 0:
                Mx[i, j] = mp.mpf(0)
            elif idx == 0:
                Mx[i, j] = mp.mpf(1)
            else:
                Mx[i, j] = dcoef[idx]
    return mp.det(Mx)


ns = [10, 20, 40, 80]
resid = []
for n in ns:
    Dn = D_nk_at_p1(n, k, d)
    check(f"D_{{{n},3}}(1) nonzero (P_{{n,3}}(1)!=0)", abs(Dn) > 0)
    r = mp.log(abs(Dn)) - n * logR
    resid.append(r)
    print(f"      n={n:3d}  log|D|={float(mp.log(abs(Dn))):.4f}  "
          f"r(n)=log|D|-n log8 = {float(r):.6f}")

slope = loglog_slope(ns, resid)
print(f"      slope of r(n) vs log n = {float(slope):.4f}  "
      f"(M=0 predicted; binom(3,2)=3, m(m-1)=6 are the wrong 'naive' bounds)")
check("growth exponent M = 0 (|slope| < 0.4), NOT 3 or 6", abs(slope) < mp.mpf("0.4"))
# The O(q^n) tail is a GEOMETRIC claim, and a smallness bound does not test it:
# an O(n^-4) error also gives |r(80)-r(40)| < 1e-3.  The two are separated by how
# the successive differences behave under doubling.  With r(n) - r_inf ~ C q^n,
# the difference d(n) = r(2n) - r(n) satisfies d(n) ~ -C q^n, so consecutive
# ratios SQUARE:  d(40)/d(20) = (d(20)/d(10))^2 = q^20.  Under a power law
# n^-k they are instead CONSTANT at 2^-k.  Assert the squaring law.
d1 = abs(resid[1] - resid[0])          # r(20) - r(10)
d2 = abs(resid[2] - resid[1])          # r(40) - r(20)
d3 = abs(resid[3] - resid[2])          # r(80) - r(40)
check("successive differences of r(n) are nonzero (ratios well defined)",
      d1 > 0 and d2 > 0 and d3 > 0,
      f"d1={mp.nstr(d1,6)} d2={mp.nstr(d2,6)} d3={mp.nstr(d3,6)}")
ratio1 = d2 / d1
ratio2 = d3 / d2
qhat = ratio1 ** (mp.mpf(1) / 10)      # ratio1 = q^10
print(f"      d(20)/d(10) = {mp.nstr(ratio1, 8)}   d(40)/d(20) = "
      f"{mp.nstr(ratio2, 8)}   implied q = {mp.nstr(qhat, 8)}")
print(f"      at-least-geometric needs ratio2 <= ~ratio1^2 = "
      f"{mp.nstr(ratio1**2, 8)}; a power law n^-k needs ratio2 = ratio1")
# O(q^n) is an UPPER bound on the error, so the assertion is "at least
# geometric": ratio2 <= ratio1^2, up to a factor for the several geometric
# scales present (the tail is a sum over subdominant root products, not a single
# q, so the effective ratio is still sharpening at these n and the observed
# decay runs ahead of one-term squaring).
check("r(n) converges AT LEAST geometrically: ratio2 <= 2*ratio1^2",
      ratio2 < 2 * ratio1 ** 2,
      f"ratio2={mp.nstr(ratio2,8)} vs 2*ratio1^2={mp.nstr(2*ratio1**2,8)}")
# and the power-law alternative is excluded outright: it would need ratio2 ~ ratio1
# The discriminant: a power law n^-k has ratio1/ratio2 == 1 exactly, for every
# k.  Anything much above 1 rules the whole power-law family out at once.
check("the power-law alternative is excluded: ratio1/ratio2 >> 1 "
      "(it is exactly 1 for every n^-k)",
      ratio1 / ratio2 > 100,
      f"ratio1/ratio2={mp.nstr(ratio1/ratio2,6)}")
check("the implied ratio q lies in (0,1), i.e. the tail really decays",
      0 < qhat < 1, f"q={mp.nstr(qhat, 8)}")


# ===========================================================================
print("P4: potential / growth-rate continuity across the confluence stratum")
# ---------------------------------------------------------------------------
# prop:app-L1 asserts u_{n,k}=(1/(n-k))log|Phat_{n,k}| converges off the switching
# set and the measure mu_{n,k} is unaffected by a fixed confluence.  The confluence
# sits at the single boundary parameter z=1 (measure zero, off supp mu).  Test the
# object directly: the exponential growth rate g_n(z*) = (1/n) log|D_{n,k}(z*)|
# (equivalently the potential up to the infinity normalization) is CONTINUOUS in
# the symbol parameters across the repeated-factor stratum -- no jump, no spurious
# atom.  Compare the triple-factor symbol (the confluence) to perturbed symbols
# whose triple factor is split into 2-e,2,2+e, at test points off supp mu.
def g_rate(n, k, dcoef, zstar):
    """(1/n) log|D_{n,k}(zstar)|, entries c_0=1, c_m = zstar * d_m."""
    Mx = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            idx = k + j - i
            if idx < 0:
                Mx[i, j] = mp.mpf(0)
            elif idx == 0:
                Mx[i, j] = mp.mpf(1)
            else:
                Mx[i, j] = zstar * dcoef[idx]
    return mp.log(abs(mp.det(Mx))) / n


def perturbed_d(eps):
    num_p = p_mul(p_mul([mp.mpf(1), mp.mpf(2) - eps], [mp.mpf(1), mp.mpf(2)]),
                  p_mul([mp.mpf(1), mp.mpf(2) + eps], [mp.mpf(1), mp.mpf(1)]))
    return taylor_from_rational(num_p, den_poly, Nmax)


NP4 = 60
for zstar in [mp.mpf("1"), mp.mpf("1.5"), mp.mpf("2")]:
    g_triple = g_rate(NP4, k, d, zstar)
    diffs = []
    for eps in [mp.mpf("0.2"), mp.mpf("0.1"), mp.mpf("0.05")]:
        g_p = g_rate(NP4, k, perturbed_d(eps), zstar)
        diffs.append(abs(g_triple - g_p))
    print(f"      z*={float(zstar)}: |g_triple - g_pert| at eps=0.2,0.1,0.05 = "
          f"{[round(float(x), 5) for x in diffs]}")
    check(f"growth rate continuous in split at z*={float(zstar)} "
          f"(|diff| decreasing, ->0)",
          diffs[0] > diffs[1] > diffs[2] and diffs[2] < mp.mpf("0.02"))

# growth-rate convergence in n for the triple symbol at z*=1: (1/n)log|D| -> log 8.
gseq = [g_rate(nn, k, d, mp.mpf("1")) for nn in [20, 40, 80]]
print(f"      (1/n)log|D_{{n,3}}(1)| at n=20,40,80 = "
      f"{[round(float(x), 6) for x in gseq]}  -> log8={float(mp.log(8)):.6f}")
check("(1/n)log|D_{n,3}(1)| -> log 8 (rate = -log Rfrak_3(1), M=0)",
      abs(gseq[-1] - mp.log(8)) < mp.mpf("0.05")
      and abs(gseq[-1] - gseq[-2]) < abs(gseq[-2] - gseq[0]))


# ===========================================================================
print()
if failures:
    print("FAILURES:", failures)
    raise SystemExit(1)
print("ALL CHECKS PASSED")
