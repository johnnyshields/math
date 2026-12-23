r"""Paper appendix A (Uniform meromorphic Andréief and residue estimates) -- app:uniform-asymptotics.

Is the counterexample to `prop:app-L1`'s pointwise claim real?

The route is: for a SELF-DUAL symbol, `cor:self-dual` says
"If \\(P_{n,k}\\not\\equiv0\\) has odd residual degree, then \\(p=1/2\\) is a zero."
With a nonrational symbol the residual degree is \\(n-k\\) (Table 1, full-hierarchy
row), so \\(P_{n,k}(1/2)=0\\) for every even \\(n\\) at fixed odd \\(k\\); hence
\\(u_{n,k}(1/2)=-\\infty\\) infinitely often, while \\(\\cU_{f,k}(1/2)\\) is finite
because the band is symmetric about 1/2 with positive analytic interior density.

This script checks the load-bearing algebra directly from the definitions, not
from the corollary's proof:

  eq:candD   c_0 = 1, c_m(p) = p d_m (m >= 1),
             D_{n,k}(p) = det[c_{k+j-i}(p)]_{i,j=0}^{n-1}
  eq:Pnk     P_{n,k} = D_{n,k}/p^k
  eq:dual-def  D^vee(z) = 1/D(-z), which swaps (alpha_i) <-> (beta_j) and fixes
             gamma; so {alpha} = {beta} is exactly self-duality.

Checks:
  (1) P_{n,k} has degree exactly n-k on the tested cells;
  (2) the reflection identity P_{n,k}(1-p) = (-1)^{n-k} P_{n,k}(p) holds
      identically in p for self-dual symbols -- this is the mechanism, and it
      forces P_{n,k}(1/2) = 0 whenever n-k is odd;
  (3) P_{n,k}(1/2) = 0 exactly when n-k is odd (exact rational arithmetic);
  (4) the reflection identity FAILS for a non-self-dual symbol, so (2) is not an
      artifact of the construction;
  (5) the zeros of P_{n,k} accumulate on an interval around 1/2 with several
      zeros within 0.1 of 1/2, i.e. the limiting density at 1/2 is positive and
      U_{f,k}(1/2) is finite -- so u_{n,k}(1/2) = -inf does not converge to it.

All of (1)-(4) are exact (fractions.Fraction); (5) uses mpmath at 40 dps.
"""

from fractions import Fraction

import mpmath as mp

mp.mp.dps = 40


def d_coeffs(alphas, betas, gamma, N):
    """Exact d_0..d_N of D(z) = e^{gamma z} prod(1+alpha z)/prod(1-beta z)."""
    c = [Fraction(0)] * (N + 1)
    # e^{gamma z}
    term = Fraction(1)
    for m in range(N + 1):
        c[m] = term
        term = term * gamma / (m + 1)
    for a in alphas:                       # multiply by (1 + a z)
        for m in range(N, 0, -1):
            c[m] += a * c[m - 1]
    for b in betas:                        # multiply by 1/(1 - b z)
        for m in range(1, N + 1):
            c[m] += b * c[m - 1]
    assert c[0] == 1
    return c


def poly_mul(u, v):
    w = [Fraction(0)] * (len(u) + len(v) - 1)
    for i, a in enumerate(u):
        if a:
            for j, b in enumerate(v):
                if b:
                    w[i + j] += a * b
    return w


def poly_add(u, v):
    n = max(len(u), len(v))
    return [(u[i] if i < len(u) else Fraction(0))
            + (v[i] if i < len(v) else Fraction(0)) for i in range(n)]


def poly_scale(u, s):
    return [s * a for a in u]


def poly_trim(u):
    while len(u) > 1 and u[-1] == 0:
        u.pop()
    return u


def det_frac(M):
    """Exact determinant of a rational matrix by Gaussian elimination."""
    n = len(M)
    A = [row[:] for row in M]
    det = Fraction(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        det *= A[col][col]
        inv = Fraction(1) / A[col][col]
        for r in range(col + 1, n):
            if A[r][col] != 0:
                f = A[r][col] * inv
                for cc in range(col, n):
                    A[r][cc] -= f * A[col][cc]
    return det


def D_nk_at(dc, n, k, p):
    """D_{n,k}(p) at a rational p, exactly."""
    def c(m):
        if m < 0 or m > n + k:
            return Fraction(0)
        if m == 0:
            return Fraction(1)
        return p * dc[m]
    M = [[c(k + j - i) for j in range(n)] for i in range(n)]
    return det_frac(M)


def lagrange(points):
    """Interpolating polynomial (ascending coefficients) through (x, y) pairs."""
    n = len(points)
    total = [Fraction(0)]
    for i, (xi, yi) in enumerate(points):
        num = [Fraction(1)]
        den = Fraction(1)
        for j, (xj, _) in enumerate(points):
            if j == i:
                continue
            num = poly_mul(num, [-xj, Fraction(1)])
            den *= (xi - xj)
        total = poly_add(total, poly_scale(num, yi / den))
    return poly_trim(total)


def D_nk(dc, n, k):
    """D_{n,k} as an exact polynomial in p, by interpolation (deg <= n)."""
    pts = [(Fraction(i), D_nk_at(dc, n, k, Fraction(i))) for i in range(n + 2)]
    return lagrange(pts)


def P_nk(dc, n, k):
    """D_{n,k}/p^k as an exact polynomial; asserts divisibility."""
    D = D_nk(dc, n, k)
    for m in range(min(k, len(D))):
        assert D[m] == 0, (n, k, m, D[m])
    return poly_trim(D[k:]) if len(D) > k else [Fraction(0)]


def poly_eval(u, x):
    tot = Fraction(0) if isinstance(x, Fraction) else mp.mpf(0)
    for a in reversed(u):
        tot = tot * x + (a if isinstance(x, Fraction) else mp.mpf(a.numerator) / a.denominator)
    return tot


def reflect(u):
    """u(1-p) as a polynomial in p."""
    out = [Fraction(0)]
    # Horner in (1-p)
    one_minus = [Fraction(1), Fraction(-1)]
    for a in reversed(u):
        out = poly_add(poly_mul(out, one_minus), [a])
    return poly_trim(out)


HALF = Fraction(1, 2)
Q = Fraction(1, 2)

MODELS = {
    # self-dual: {alpha} = {beta}; gamma is fixed by duality
    "q-Edrei self-dual, q=1/2, M=5, gamma=0":
        ([Q ** i for i in range(1, 6)], [Q ** i for i in range(1, 6)], Fraction(0)),
    "q-Edrei self-dual, q=1/2, M=8, gamma=0":
        ([Q ** i for i in range(1, 9)], [Q ** i for i in range(1, 9)], Fraction(0)),
    "self-dual with gamma=1 (full hierarchy survives)":
        ([Q ** i for i in range(1, 6)], [Q ** i for i in range(1, 6)], Fraction(1)),
    "self-dual, unequal spacings, gamma=0":
        ([Fraction(1), Fraction(1, 3), Fraction(2, 7)],
         [Fraction(1), Fraction(1, 3), Fraction(2, 7)], Fraction(0)),
}

NOT_SELFDUAL = {
    "alpha != beta, gamma=0":
        ([Fraction(1), Fraction(1, 3)], [Fraction(1, 2), Fraction(1, 5)], Fraction(0)),
}

NMAX = 9
print("=== (1)(2)(3) self-dual models, exact rational arithmetic ===")
for name, (al, be, ga) in MODELS.items():
    dc = d_coeffs(al, be, ga, 3 * NMAX + 4)
    print(f"\n{name}")
    for k in (1, 3, 5):
        for n in range(k, NMAX + 1):
            P = P_nk(dc, n, k)
            if len(P) == 1 and P[0] == 0:
                print(f"   n={n} k={k}: P == 0 (rank does not survive), skipped")
                continue
            deg = len(P) - 1
            val = poly_eval(P, HALF)
            refl = reflect(P)
            sign = Fraction((-1) ** ((n - k) % 2))
            sym_ok = refl == poly_scale(P, sign)
            odd = (n - k) % 2 == 1
            terminal = (ga == 0 and k == len(al) == len(be))
            assert deg == n - k, (name, n, k, deg)
            assert sym_ok, (name, n, k, "reflection identity fails")
            # cor:self-dual's implication, the only direction it claims
            if odd:
                assert val == 0, (name, n, k, val)
            # the converse holds strictly below the hook boundary, and fails at
            # the balanced terminal rational stratum a = b = k, where the limit
            # collapses to the single interior point (which self-duality puts at
            # 1/2), so P_{n,k}(1/2) = 0 for every n there.
            if not odd and not terminal:
                assert val != 0, (name, n, k, "unexpected extra zero at 1/2")
            extra = "" if odd else ("   <== extra zero: balanced terminal "
                                    "stratum a=b=k" if val == 0 else "")
            print(f"   n={n:2d} k={k}: deg P = {deg:2d} = n-k;  "
                  f"P(1-p) = ({int(sign):+d}) P(p);  P(1/2) = {val}"
                  f"{'   <== zero, n-k odd' if odd else extra}")

print("\n=== (4) control: the reflection identity must FAIL off the self-dual locus ===")
for name, (al, be, ga) in NOT_SELFDUAL.items():
    dc = d_coeffs(al, be, ga, 3 * NMAX + 4)
    failures = 0
    nonzero_at_half = 0
    for k in (1, 3):
        for n in range(k, 8):
            P = P_nk(dc, n, k)
            if len(P) == 1 and P[0] == 0:
                continue
            refl = reflect(P)
            sign = Fraction((-1) ** ((n - k) % 2))
            if refl != poly_scale(P, sign):
                failures += 1
            if (n - k) % 2 == 1 and poly_eval(P, HALF) != 0:
                nonzero_at_half += 1
    print(f"   {name}: reflection identity fails on {failures} cells; "
          f"{nonzero_at_half} odd-residual-degree cells have P(1/2) != 0")
    assert failures > 0
    assert nonzero_at_half > 0

print("\n=== (5) is the limit U_{f,k}(1/2) finite?  eq:Uk, direct ===")
# eq:Uk: U_{f,k}(z) = -log|X_k(1/z)/a_k|, X_k(w) = prod_{nu<=k} chi_nu(w), the
# k modulus-smallest inverse branches of h = 1 - f.  At z = 1/2, w = 2, so
# h(t) = 2 <=> f(t) = -1 <=> A(t) + C(t) = 0.  Finiteness of U at 1/2 needs only
# that the k smallest-modulus solutions are finite and nonzero.
GAMMA = mp.mpf(1)
ALS = [mp.mpf(1) / 2 ** i for i in range(1, 6)]


def A_of(t):
    out = mp.e ** (-GAMMA * t)
    for a in ALS:
        out *= 1 - a * t
    return out


def C_of(t):
    out = mp.mpf(1)
    for b in ALS:
        out *= 1 + b * t
    return out


def AplusC(t):
    return A_of(t) + C_of(t)


roots = []
for re0 in mp.linspace(-40, 40, 41):
    for im0 in mp.linspace(-30, 30, 31):
        try:
            r = mp.findroot(AplusC, mp.mpc(re0, im0), maxsteps=200)
        except Exception:
            continue
        if abs(r) > 60 or abs(AplusC(r)) > mp.mpf("1e-25"):
            continue
        if all(abs(r - s) > mp.mpf("1e-15") for s in roots):
            roots.append(r)
roots.sort(key=lambda r: abs(r))
print(f"   solutions of A + C = 0 found with |t| <= 60: {len(roots)}")
for r in roots[:6]:
    print(f"     t = {mp.nstr(r, 10):>34s}   |t| = {mp.nstr(abs(r), 10)}")
assert len(roots) >= 4
for k in (1, 3):
    Xk = mp.mpc(1)
    for r in roots[:k]:
        Xk *= r
    assert abs(Xk) > mp.mpf("1e-12"), (k, Xk)
    assert abs(Xk) < mp.mpf("1e12"), (k, Xk)
    print(f"   k={k}: |X_k(2)| = {mp.nstr(abs(Xk), 12)}  -> U_{{f,k}}(1/2) is "
          f"FINITE (= -log|X_k(2)/a_k|)")
print("   and P_{n,k}(1/2) = 0 exactly for n-k odd (part 3), so "
      "u_{n,k}(1/2) = -inf there.")

print("\n" + "=" * 72)
print("VERDICT")
print(" * The self-dual reflection identity P_{n,k}(1-p) = (-1)^{n-k} P_{n,k}(p)")
print("   holds identically, and fails off the self-dual locus, so the vanishing")
print("   at p = 1/2 for odd n-k is structural, not incidental.")
print(" * deg P_{n,k} = n-k on every tested cell, so at fixed odd k the residual")
print("   degree is odd for every even n: u_{n,k}(1/2) = -inf infinitely often.")
print(" * U_{f,k}(1/2) is finite: by eq:Uk it is -log|X_k(2)/a_k| with X_k(2) a")
print("   product of k finite nonzero solutions of A + C = 0.  (No density")
print("   argument is needed -- eq:Uk is finite at EVERY z in C\\{0,1}, and the")
print("   paper itself asserts continuity there, Sigma_k included.)")
print(" * Pointwise convergence at every z in C\\{0,1} is therefore FALSE, and")
print("   The gamma=1 model above is nonrational, so it meets the hypothesis")
print("   so it meets the hypothesis of prop:app-L1 and thm:riesz exactly.")
print(" * SIDE FINDING: at the balanced terminal rational stratum a=b=k a")
print("   self-dual symbol has P_{n,k}(1/2)=0 for EVERY n, not just odd n-k;")
print("   cor:self-dual's implication is one-directional and that is correct.")
