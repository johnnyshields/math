r"""Paper section 2, eq:candD / eq:Pnk / eq:pencil-matrix / eq:Qn -- the statements as
lean/EdreiRecon/DualJacobiTrudi.lean formalizes them.

The Lean development *proves* eq:candD, so what needs checking here is not the identity
but the **modeling**: that the Lean definitions encode this paper's conventions and not a
neighboring paper's.  Every object below is therefore rebuilt entrywise from the Lean
definition -- the guard, the index order, the sign in hSeries, the placement of c_0 = 1 --
and only then compared against the displayed formulas.  Nothing is transcribed.

The sign is the specific hazard.  A sibling formalization states the same identity for a
matrix with its rows reversed, which carries (-1)^{k(k-1)/2}; that factor belongs to the
row-reversed convention and NOT to eq:candD as printed here.  Check (4) settles it in both
directions: no sign for the paper's form, and the row-reversed factor refuted.

Checks:

  (1) hSeries.  f(t) = D(-t) of eq:fAC gives h = 1 - f with [t^0]h = 0 and
      [t^j]h = (-1)^{j+1} d_j -- the sign convention EdreiRecon.hSeries hardcodes.
      Also pencilDenom = 1 - p*h = 1 - p + p*f of eq:intro-pencil.
  (2) candCoeff / candMatrix.  c_0 = 1, c_m = p d_m, and the n x n matrix with the Lean
      guard `k + j < i -> 0` standing in for the paper's d_m = 0 for m < 0.
  (3) eq:pencil-matrix.  [c_{k+j-i}] = p T_{n,k} + (1-p) S_n^k, and the Lean's transposed
      pencilWindow is its transpose.  Shown load-bearing: d_0 = 1 is required here even
      though neither end of eq:candD reads d_0.
  (4) eq:candD.  det[c_{k+j-i}]_{n x n} = det[B_{n-i+j}]_{k x k}, no sign, at every
      (n, k) with n <= 6, 1 <= k <= n, on four symbol families.  The row-reversed
      (-1)^{k(k-1)/2} variant is refuted on the same data.
  (5) staircaseMinor_mul_sign.  The intermediate Jacobi step
      det[B_{n-i+j}] * (-1)^{kn} = det denomWindow.
  (6) eq:Pnk.  p^k | D_{n,k}, and the quotient is Reflection's normP = det[redB_{n-i+j}]
      with redB_m = [t^m](h F_p) -- so the port consumes staircase_eq_normP rather than
      reproving it.
  (7) Degrees.  deg_p D_{n,k} <= n and deg_p P_{n,k} <= n - k.
  (8) eq:Qn.  D_{n,1} = B_n, the coefficient eq:Qn normalizes.
  (9) The Core bridge.  toeplitzMinor(candCoeffZ, n, k) = toeplitzMinor(pencilCoeffZ, k, n):
      dual Jacobi-Trudi is the exchange of block size and Toeplitz shift.
 (10) d_0 = 1 is NOT needed for eq:candD itself: both forms are unchanged when d_0 is
      overwritten, which is what candMinor_eq_staircaseMinor' rests on.
"""
import sympy as sp

p = sp.symbols('p')
FAIL = []


def check(name, cond):
    if cond:
        print(f"  ok   {name}")
    else:
        print(f"  FAIL {name}")
        FAIL.append(name)


# ---------------------------------------------------------------- symbol families
# D(z) = e^{gamma z} prod_i (1 + alpha_i z) / prod_j (1 - beta_j z) = sum_n d_n z^n.
NMAX = 14


def symbol_coeffs(gamma, alphas, betas, N=NMAX):
    """d_0..d_N of eq:SE-symbol, exactly."""
    z = sp.symbols('z')
    D = sp.exp(gamma * z)
    for a in alphas:
        D *= (1 + a * z)
    for b in betas:
        D /= (1 - b * z)
    ser = sp.series(D, z, 0, N + 1).removeO()
    poly = sp.Poly(sp.expand(ser), z)
    return [sp.nsimplify(poly.coeff_monomial(z ** n)) for n in range(N + 1)]


# Each entry is (gamma, alphas, betas, R), R = max(a, b) the rational rank of the
# paragraph after eq:pencil-matrix, None for a nonrational symbol (gamma != 0).
FAMILIES = {
    "Cayley (1+z)/(1-z)": (0, [1], [1], 1),
    "two-sided (1+z)(1+2z)/(1-z/3)": (0, [1, 2], [sp.Rational(1, 3)], 2),
    "Plancherel-mixed e^{z/2}(1+z)/(1-z/2)": (sp.Rational(1, 2), [1], [sp.Rational(1, 2)],
                                              None),
    "pure poles 1/((1-z)(1-z/2))": (0, [], [1, sp.Rational(1, 2)], 2),
}


# ---------------------------------------------------------------- Lean definitions
def hSeries(d, N=NMAX):
    """EdreiRecon.hSeries: [t^0]h = 0, [t^j]h = (-1)^{j+1} d_j.  Note d_0 is unused."""
    return [sp.Integer(0)] + [(-1) ** (j + 1) * d[j] for j in range(1, N + 1)]


def series_mul(a, b, N=NMAX):
    return [sp.expand(sum(a[i] * b[n - i] for i in range(n + 1))) for n in range(N + 1)]


def series_inv_unit(a, N=NMAX):
    """PowerSeries.invOfUnit at constant coefficient 1 (Reflection.unitInv)."""
    assert sp.simplify(a[0] - 1) == 0
    out = [sp.Integer(1)]
    for n in range(1, N + 1):
        out.append(sp.expand(-sum(a[i] * out[n - i] for i in range(1, n + 1))))
    return out


def pencilDenom(d, N=NMAX):
    """EdreiRecon.pencilDenom = 1 - C p * hSeries d."""
    h = hSeries(d, N)
    return [sp.expand((1 if n == 0 else 0) - p * h[n]) for n in range(N + 1)]


def pencilCoeff(d, N=NMAX):
    """Reflection.pencilCoeff at h = hSeries d: the B_n(p) of eq:intro-pencil."""
    return series_inv_unit(pencilDenom(d, N), N)


def redB(d, N=NMAX):
    """Reflection.redB = coeff n (h * pencil h p), the B_n/p of eq:Qn."""
    return series_mul(hSeries(d, N), pencilCoeff(d, N), N)


def candCoeff(d, m):
    """EdreiRecon.candCoeff: c_0 = 1, c_m = p d_m.  d_0 is unused."""
    return sp.Integer(1) if m == 0 else p * d[m]


def candMatrix(d, k, n):
    """EdreiRecon.candMatrix, guard included."""
    return sp.Matrix(n, n, lambda i, j: sp.Integer(0) if k + j < i
                     else candCoeff(d, k + j - i))


def staircaseMatrix(d, k, n):
    """EdreiRecon.staircaseEntry assembled: guard n + j < i -> 0, else B_{n+j-i}."""
    B = pencilCoeff(d)
    return sp.Matrix(k, k, lambda i, j: sp.Integer(0) if n + j < i else B[n + j - i])


def normPMatrix(d, k, n):
    """Reflection.normP: det[redB_{n-i+j}], indices from 0, k <= n assumed."""
    rB = redB(d)
    return sp.Matrix(k, k, lambda i, j: rB[n - i + j])


def denomWindow(d, k, n):
    """EdreiRecon.denomWindow: [a_{k+i-j}] with guard k + i < j -> 0."""
    a = pencilDenom(d)
    return sp.Matrix(n, n, lambda i, j: sp.Integer(0) if k + i < j else a[k + i - j])


def symbolWindow(d, k, n):
    """EdreiRecon.symbolWindow = T_{n,k}^T = [d_{k+i-j}]."""
    return sp.Matrix(n, n, lambda i, j: sp.Integer(0) if k + i < j else d[k + i - j])


def shiftPow(k, n):
    """EdreiRecon.shiftPow = (S_n^k)^T."""
    return sp.Matrix(n, n, lambda i, j: sp.Integer(1) if j == i + k else sp.Integer(0))


def toeplitzMinorZ(seq, r, shift):
    """Core.toeplitzMinor: det[seq(shift + j - i)]_{i,j=0}^{r-1}, seq on Z."""
    return sp.Matrix(r, r, lambda i, j: seq(shift + j - i)).det()


PAIRS = [(n, k) for n in range(1, 7) for k in range(1, n + 1)]


def run_family(label, gamma, alphas, betas, R):
    print(f"\n[{label}]")
    d = symbol_coeffs(gamma, alphas, betas)
    check(f"{label}: d_0 = 1 (eq:SE-symbol)", sp.simplify(d[0] - 1) == 0)

    # ---- (1) hSeries and pencilDenom
    z = sp.symbols('z')
    Dser = sum(d[n] * z ** n for n in range(NMAX + 1))
    f = [sp.expand(sp.Poly(Dser.subs(z, -z), z).coeff_monomial(z ** n))
         for n in range(NMAX + 1)]              # f(t) = D(-t) of eq:fAC
    hpaper = [sp.expand((1 if n == 0 else 0) - f[n]) for n in range(NMAX + 1)]
    check("(1) hSeries encodes h = 1 - f with f(t) = D(-t)",
          all(sp.simplify(hSeries(d)[n] - hpaper[n]) == 0 for n in range(NMAX + 1)))
    denom_paper = [sp.expand((1 - p if n == 0 else 0) + p * f[n])
                   for n in range(NMAX + 1)]    # 1 - p + p f of eq:intro-pencil
    check("(1) pencilDenom = 1 - p + p f (eq:intro-pencil)",
          all(sp.simplify(pencilDenom(d)[n] - denom_paper[n]) == 0
              for n in range(NMAX + 1)))
    B = pencilCoeff(d)
    check("(1) B_n inverts the denominator",
          all(sp.simplify(series_mul(pencilDenom(d), B)[n] - (1 if n == 0 else 0)) == 0
              for n in range(NMAX + 1)))

    ok345 = ok_pencil = ok_sign = ok_dvd = ok_deg = ok_core = True
    refuted_rowrev = False
    vanishing = {}
    for (n, k) in PAIRS:
        M = candMatrix(d, k, n)
        S = staircaseMatrix(d, k, n)
        detM, detS = sp.expand(M.det()), sp.expand(S.det())

        # ---- (3) eq:pencil-matrix, in the paper's orientation and the Lean's transpose
        Tpaper = sp.Matrix(n, n, lambda i, j: sp.Integer(0) if k + j < i
                           else d[k + j - i])
        Sn_k = sp.Matrix(n, n, lambda i, j: sp.Integer(1) if i == j + k else sp.Integer(0))
        if sp.expand(M - (p * Tpaper + (1 - p) * Sn_k)) != sp.zeros(n, n):
            ok_pencil = False
        pw = p * symbolWindow(d, k, n) + (1 - p) * shiftPow(k, n)
        if sp.expand(M - pw.T) != sp.zeros(n, n):
            ok_pencil = False

        # ---- (4) eq:candD, no sign
        if sp.simplify(detM - detS) != 0:
            ok345 = False
        vanishing[(n, k)] = sp.simplify(detS) == 0
        if k >= 2 and not vanishing[(n, k)] \
                and sp.simplify(detM - (-1) ** (k * (k - 1) // 2) * detS) != 0:
            refuted_rowrev = True

        # ---- (5) the intermediate Jacobi step
        if sp.simplify(detS * (-1) ** (k * n) - sp.expand(denomWindow(d, k, n).det())) != 0:
            ok_sign = False

        # ---- (6) eq:Pnk through Reflection's normP
        P = sp.expand(normPMatrix(d, k, n).det())
        if sp.simplify(detM - p ** k * P) != 0:
            ok_dvd = False

        # ---- (7) degrees
        if sp.Poly(detM, p).degree() > n or sp.Poly(P, p).degree() > n - k:
            ok_deg = False

        # ---- (9) the Core bridge: size and shift exchange
        def cz(m, d=d):
            return sp.Integer(0) if m < 0 else candCoeff(d, m)

        def bz(m, B=B):
            return sp.Integer(0) if m < 0 else B[m]

        if sp.simplify(toeplitzMinorZ(cz, n, k) - toeplitzMinorZ(bz, k, n)) != 0:
            ok_core = False

    check("(2)(3) eq:pencil-matrix: [c_{k+j-i}] = p T_{n,k} + (1-p) S_n^k, "
          "and pencilWindow is its transpose", ok_pencil)
    check("(4) eq:candD holds with NO sign at all 21 pairs n<=6", ok345)
    # The row-reversed factor is only distinguishable where the determinant is nonzero.
    # On a rational symbol of rank R the whole family vanishes for k > R (the paragraph
    # after eq:pencil-matrix), so a family with R = 1 cannot refute it at all; the global
    # assertion below is what carries the refutation.
    if refuted_rowrev:
        print("  ok   (4) the row-reversed (-1)^{k(k-1)/2} variant is refuted here")
    else:
        print("  --   (4) row-reversal not distinguishable here (every k>=2 minor vanishes)")
    if R is None:
        check("(4a) nonrational symbol: no staircase minor vanishes for n > k",
              not any(v for (n, k), v in vanishing.items() if n > k))
    else:
        check(f"(4a) rational rank R={R}: the staircase minor vanishes exactly for k > R",
              all(v == (k > R) for (n, k), v in vanishing.items() if n > k))
    check("(5) det[B_{n-i+j}] * (-1)^{kn} = det denomWindow", ok_sign)
    check("(6) eq:Pnk: D_{n,k} = p^k * normP (Reflection's quotient)", ok_dvd)
    check("(7) deg_p D_{n,k} <= n and deg_p P_{n,k} <= n - k", ok_deg)
    check("(8) eq:Qn: D_{n,1} = B_n",
          all(sp.simplify(candMatrix(d, 1, n).det() - B[n]) == 0 for n in range(1, 7)))
    check("(9) toeplitzMinor(c, n, k) = toeplitzMinor(B, k, n)", ok_core)

    # ---- (10) neither form of eq:candD reads d_0
    d_bad = [sp.Integer(7)] + d[1:]
    check("(10) eq:candD is independent of d_0 (candMinor_eq_staircaseMinor')",
          all(sp.simplify(candMatrix(d_bad, k, n).det() - candMatrix(d, k, n).det()) == 0
              and sp.simplify(staircaseMatrix(d_bad, k, n).det()
                              - staircaseMatrix(d, k, n).det()) == 0
              for (n, k) in PAIRS))
    # ---- but the pencil form does read d_0, so hd0 there is load-bearing
    n0, k0 = 3, 2
    pw_bad = (p * symbolWindow(d_bad, k0, n0) + (1 - p) * shiftPow(k0, n0)).T
    check("(3) d_0 = 1 IS load-bearing for the pencil form",
          sp.expand(candMatrix(d_bad, k0, n0) - pw_bad) != sp.zeros(n0, n0))
    return refuted_rowrev


refuted_anywhere = False
for label, (gamma, alphas, betas, R) in FAMILIES.items():
    refuted_anywhere |= run_family(label, gamma, alphas, betas, R)

print("\n[across families]")
check("(4) the row-reversed (-1)^{k(k-1)/2} variant is refuted on nonvanishing data",
      refuted_anywhere)
print()
if FAIL:
    raise SystemExit("FAILED: " + "; ".join(FAIL))
print("ALL PASS")
