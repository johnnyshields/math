r"""Paper section 3 (Hook-Schur positivity and survival of exterior rank) -- sec:hook.

fig:hook-region, thm:hook, eq:hook-criterion.

Checks that the region drawn in fig:hook-region (the hook of strict positivity of
the rectangular Toeplitz minor) is exactly the region Theorem thm:hook states.

For a rational Schoenberg-Edrei symbol

    D(z) = prod_{i=1}^{a} (1 + alpha_i z) / prod_{j=1}^{b} (1 - beta_j z),
    alpha_i, beta_j > 0,                          gamma = 0,

with coefficients d_m defined by D(z) = sum_{m>=0} d_m z^m, and

    Delta_{n,k} = det [ d_{k+j-i} ]_{i,j=0}^{n-1}     (eq:hook-criterion)

the checks are:

  (A) Delta_{n,k} >= 0 on the whole grid (the sequence is PF_infty), and
      Delta_{n,k} > 0  <=>  k <= a or n <= b        (thm:hook at gamma = 0)
      for a = 3, b = 2 (the drawn parameters) and further concrete (a, b).

  (B) The vanishing set is exactly { k > a and n > b }.  Under the axis
      assignment of the figure (k horizontal, n vertical) that quadrant is the
      NORTHEAST one; the test also exhibits cells with k > a and n <= b where
      Delta_{n,k} > 0, which rules out the southeast reading.

  (C) The shaded rectangles and the unshaded quadrant literally drawn in the
      tikz picture, transcribed below as FIG_RECTS / FIG_QUADRANT, agree cell by
      cell with the positivity and vanishing sets of (A) and (B).

  (D) gamma = 0 is load-bearing: with the same a = 3, b = 2 and gamma > 0 no
      cell of the grid vanishes, so the hook picture is false for gamma > 0.

  (E) Delta_{n,k} = 0 does NOT imply cD_{n,k} == 0 as a polynomial.  With
      c_0 = 1, c_m(p) = p d_m and cD_{n,k}(p) = det [ c_{k+j-i}(p) ]
      (eq:candD), every (n, k) with a < k <= R = max(a, b) and n > b is
      exhibited to have Delta_{n,k} = cD_{n,k}(1) = 0 while cD_{n,k}(p) is not
      identically zero.  For contrast, on the tested grid cD_{n,k} vanishes
      identically exactly when k > R and n > b -- the k > R cutoff alone is not
      enough, which is why the two determinants must not be conflated.
"""

import sympy as sp

z, p = sp.symbols('z p')

NMAX = 8


def d_coeffs(alphas, betas, gamma, N):
    """d_0..d_N of D(z) = e^{gamma z} prod(1+alpha_i z) / prod(1-beta_j z)."""
    num = sp.Integer(1)
    for a in alphas:
        num = sp.expand(num * (1 + a * z))
    ser = sp.Poly(num, z).all_coeffs()[::-1]              # ascending
    ser = ser + [sp.Integer(0)] * (N + 1 - len(ser))
    ser = ser[:N + 1]

    for b in betas:                                      # 1/(1 - b z)
        out = [sp.Integer(0)] * (N + 1)
        for m in range(N + 1):
            out[m] = sp.expand(sum(ser[i] * b ** (m - i) for i in range(m + 1)))
        ser = out

    if gamma != 0:                                       # e^{gamma z}
        out = [sp.Integer(0)] * (N + 1)
        for m in range(N + 1):
            out[m] = sp.expand(sum(ser[i] * gamma ** (m - i)
                                   / sp.factorial(m - i) for i in range(m + 1)))
        ser = out

    assert ser[0] == 1, ser[0]
    return ser


def Delta(dd, n, k):
    """det [ d_{k+j-i} ]_{i,j=0}^{n-1}, with d_m = 0 for m < 0."""
    def dm(m):
        return dd[m] if 0 <= m < len(dd) else sp.Integer(0)
    return sp.expand(sp.Matrix(n, n, lambda i, j: dm(k + j - i)).det())


def candD(dd, n, k):
    """cD_{n,k}(p) = det [ c_{k+j-i}(p) ] with c_0 = 1, c_m = p d_m (m >= 1)."""
    def cm(m):
        if m < 0 or m >= len(dd):
            return sp.Integer(0)
        return sp.Integer(1) if m == 0 else p * dd[m]
    return sp.expand(sp.Matrix(n, n, lambda i, j: cm(k + j - i)).det())


# ---------------------------------------------------------------------------
# what the tikz picture actually draws, in (k, n) coordinates
# ---------------------------------------------------------------------------
# Two shaded rectangles (the hook) and one unshaded quadrant, each as
# (k_lo, k_hi, n_lo, n_hi) with half-integer boundaries at k = a + 1/2 and
# n = b + 1/2 for the drawn a = 3, b = 2.
FIG_A, FIG_B = 3, 2
FIG_RECTS = [(0.5, 3.5, 0.5, 8.6),        # vertical strip  k <= 3
             (0.5, 8.6, 0.5, 2.5)]        # horizontal strip  n <= 2
FIG_QUADRANT = (3.5, 8.6, 2.5, 8.6)       # unshaded  k > 3, n > 2


def fig_shaded(n, k):
    return any(kl < k < kh and nl < n < nh for kl, kh, nl, nh in FIG_RECTS)


def fig_unshaded(n, k):
    kl, kh, nl, nh = FIG_QUADRANT
    return kl < k < kh and nl < n < nh


GRID = [(n, k) for n in range(1, NMAX + 1) for k in range(1, NMAX + 1)]

# ---------------------------------------------------------------------------
# (A), (B): the theorem, computed from determinants
# ---------------------------------------------------------------------------
CASES = [
    ("a=3 b=2  (drawn)", [sp.Rational(1), sp.Rational(2), sp.Rational(5)],
     [sp.Rational(3), sp.Rational(7)]),
    ("a=1 b=3", [sp.Rational(2)],
     [sp.Rational(1), sp.Rational(3), sp.Rational(7)]),
    ("a=4 b=4", [sp.Rational(1), sp.Rational(2), sp.Rational(3), sp.Rational(5)],
     [sp.Rational(1), sp.Rational(1), sp.Rational(7), sp.Rational(11)]),
    ("a=2 b=0", [sp.Rational(3), sp.Rational(3)], []),
    ("a=0 b=2", [], [sp.Rational(2), sp.Rational(5)]),
]

drawn_positive = drawn_vanishing = None

for name, alphas, betas in CASES:
    a, b = len(alphas), len(betas)
    dd = d_coeffs(alphas, betas, sp.Integer(0), 2 * NMAX + 2)

    positive, vanishing = set(), set()
    for n, k in GRID:
        val = Delta(dd, n, k)
        assert val >= 0, ("PF_infty violated", name, n, k, val)
        (positive if val > 0 else vanishing).add((n, k))
        assert (val > 0) == (k <= a or n <= b), \
            ("hook criterion", name, n, k, val, a, b)

    # (B) the vanishing set is exactly the northeast quadrant k > a, n > b
    assert vanishing == {(n, k) for n, k in GRID if k > a and n > b}, \
        ("vanishing set is not {k > a and n > b}", name)
    assert all(k > a and n > b for n, k in vanishing), ("orientation", name)

    # the southeast reading (k > a, n <= b) is positive wherever it is nonempty
    southeast = {(n, k) for n, k in GRID if k > a and n <= b}
    assert southeast <= positive, ("southeast cells vanish", name)
    if b >= 1 and a < NMAX:
        assert southeast, ("southeast strip empty, orientation untested", name)

    print(f"{name}:  positive {len(positive)}  vanishing {len(vanishing)}"
          f"  (of {len(GRID)} cells)")

    if (a, b) == (FIG_A, FIG_B):
        drawn_positive, drawn_vanishing = positive, vanishing

assert drawn_positive is not None and drawn_vanishing is not None

# ---------------------------------------------------------------------------
# (C): the drawn shading equals the computed regions, cell by cell
# ---------------------------------------------------------------------------
for n, k in GRID:
    assert fig_shaded(n, k) == ((n, k) in drawn_positive), \
        ("shaded cell is not a positivity cell", n, k)
    assert fig_unshaded(n, k) == ((n, k) in drawn_vanishing), \
        ("unshaded cell is not a vanishing cell", n, k)
    assert fig_shaded(n, k) != fig_unshaded(n, k), ("cells overlap", n, k)

# the drawn corner (a, b) = (3, 2) is the last shaded cell of both strips
assert (FIG_B, FIG_A) in drawn_positive
assert (FIG_B + 1, FIG_A + 1) in drawn_vanishing
print(f"figure shading matches on all {len(GRID)} cells; corner "
      f"(a,b)=({FIG_A},{FIG_B}) positive, ({FIG_A}+1,{FIG_B}+1) vanishing")

# ---------------------------------------------------------------------------
# (D): gamma = 0 is load-bearing
# ---------------------------------------------------------------------------
dd_g = d_coeffs([sp.Rational(1), sp.Rational(2), sp.Rational(5)],
                [sp.Rational(3), sp.Rational(7)], sp.Rational(1, 2),
                2 * NMAX + 2)
assert all(Delta(dd_g, n, k) > 0 for n, k in GRID), \
    "gamma > 0 must give strict positivity on the whole grid"
print("gamma > 0 with the same a=3, b=2: no vanishing cell, hook picture void")

# ---------------------------------------------------------------------------
# (E): Delta_{n,k} = 0 does not force cD_{n,k} == 0
# ---------------------------------------------------------------------------
# a = 1, b = 3 so that R = max(a, b) = 3 and a < k <= R is nonempty.
alphas_e, betas_e = [sp.Rational(2)], [sp.Rational(1), sp.Rational(3),
                                       sp.Rational(7)]
a_e, b_e = len(alphas_e), len(betas_e)
R_e = max(a_e, b_e)
dd_e = d_coeffs(alphas_e, betas_e, sp.Integer(0), 2 * NMAX + 2)

witnesses = []
for k in range(a_e + 1, R_e + 1):
    for n in range(b_e + 1, NMAX + 1):
        dnk = Delta(dd_e, n, k)
        assert dnk == 0, (n, k, dnk)
        poly = candD(dd_e, n, k)
        assert sp.expand(poly.subs(p, 1) - dnk) == 0, ("cD(1) != Delta", n, k)
        assert poly != 0, ("cD vanishes identically at a < k <= R", n, k)
        witnesses.append((n, k, sp.Poly(poly, p)))

assert witnesses, "no (n,k) with Delta = 0 and cD not identically zero"
n_w, k_w, poly_w = witnesses[0]
assert a_e < k_w <= R_e and n_w > b_e
assert poly_w.degree() >= 1
print(f"a={a_e}, b={b_e}, R={R_e}:  {len(witnesses)} cells with "
      f"Delta_{{n,k}} = 0 and cD_{{n,k}} not identically zero; e.g. "
      f"Delta_{{{n_w},{k_w}}} = 0 but cD_{{{n_w},{k_w}}}(p) = "
      f"{sp.factor(poly_w.as_expr())}")

# contrast: on the tested grid cD_{n,k} == 0 identically exactly when
# k > R and n > b, so the k > R cutoff alone does not describe it.
for name, alphas, betas in CASES:
    a, b = len(alphas), len(betas)
    R = max(a, b)
    dd = d_coeffs(alphas, betas, sp.Integer(0), 2 * NMAX + 2)
    for n, k in GRID:
        assert (candD(dd, n, k) == 0) == (k > R and n > b), \
            ("cD identical-vanishing locus", name, n, k)
print("cD_{n,k} identically zero <=> k > max(a,b) and n > b on every "
      "tested symbol; the scalar minor Delta_{n,k} of the figure vanishes on "
      "the strictly larger set k > a, n > b")

print("ALL CHECKS PASSED")
