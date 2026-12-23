r"""Paper section 4.2 (Quantized Pick characterization) -- fig:exact-reconstruction,
drawn for thm:spectral-image of subsec:scalar-pick.

Every claim the exact-reconstruction figure and its caption make, for the
normalized Cayley square

    Dhat(z) = ((1 + z/4)/(1 - z/4))^2 ,

which is the fractional-Cayley germ eq:app-fractional-Cayley at a = 2.  The
figure asserts, and this script re-derives from the symbol rather than
transcribing:

  (1) d_1 = 1, so the symbol already sits on the normalization slice d_1 = 1
      of cor:topological-embedding;
  (2) tau = (1/2) delta_{-1/4} + (1/2) delta_{1/4}, total mass one, with
      residue quantization tau({s})/|s| = 2 in N  (eq:tau-Edrei,
      eq:residue-quantization);
  (3) Xi_mu(w) = 4(1 - sqrt(1-w))/(1 + sqrt(1-w))   (eq:Xi-mu, eq:app-Ma);
  (4) M_mu(w) = 1/sqrt(1-w)                          (eq:M-transform);
  (5) mu is the arcsine law dp/(pi sqrt(p(1-p))) on [0,1], i.e. its Hausdorff
      moments binom(2l,l)/4^l reproduce (4);
  (6) B_n(p) = p * prod_j (p - rho_{n,j}) with rho_{n,j} = (1+cos(j pi/n))/2,
      equivalently B_n = (p/4^{n-1}) U_{n-1}(2p-1); so by eq:Qn the array Q_n
      is monic of degree n-1 with exactly those zeros  (Chebyshev nodes);
  (7) the compositional inverse of Xi_mu returns f(u) = Dhat(-u), which is the
      reconstruction eq:reconstruct-symbol.

Emits the TikZ coordinates the figure draws, so the picture and the proof of
its correctness come from one place.
"""
import sympy as sp

t, w, p, u = sp.symbols('t w p u')

A = 2                                   # the Cayley exponent
HALF = sp.Rational(1, 2)
PARAM = sp.Rational(1, 2 * A)           # 1/4: every alpha_i and beta_j

# ---------------------------------------------------------------- the symbol
Dhat = ((1 + t / (2 * A)) / (1 - t / (2 * A))) ** A
f = Dhat.subs(t, -t)                    # f(t) = Dhat(-t)
h = sp.simplify(1 - f)

# (1) normalization ---------------------------------------------------------
d1 = sp.simplify(sp.diff(Dhat, t).subs(t, 0))
assert d1 == 1, f"d_1 must be 1 on the normalization slice, got {d1}"

# (2) parameter measure and its quantization --------------------------------
# Dhat = (1+z/4)^2 / (1-z/4)^2 : alpha_i = 1/4 (twice), beta_j = 1/4 (twice), gamma = 0.
mass_pos = A * PARAM                    # sum of alpha_i sitting at s = +1/4
mass_neg = A * PARAM                    # sum of beta_j  sitting at s = -1/4
assert mass_pos == HALF and mass_neg == HALF, "tau atoms must each carry mass 1/2"
assert mass_pos + mass_neg == 1, "tau must be a probability measure"
mult = sp.simplify(mass_pos / PARAM)
assert mult == A and mult.is_Integer, f"quantization tau/|s| must be the integer {A}"

# (3),(4) Xi and M against the appendix formulas at a = 2 --------------------
Xi_app = 2 * A * (1 - (1 - w) ** sp.Rational(1, A)) / (1 + (1 - w) ** sp.Rational(1, A))
Xi_fig = 4 * (1 - sp.sqrt(1 - w)) / (1 + sp.sqrt(1 - w))
assert sp.simplify(Xi_app - Xi_fig) == 0, "figure's Xi disagrees with eq:app-Ma at a=2"

M_app = 2 * w * (1 - w) ** sp.Rational(1, A) / (A * (1 - w) * (1 - (1 - w) ** sp.Rational(2, A)))
assert sp.simplify(sp.together(M_app - 1 / sp.sqrt(1 - w))) == 0, "M must be 1/sqrt(1-w)"

# (5) the arcsine law has exactly those moments ------------------------------
LMAX = 10
arcsine_m = [sp.binomial(2 * l, l) / sp.Integer(4) ** l for l in range(LMAX + 1)]
series_from_moments = sum(arcsine_m[l] * w ** l for l in range(LMAX + 1))
series_ref = sp.series(1 / sp.sqrt(1 - w), w, 0, LMAX + 1).removeO()
assert sp.expand(sp.simplify(series_from_moments - series_ref)) == 0, \
    "arcsine moments must reproduce M(w) = 1/sqrt(1-w)"

# cross-check the same moments through eq:moments, m_l = [t^l] (t/(1-f))^l
g = sp.series(t / h, t, 0, LMAX + 2).removeO()
for l in range(1, 6):
    m_l = sp.nsimplify(sp.series(g ** l, t, 0, LMAX + 2).removeO().coeff(t, l))
    assert sp.simplify(m_l - arcsine_m[l]) == 0, f"m_{l} from the symbol != arcsine moment"

# (6) the finite arrays and their zeros --------------------------------------
def rho(n):
    """Nontrivial zeros of Q_n: the interior Chebyshev nodes mapped to [0,1]."""
    return [HALF * (1 + sp.cos(sp.pi * sp.Integer(j) / n)) for j in range(1, n)]

NSER = 7
Fp = sp.series(1 / (1 - p * h), t, 0, NSER + 1).removeO()
for n in range(1, NSER + 1):
    Bn = sp.expand(Fp.coeff(t, n))
    cheb = sp.expand(p / sp.Integer(4) ** (n - 1) * sp.chebyshevu(n - 1, 2 * p - 1))
    assert sp.simplify(Bn - cheb) == 0, f"B_{n} != (p/4^(n-1)) U_(n-1)(2p-1)"

import mpmath as mp
mp.mp.dps = 50

for n in (5, 9, 16, 33):
    # Q_n := B_n/(p d_1^n) = (1/4^{n-1}) U_{n-1}(2p-1) is monic of degree n-1 ...
    Qn = sp.Poly(sp.expand(sp.chebyshevu(n - 1, 2 * p - 1) / sp.Integer(4) ** (n - 1)), p)
    assert Qn.degree() == n - 1, f"deg Q_n must be n-1 at n={n}"
    assert sp.simplify(Qn.LC() - 1) == 0, f"Q_n must be monic at n={n}"
    # ... and each claimed rho_{n,j} is a root, to 50 digits.  n-1 distinct roots
    # of a monic degree-(n-1) polynomial pin the factorization completely.
    Qf = sp.lambdify(p, Qn.as_expr(), "mpmath")
    vals = [mp.mpf(1) / 2 * (1 + mp.cos(mp.pi * j / n)) for j in range(1, n)]
    for j, r in enumerate(vals, start=1):
        assert abs(Qf(r)) < mp.mpf("1e-38"), f"rho_({n},{j}) is not a root of Q_n"
    for i in range(len(vals) - 1):      # distinct, so they are all of them
        assert vals[i] - vals[i + 1] > mp.mpf("1e-30"), f"rho_({n},.) not distinct"
    assert all(0 < r < 1 for r in vals), f"rho_({n},.) must lie in (0,1)"

# (7) compositional inverse of Xi returns the symbol -------------------------
KMAX = 8
xi_c = [sp.nsimplify(sp.series(Xi_fig, w, 0, KMAX + 1).removeO().coeff(w, k))
        for k in range(KMAX + 1)]
assert xi_c[0] == 0 and xi_c[1] == 1, "Xi must be w + O(w^2) for reversion"

def compose_trunc(outer, inner, K):
    """outer(inner(u)) truncated at order K; inner has zero constant term."""
    out = [sp.Integer(0)] * (K + 1)
    powr = [sp.Integer(0)] * (K + 1)
    powr[0] = sp.Integer(1)                       # inner^0
    for k in range(K + 1):
        if outer[k] != 0:
            for i in range(K + 1):
                out[i] += outer[k] * powr[i]
        if k < K:                                  # powr <- powr * inner
            nxt = [sp.Integer(0)] * (K + 1)
            for i in range(K + 1):
                if powr[i] == 0:
                    continue
                for j in range(1, K + 1 - i):
                    nxt[i + j] += powr[i] * inner[j]
            powr = nxt
    return out

# order-by-order reversion: solve Xi(eta(u)) = u for eta = u + e_2 u^2 + ...
eta_c = [sp.Integer(0)] * (KMAX + 1)
eta_c[1] = sp.Integer(1)
for k in range(2, KMAX + 1):
    comp = compose_trunc(xi_c, eta_c, k)
    eta_c[k] -= comp[k]                            # coefficient of u^k must vanish
comp = compose_trunc(xi_c, eta_c, KMAX)
assert comp[1] == 1 and all(comp[k] == 0 for k in range(KMAX + 1) if k != 1), \
    "reversion failed: Xi(eta(u)) != u"

f_rec = 1 - sum(eta_c[k] * u ** k for k in range(KMAX + 1))
f_true = sp.series(f.subs(t, u), u, 0, KMAX + 1).removeO()
diff = sp.expand(f_rec - f_true)
assert all(sp.simplify(diff.coeff(u, k)) == 0 for k in range(KMAX + 1)), \
    "1 - Xi^{-1} must reconstruct f = Dhat(-.)"

# ------------------------------------------------------------ figure output
print("ALL CHECKS PASS")
print()
# Sample uniformly in F rather than in p: F(p) = (2/pi) arcsin sqrt p has
# vertical tangents at both endpoints, so uniform p-steps leave visible cusps
# there.  Inverting, p = sin^2(pi F / 2), which clusters points where the
# curve turns fastest.
NCDF = 80
print(f"Panel A -- arcsine CDF, {NCDF+1} samples uniform in F (p = sin^2(pi F/2)):")
pts = []
for i in range(NCDF + 1):
    Fv = mp.mpf(i) / NCDF
    pv = mp.sin(mp.pi * Fv / 2) ** 2
    assert abs(2 / mp.pi * mp.asin(mp.sqrt(pv)) - Fv) < mp.mpf("1e-30"), "CDF inversion"
    pts.append(f"({float(pv):.4f},{float(Fv):.4f})")
print("  " + " ".join(pts))
print()
for n in (8, 16, 32):
    xs = sorted(float(r) for r in rho(n))
    print(f"Panel A -- rug n={n} ({len(xs)} zeros):")
    print("  " + " ".join(f"{x:.4f}" for x in xs))
print()
print(f"Panel B -- atoms at -1/4 and +1/4, each of mass 1/2, multiplicity {mult}")
