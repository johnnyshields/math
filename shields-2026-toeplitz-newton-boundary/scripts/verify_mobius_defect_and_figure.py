"""Crossed-factor unfolding: the exact defect identity and the plotted zero array.

Two checks on Section "Mobius point-to-band opening".

(1) The Toeplitz defect (eq:mobius-defect) of the crossed family (eq:crossed-unfolding)
    equals eta_eps^2/4 identically in alpha, beta, eps -- the identity asserted at the end
    of the proof of thm:square-root-opening.  Verified symbolically, then again at
    numerical sample points as an independent route.

(2) The zeros marked in the right panel of fig:mobius-opening are eq:Cheb-roots at
    n = 12 for exactly one of the three plotted eps values, at alpha = beta = 1.
    The check identifies which.
"""

import sympy as sp
from mpmath import mp, mpf, cos, sqrt, pi

mp.dps = 40

a, b, e, z = sp.symbols("alpha beta epsilon z", positive=True)

# --- (1) symbolic: d(D) = eta_eps^2 / 4 -------------------------------------

D = (1 + a * z) * (1 + e * b * z) / ((1 - b * z) * (1 - e * a * z))
ser = sp.series(D, z, 0, 4).removeO()
d1 = sp.simplify(ser.coeff(z, 1))
d2 = sp.simplify(ser.coeff(z, 2))
d3 = sp.simplify(ser.coeff(z, 3))

defect = sp.simplify((d2**2 - d1 * d3) / d1**4)
eta_eps = 2 * sp.sqrt(e * a * b) / ((a + b) * (1 + e))
m_eps = (b + e * a) / ((a + b) * (1 + e))

gap = sp.simplify(sp.expand(defect - eta_eps**2 / 4))
print("d1 =", d1)
print("defect  =", sp.factor(defect))
print("eta^2/4   =", sp.factor(sp.simplify(eta_eps**2 / 4)))
print("defect - eta^2/4 =", gap)
assert gap == 0, "defect identity failed symbolically"

# d1 = 1 is NOT automatic on this family; the defect is gauge-invariant, so the
# identity holds without imposing eq:normalized-slice.  Record the actual d1.
print("d1 on the crossed family (unnormalized) =", sp.factor(d1))

# independent numerical route: read d_n off the coefficient recursion rather
# than off a symbolic series.
def coeffs_numeric(alpha, beta, eps, N=4):
    num = [mpf(1), alpha + eps * beta, eps * alpha * beta]  # (1+az)(1+ebz)
    out, prev = [], []
    for n in range(N):
        # 1/((1-bz)(1-eaz)) coefficient: sum_{i+j=n} b^i (ea)^j
        g = sum(beta**i * (eps * alpha) ** (n - i) for i in range(n + 1))
        prev.append(g)
        out.append(sum(num[k] * prev[n - k] for k in range(min(3, n + 1))))
    return out

for alpha, beta, eps in [(mpf(1), mpf(1), mpf("0.16")),
                         (mpf(2), mpf("0.5"), mpf("0.03")),
                         (mpf("0.7"), mpf("1.3"), mpf("0.4"))]:
    c = coeffs_numeric(alpha, beta, eps)
    dd = (c[2] ** 2 - c[1] * c[3]) / c[1] ** 4
    eta = 2 * sqrt(eps * alpha * beta) / ((alpha + beta) * (1 + eps))
    assert abs(dd - eta**2 / 4) < mpf("1e-30"), (alpha, beta, eps, dd, eta**2 / 4)
print("numeric route agrees at three sample points")

# --- (1b) the gauge matters: d2^2 - d1 d3 is not the defect off d1 = 1 ----

raw = sp.simplify(d2**2 - d1 * d3)
ratio = sp.factor(sp.simplify(raw / defect))
print("(d2^2 - d1 d3) / defect =", ratio, "  (= d1^4)")
num = raw.subs({a: 1, b: 1, e: sp.Rational(16, 100)})
quo = defect.subs({a: 1, b: 1, e: sp.Rational(16, 100)})
print(f"at alpha=beta=1, eps=0.16:  d2^2-d1d3 = {float(num):.6f}"
      f"   vs   defect = {float(quo):.6f}   (factor {float(num/quo):.4f})")
assert sp.simplify(ratio - d1**4) == 0
assert abs(float(num / quo) - 1) > 1, "expected the two to differ off the gauge"

# --- (2) which eps does the plotted ycomb array belong to? ----------------

PLOTTED = [mpf(s) for s in
           ["0.833078", "0.798629", "0.743830", "0.672414", "0.589248",
            "0.500000", "0.410752", "0.327586", "0.256170", "0.201371",
            "0.166922"]]
n = 12
alpha = beta = mpf(1)

matched = []
for eps in [mpf("0.01"), mpf("0.04"), mpf("0.16")]:
    m = (beta + eps * alpha) / ((alpha + beta) * (1 + eps))
    eta = 2 * sqrt(eps * alpha * beta) / ((alpha + beta) * (1 + eps))
    roots = [m + eta * cos(j * pi / n) for j in range(1, n)]
    err = max(abs(r - p) for r, p in zip(roots, PLOTTED))
    print(f"eps={float(eps):.2f}  eta={float(eta):.7f}  max|plotted-root| = {float(err):.2e}")
    if err < mpf("1e-6"):
        matched.append(eps)

assert len(matched) == 1, f"expected exactly one match, got {matched}"
print("plotted zeros belong to eps =", float(matched[0]), "only")

# --- (3) the two r's on this one family differ by the gauge factor d1 -----
# thm:chebyshev-unfolding's proof sets r = sqrt(eps*alpha*beta);
# lem:mobius-quadratic-packet's r (eq:mobius-p0-r) is eta_eps/2 on the same family.
for alpha, beta, eps in [(mpf(1), mpf(1), mpf("0.16")), (mpf(2), mpf("0.5"), mpf("0.03"))]:
    r_cheb = sqrt(eps * alpha * beta)
    r_lem = sqrt(eps * alpha * beta) / ((alpha + beta) * (1 + eps))
    d1 = (alpha + beta) * (1 + eps)
    print(f"alpha={float(alpha)} beta={float(beta)} eps={float(eps)}:"
          f"  r(Cheb proof)={float(r_cheb):.6f}  r(=eta/2)={float(r_lem):.6f}"
          f"  ratio={float(r_cheb / r_lem):.4f}  d1={float(d1):.4f}")
    assert abs(r_cheb / r_lem - d1) < mpf("1e-30")
print("ALL PASS")
