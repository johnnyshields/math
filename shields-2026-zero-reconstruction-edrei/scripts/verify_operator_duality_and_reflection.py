"""Verify eq:operator-duality of paper section 5.7 (subsec:riesz-nonlinear)
against the Edrei reflection convention of eq:reflection, section 2.1
(subsec:setup-symbols):

    f^vee(t) = 1 / f(-t)        equivalently  D^vee(z) = 1 / D(-z).

Both halves of eq:operator-duality hinge on that convention, so the checks below
confirm the identity and the convention together.  Symbolically:

  (a) d_1(f^vee) = d_1(f), so the hat-normalization is shared;
  (b) Lambda_{f^vee}(x) = 1 - Lambda_f(-x)          [eq:operator-duality, 1st]
  (c) H_{f^vee} = Id - E H_f E                      [eq:operator-duality, 2nd]
  (d) the coefficient form behind (c): a_0^vee = 1 - a_0 and
      a_j^vee = (-1)^{j+1} a_j for j >= 1;
  (e) the reflection acts on the rank-one measure by p -> 1-p
      (cor:tau-duality, eq:mu-reflection), consistent with the same convention.
"""

import sympy as sp

t, x, z = sp.symbols("t x z")
NORD = 9

FAILURES = []


def check(name, cond, detail=""):
    status = "ok  " if cond else "FAIL"
    print(f"  [{status}] {name}" + (f"   {detail}" if detail else ""))
    if not cond:
        FAILURES.append(name)


# A concrete two-sided Schoenberg-Edrei symbol with gamma > 0.
GAMMA = sp.Rational(1, 3)
ALPHAS = [sp.Rational(1, 2), sp.Rational(1, 5)]
BETAS = [sp.Rational(1, 4), sp.Rational(1, 7)]


def D_expr(v):
    out = sp.exp(GAMMA * v)
    for al in ALPHAS:
        out *= 1 + al * v
    for be in BETAS:
        out /= 1 - be * v
    return out


def ser(e, var, n=NORD):
    return sp.series(e, var, 0, n).removeO()


f = D_expr(-t)                     # f(t) = D(-t)
f_vee = 1 / f.subs(t, -t)          # f^vee(t) = 1/f(-t)

print("A. The reflection convention and the shared normalization")
d1 = -sp.diff(ser(f, t), t).subs(t, 0)
d1v = -sp.diff(ser(f_vee, t), t).subs(t, 0)
check("d_1(f) = gamma + sum alpha + sum beta", sp.simplify(d1 - (GAMMA + sum(ALPHAS) + sum(BETAS))) == 0, f"d_1={d1}")
check("d_1(f^vee) = d_1(f)", sp.simplify(d1v - d1) == 0, f"d_1(f^vee)={d1v}")

# f^vee is itself Schoenberg-Edrei with alpha <-> beta swapped:
D_vee_direct = 1 / D_expr(-z)
D_vee_expected = sp.exp(GAMMA * z)
for be in BETAS:
    D_vee_expected *= 1 + be * z
for al in ALPHAS:
    D_vee_expected /= 1 - al * z
check(
    "D^vee(z) = 1/D(-z) swaps the alpha and beta families (parameter swap)",
    sp.simplify(sp.expand(ser(D_vee_direct, z) - ser(D_vee_expected, z))) == 0,
)

print()
print("B. Lambda_{f^vee}(x) = 1 - Lambda_f(-x)")


def Lambda(fexpr, d1v_):
    """Lambda_f(x) = 1/hhat(x), hhat(x) = h(x/d_1) = 1 - f(x/d_1)."""
    hhat = 1 - fexpr.subs(t, x / d1v_)
    return sp.series(1 / hhat, x, 0, NORD).removeO()


L = Lambda(f, d1)
Lv = Lambda(f_vee, d1v)
rhs = ser(1 - L.subs(x, -x), x)
diff = sp.simplify(sp.expand(ser(Lv, x) - rhs))
check("identity holds through order x^%d" % (NORD - 1), diff == 0, f"residual={diff}")

print()
print("C. Coefficients: a_0^vee = 1 - a_0 and a_j^vee = (-1)^{j+1} a_j")
# Lambda_f(x) = 1/x + a_0 + a_1 x + ...
def a_coeffs(Lexpr):
    e = sp.expand(sp.simplify(Lexpr - 1 / x))
    e = sp.series(e, x, 0, NORD - 1).removeO()
    return [sp.simplify(e.coeff(x, j)) for j in range(NORD - 1)]


A = a_coeffs(L)
Av = a_coeffs(Lv)
check("a_0^vee = 1 - a_0", sp.simplify(Av[0] - (1 - A[0])) == 0, f"a_0={A[0]}, a_0^vee={Av[0]}")
ok = True
for j in range(1, len(A)):
    ok &= sp.simplify(Av[j] - (-1) ** (j + 1) * A[j]) == 0
check("a_j^vee = (-1)^{j+1} a_j for j>=1", ok, f"a_1={A[1]}, a_1^vee={Av[1]}")

print()
print("D. H_{f^vee} = Id - E H_f E")
M = 6


def Hess(acoef, m):
    H = sp.zeros(m, m)
    for i in range(m):
        for j in range(m):
            if j >= i:
                H[i, j] = acoef[j - i]
            elif j == i - 1:
                H[i, j] = 1
    return H


E = sp.diag(*[(-1) ** i for i in range(M)])
lhs = Hess(Av, M)
rhs = sp.eye(M) - E * Hess(A, M) * E
check(
    f"matrix identity on the leading {M}x{M} section",
    sp.simplify(lhs - rhs) == sp.zeros(M, M),
    f"max entry difference = {max(abs(sp.simplify(x_)) for x_ in (lhs - rhs))}",
)

print()
print("E. cor:tau-duality: reflection pushes the rank-one measure by p -> 1-p")
# m_ell = [t^ell] (t/(1-f(t)))^ell  (eq:moments); check m_{r,s}^f = m_{s,r}^{f^vee}
# in the r=ell, s=0 / r=0, s=ell case, i.e. int p^ell dmu_f = int (1-p)^ell dmu_{f^vee}.
def moments(fexpr, order):
    out = []
    for ell in range(1, order + 1):
        g = (t / (1 - fexpr)) ** ell
        out.append(sp.simplify(sp.series(g, t, 0, ell + 1).removeO().coeff(t, ell)))
    return out


def mixed(fexpr, r, s):
    """m_{r,s} = (-1)^s [t^{r+s}] f^s (t/(1-f))^{r+s}   (eq:mab-coeff)."""
    n = r + s
    g = fexpr**s * (t / (1 - fexpr)) ** n
    return sp.simplify((-1) ** s * sp.series(g, t, 0, n + 1).removeO().coeff(t, n))


ok = True
rows = []
for ell in range(1, 5):
    lhs_v = mixed(f, ell, 0)          # int p^ell dmu_f
    rhs_v = mixed(f_vee, 0, ell)      # int (1-p)^ell dmu_{f^vee}
    ok &= sp.simplify(lhs_v - rhs_v) == 0
    rows.append((ell, sp.nsimplify(lhs_v)))
check(
    "int p^l dmu_f = int (1-p)^l dmu_{f^vee} for l=1..4",
    ok,
    f"moments of mu_f: {[(l, str(v)) for l, v in rows]}",
)

print()
if FAILURES:
    print(f"FAILURES ({len(FAILURES)}): " + "; ".join(FAILURES))
    raise SystemExit(1)
print("Convention f^vee(t)=1/f(-t) confirmed; eq:operator-duality verified both parts.")
