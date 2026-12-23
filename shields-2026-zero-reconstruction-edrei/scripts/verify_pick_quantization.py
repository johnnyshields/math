r"""Paper section 4.2 (Quantized Pick characterization) -- subsec:scalar-pick.

  eta_mu = Xi_mu^{-1},  f_mu = 1 - eta_mu
  K_mu(u) = -f_mu'/f_mu = eta_mu'/(1-eta_mu),   R_mu(u)=u K_mu(u)
  M_mu(w) = sum_{ell>=0} m_ell w^ell  (m_0=1)

(i)   R_mu(Xi_mu(w)) = w/((1-w) M_mu(w))           [arbitrary prob. measure]
(ii)  K_mu(u) = -f'/f = gamma + sum a_i/(1-a_i u) + sum b_j/(1+b_j u)
(iii) residue quantization: -Res_{u=lambda} R_mu / |lambda| = multiplicity in N
(iv)  K_mu(0) = gamma + sum a_i + sum b_j = d_1 = 1 (normalized) -> tau mass 1,
      atoms in [-1,1]

The CONVERSE (Pick + quantization => Edrei) is NOT decidable here: reported GAP.
"""
import sympy as sp
from sympy import Rational as Rat, Integer, symbols, series, simplify, residue, Poly

from verify_pstools import (
    trunc, ps_add, ps_sub, ps_scal, ps_mul, ps_pow_int, ps_deriv,
    ps_inv, ps_log, ps_exp, ps_compose, ps_reversion,
)

Z = Integer(0)
ONE = Integer(1)
t, w, u = symbols('t w u')
FAIL = []


def check(name, cond):
    print(f"  [{'ok' if cond else 'FAIL'}] {name}")
    if not cond:
        FAIL.append(name)
    assert cond, name


# ---------------------------------------------------------------------------
# (i) measure-side identity for an ARBITRARY probability measure
#     use generic symbolic moments m_1..m_K
# ---------------------------------------------------------------------------
def run_A4i():
    print("\n=== A4(i): R_mu(Xi_mu(w)) = w/((1-w) M_mu(w))  [generic measure] ===")
    K = 6
    ms = symbols('m1:%d' % (K + 1))          # m1..mK free
    N = K
    # Xi(w) = w exp(sum m_ell/ell w^ell)
    ex = [Z] * (N + 1)
    for ell in range(1, N + 1):
        ex[ell] = ms[ell - 1] / ell
    E = ps_exp(ex, N)
    Xi = ps_mul([Z, ONE] + [Z] * (N - 1), E, N)
    check("Xi[0]=0, Xi[1]=1", Xi[0] == 0 and Xi[1] == 1)
    eta = ps_reversion(Xi, N)                # eta = Xi^{-1}
    # sanity: eta(Xi(w))=w
    comp = ps_compose(eta, Xi, N)
    check("eta(Xi(w))=w", comp[1] == 1 and all(simplify(comp[i]) == 0 for i in [0] + list(range(2, N + 1))))
    etap = ps_deriv(eta, N)
    one_minus_eta = ps_sub([ONE] + [Z] * N, eta, N)
    Kmu = ps_mul(etap, ps_inv(one_minus_eta, N), N)      # K_mu(u)
    Rmu = ps_mul([Z, ONE] + [Z] * (N - 1), Kmu, N)       # R_mu(u)=u K_mu
    # LHS: R_mu(Xi(w))
    lhs = ps_compose(Rmu, Xi, N)
    # RHS: w / ((1-w) M(w)),  M = 1 + sum m_ell w^ell
    M = [ONE] + [ms[ell - 1] for ell in range(1, N + 1)]
    onemw = [ONE, -ONE] + [Z] * (N - 1)
    denom = ps_mul(onemw, M, N)
    rhs = ps_mul([Z, ONE] + [Z] * (N - 1), ps_inv(denom, N), N)
    for i in range(N + 1):
        check(f"[w^{i}] LHS==RHS", simplify(lhs[i] - rhs[i]) == 0)


# ---------------------------------------------------------------------------
# symbol builders (parameterized by gamma, alphas, betas with multiplicity)
# ---------------------------------------------------------------------------
def f_expr(gamma, alphas, betas):
    e = sp.exp(-gamma * u)
    for a in alphas:
        e *= (1 - a * u)
    for b in betas:
        e /= (1 + b * u)
    return e


# ---------------------------------------------------------------------------
# (ii) K_mu = -f'/f = gamma + sum a/(1-a u) + sum b/(1+b u)  (calculus)
#      + check measure-derived K_mu equals -f'/f for a normalized symbol
# ---------------------------------------------------------------------------
def run_A4ii():
    print("\n=== A4(ii): K_mu(u) = -f'/f = partial fractions ===")
    g, a1, a2, b1 = symbols('g a1 a2 b1', positive=True)
    f = f_expr(g, [a1, a2], [b1])
    lhs = simplify(-sp.diff(f, u) / f)
    rhs = g + a1 / (1 - a1 * u) + a2 / (1 - a2 * u) + b1 / (1 + b1 * u)
    check("-f'/f = gamma + sum a/(1-a u) + sum b/(1+b u)  (symbolic)",
          simplify(lhs - rhs) == 0)

    # measure route: normalized symbol d1=1, build mu_f moments, K_mu via inverse germ
    # normalized: gamma=1/4, alpha=1/4 (mult1), beta=1/2 -> d1=1/4+1/4+1/2=1
    gg, al, be = Rat(1, 4), [Rat(1, 4)], [Rat(1, 2)]
    d1 = gg + sum(al) + sum(be)
    check("normalization d1=1", d1 == 1)
    fN = f_expr(gg, al, be)
    N = 12
    fs = series(fN, u, 0, N + 1).removeO()
    fc = [Poly(fs, u).coeff_monomial(u**n) for n in range(N + 1)]
    h = [Z] + [-fc[n] for n in range(1, N + 1)]
    chi = ps_reversion(h, N)
    # moments m_ell = [t^ell](t/h)^ell
    hbar = [h[i + 1] if i + 1 <= N else Z for i in range(N + 1)]
    toh = ps_inv(hbar, N)
    mlist = [ps_pow_int(toh, ell, N)[ell] for ell in range(1, N + 1)]
    # Xi from moments, eta=Xi^{-1}, K = eta'/(1-eta)
    ex = [Z] * (N + 1)
    for ell in range(1, N + 1):
        ex[ell] = mlist[ell - 1] / ell
    Xi = ps_mul([Z, ONE] + [Z] * (N - 1), ps_exp(ex, N), N)
    eta = ps_reversion(Xi, N)
    etap = ps_deriv(eta, N)
    Kmu = ps_mul(etap, ps_inv(ps_sub([ONE] + [Z] * N, eta, N), N), N)
    # closed form -f'/f as series (d1=1 so f_mu=f)
    Kclosed = simplify(-sp.diff(fN, u) / fN)
    Ks = series(Kclosed, u, 0, N).removeO()
    Kc = [Poly(Ks, u).coeff_monomial(u**n) for n in range(N)]
    check("measure-derived K_mu == -f'/f (series, normalized mu_f)",
          all(simplify(Kmu[i] - (Kc[i] if i < len(Kc) else Z)) == 0 for i in range(N)))


# ---------------------------------------------------------------------------
# (iii) residue quantization
# ---------------------------------------------------------------------------
def R_from_params(gamma, alphas, betas):
    K = gamma
    for a in alphas:
        K += a / (1 - a * u)
    for b in betas:
        K += b / (1 + b * u)
    return u * K


def run_A4iii():
    print("\n=== A4(iii): residue quantization  -Res R_mu / |lambda| = multiplicity ===")
    # simple distinct factors
    gamma = Rat(1, 5)
    alphas = [Rat(1, 2), Rat(1, 3)]
    betas = [Rat(1, 4)]
    R = R_from_params(gamma, alphas, betas)
    for a in set(alphas):
        m = alphas.count(a)
        lam = 1 / a
        res = sp.nsimplify(residue(R, u, lam))
        val = -res / abs(lam)
        check(f"alpha={a}: -Res/|lambda| = {m}", simplify(val - m) == 0 and val == int(val))
    for b in set(betas):
        m = betas.count(b)
        lam = -1 / b
        res = sp.nsimplify(residue(R, u, lam))
        val = -res / abs(lam)
        check(f"beta={b}: -Res/|lambda| = {m}", simplify(val - m) == 0 and val == int(val))

    # repeated factor (1-u/2)^2 : alpha=1/2 multiplicity 2
    alphas2 = [Rat(1, 2), Rat(1, 2)]
    betas2 = [Rat(1, 3), Rat(1, 3), Rat(1, 3)]   # (1+u/3)^{-3}, mult 3
    R2 = R_from_params(Rat(0), alphas2, betas2)
    lam = 2
    res = sp.nsimplify(residue(R2, u, lam))
    check("repeated alpha (mult 2): -Res/|lambda| = 2", simplify(-res / abs(lam) - 2) == 0)
    lam = -3
    res = sp.nsimplify(residue(R2, u, lam))
    check("repeated beta (mult 3): -Res/|lambda| = 3", simplify(-res / abs(lam) - 3) == 0)

    # adversarial: a NON-quantized residue (non-Edrei Pick germ) must give a non-integer.
    # K term c/(1-a u) at pole u=1/a gives -Res/|lambda| = c/a.  Choose c=3/4, a=1/2
    # so c/a = 3/2 (not in N): such a germ is Pick but NOT Edrei -> correctly rejected.
    Rbad = u * (Rat(3, 4) / (1 - u / 2))
    res = sp.nsimplify(residue(Rbad, u, 2))
    val = sp.nsimplify(-res / abs(2))
    check("non-Edrei germ: -Res/|lambda| = 3/2 (NOT in N, correctly rejected)",
          val == Rat(3, 2) and not val.is_integer)


# ---------------------------------------------------------------------------
# (iv) normalization / total mass / atoms in [-1,1]
# ---------------------------------------------------------------------------
def run_A4iv():
    print("\n=== A4(iv): K_mu(0)=1, tau total mass 1, atoms in [-1,1] ===")
    # normalized symbol
    gamma = Rat(1, 4)
    alphas = [Rat(1, 4), Rat(1, 4)]   # repeated alpha, mult 2, mass 1/2 at s=1/4
    betas = [Rat(1, 4)]               # mass 1/4 at s=-1/4
    d1 = gamma + sum(alphas) + sum(betas)
    check("d1 = gamma+sum a+sum b = 1", d1 == 1)
    R = R_from_params(gamma, alphas, betas)
    K = sp.together(R / u)
    check("K_mu(0) = d1 = 1", simplify(K.subs(u, 0) - 1) == 0)
    # tau atoms: 0 (mass gamma), s=alpha_i (mass alpha_i), s=-beta_j (mass beta_j)
    total = gamma + sum(alphas) + sum(betas)
    check("tau total mass = 1", total == 1)
    atoms = [(Rat(0), gamma)] + [(a, a) for a in alphas] + [(-b, b) for b in betas]
    # merge coincident
    from collections import defaultdict
    masses = defaultdict(lambda: Rat(0))
    for s, msq in atoms:
        masses[s] += msq
    for s, mass in masses.items():
        check(f"atom s={s} in [-1,1]", -1 <= s <= 1)
        if s != 0:
            q = mass / abs(s)
            check(f"atom s={s}: tau({s})/|s| = {q} in N", q == int(q) and q >= 1)


if __name__ == '__main__':
    run_A4i()
    run_A4ii()
    run_A4iii()
    run_A4iv()
    if FAIL:
        print("\n*** FAILURES:", FAIL)
        raise SystemExit(1)
    print("\nALL CHECKS PASSED")
