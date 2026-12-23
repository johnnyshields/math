r"""Paper section 3.5 (lem:reflection-duality, eq:Bn-reflection) and section 5.6
(eq:Pnk-reflection, eq:Tk-reflection) -- subsec:scalar-weak, subsec:riesz-Xi.

The finite-level route to eq:Tk-reflection, which is how the paper proves it.
With the Edrei reflection eq:reflection,

    f^vee(t) = 1/f(-t)          (equivalently D^vee(z) = 1/D(-z)),

which swaps {alpha_i} <-> {beta_j} and fixes gamma, the identity is three
lines of formal power series:

    A^vee(t) = e^{-gamma t} C(-t),  C^vee(t) = e^{-gamma t} A(-t)
      =>  H^vee_{1-p}(t) = e^{-gamma t} H_p(-t)
      =>  F^vee_{1-p}(t) = A(-t)/H_p(-t)

    f F_p = (1 - (1-p) F_p)/p   (formal identity)
      =>  [t^n](A/H_p) = -((1-p)/p) B_n(p)          (n >= 1)
      =>  B^vee_n(1-p) = (-1)^{n+1} ((1-p)/p) B_n(p)

    and through the dual Jacobi-Trudi form D_{n,k} = det[B_{n-i+j}]_{i,j=1}^k,

        P^vee_{n,k}(1-p) = (-1)^{k(n+1)} P_{n,k}(p).                      (*)

(*) gives mu^{f^vee}_{n,k} = (p -> 1-p)_# mu^f_{n,k} at EVERY finite level, hence
eq:Tk-reflection in the limit -- for every k, odd or even, rational or not, with
no branch tracking and no external input.

Blocks: 0 the definition; 1 the B_n identity; 2 the array identity (*) with its
sign; 3 the level-root route (i) as an independent corroboration; 4 the
conjugate-partition duality Delta^vee_{n,k} = Delta_{k,n}, which is a DIFFERENT
duality (it transposes degree and rank rather than reflecting p); 5 the terminal
collapse point.
"""

from fractions import Fraction as F

import sympy as sp

FAILURES = []


def check(name, cond, detail=""):
    print(f"  [{'ok  ' if cond else 'FAIL'}] {name}" + (f"   {detail}" if detail else ""))
    if not cond:
        FAILURES.append(name)


t, p, g = sp.symbols("t p g")


def f_expr(alphas, betas, gamma=0):
    num = sp.exp(-gamma * t)
    for a in alphas:
        num *= (1 - a * t)
    den = sp.Integer(1)
    for b in betas:
        den *= (1 + b * t)
    return num / den


def B_series(alphas, betas, N, gamma=0):
    """B_n(p) for n = 0..N from F_p = 1/(1 - p h), h = 1 - f, as exact polynomials."""
    h = sp.series(1 - f_expr(alphas, betas, gamma), t, 0, N + 1).removeO()
    hc = [sp.expand(h).coeff(t, i) for i in range(N + 1)]
    # F_p = sum_{l>=0} p^l h^l ; accumulate powers of h up to N
    Bs = [sp.Integer(0)] * (N + 1)
    Bs[0] = sp.Integer(1)
    power = [sp.Integer(1)] + [sp.Integer(0)] * N          # h^0
    for l in range(1, N + 1):
        new = [sp.Integer(0)] * (N + 1)
        for i in range(N + 1):
            if power[i] == 0:
                continue
            for j in range(1, N + 1 - i):
                if hc[j] != 0:
                    new[i + j] += power[i] * hc[j]
        power = [sp.expand(x) for x in new]
        for n in range(N + 1):
            Bs[n] += p ** l * power[n]
    return [sp.expand(b) for b in Bs]


def D_coeffs(alphas, betas, N):
    num = [F(0)] * (N + 1)
    num[0] = F(1)
    for a in alphas:
        new = [F(0)] * (N + 1)
        for i, v in enumerate(num):
            if v:
                new[i] += v
                if i + 1 <= N:
                    new[i + 1] += v * F(a)
        num = new
    for b in betas:
        new, run = [F(0)] * (N + 1), F(0)
        for i in range(N + 1):
            run = num[i] + F(b) * run
            new[i] = run
        num = new
    return num


def staircase_from_B(Bs, n, k):
    """D_{n,k} = det[B_{n-i+j}]_{i,j=1}^k (dual Jacobi-Trudi, eq:candD)."""
    M = sp.zeros(k, k)
    for i in range(1, k + 1):
        for j in range(1, k + 1):
            idx = n - i + j
            M[i - 1, j - 1] = Bs[idx] if 0 <= idx < len(Bs) else sp.Integer(0)
    return sp.expand(M.det())


def rect_minor(d, n, k):
    M = sp.zeros(n, n)
    for i in range(n):
        for j in range(n):
            m = k + j - i
            M[i, j] = sp.Rational(d[m]) if 0 <= m < len(d) else 0
    return M.det()


# ------------------------------------------------------------------ 0. definition
print("\n0. the definition the paper never gives:  f^vee(t) = 1/f(-t)")
alphas, betas = [1, 2], [1, 3]
alphas_v, betas_v = betas, alphas
check("f^vee = 1/f(-t) swaps {alpha_i} <-> {beta_j}",
      sp.simplify(1 / f_expr(alphas, betas).subs(t, -t) - f_expr(alphas_v, betas_v)) == 0,
      f"alpha={alphas}, beta={betas} -> alpha^vee={alphas_v}, beta^vee={betas_v}")
check("gamma is fixed by the reflection",
      sp.simplify(1 / f_expr(alphas, betas, g).subs(t, -t)
                  - f_expr(alphas_v, betas_v, g)) == 0)

# ------------------------------------------------------------------ 1. B_n identity
print("\n1. B^vee_n(1-p) = (-1)^{n+1} ((1-p)/p) B_n(p)   for n >= 1")
N = 9
for (al, be, ga, tag) in [([1, 2], [1, 3], 0, "rational a=b=2"),
                          ([1, 2, 3], [1, 1, 2], 0, "rational a=b=3"),
                          ([1], [2], 0, "Mobius-type a=b=1"),
                          ([1, 2], [1], sp.Rational(1, 2), "with gamma=1/2, a=2 b=1")]:
    Bs = B_series(al, be, N, ga)
    Bv = B_series(be, al, N, ga)
    ok = True
    for n in range(1, N + 1):
        lhs = sp.expand(Bv[n].subs(p, 1 - p))
        rhs = sp.expand((-1) ** (n + 1) * (1 - p) / p * Bs[n])
        if sp.simplify(sp.together(lhs - rhs)) != 0:
            ok = False
    check(f"{tag}: identity holds for n = 1..{N}", ok)

# ------------------------------------------------------------------ 2. array identity
print("\n2. P^vee_{n,k}(1-p) = (-1)^{k(n+1)} P_{n,k}(p)   (the whole of eq:Tk-reflection)")
for (al, be, ga, tag) in [([1, 2], [1, 3], 0, "a=b=2"),
                          ([1, 2, 3], [1, 1, 2], 0, "a=b=3"),
                          ([1, 2], [1], sp.Rational(1, 2), "gamma=1/2, a=2 b=1")]:
    Bs = B_series(al, be, 12, ga)
    Bv = B_series(be, al, 12, ga)
    rows, ok = [], True
    for n in range(1, 8):
        for k in range(1, min(n, 4) + 1):
            Pf = sp.cancel(staircase_from_B(Bs, n, k) / p ** k)
            Pv = sp.cancel(staircase_from_B(Bv, n, k) / p ** k)
            if sp.simplify(Pf) == 0 and sp.simplify(Pv) == 0:
                continue                                     # nonsurviving rank
            lhs = sp.expand(sp.together(Pv.subs(p, 1 - p)))
            rhs = sp.expand((-1) ** (k * (n + 1)) * Pf)
            good = sp.simplify(sp.together(lhs - rhs)) == 0
            rows.append(((n, k), good))
            if not good:
                ok = False
    check(f"{tag}: identity holds at every surviving (n,k), n<=7, k<=4", ok,
          f"{len(rows)} pairs tested")
check("consequence: mu^{f^vee}_{n,k} = (p -> 1-p)_# mu^f_{n,k} at every finite level",
      not FAILURES, "hence eq:Tk-reflection in the limit, for odd AND even k")

# ------------------------------------------------------------------ 3. level roots
print("\n3. independent corroboration: t^{f^vee}_nu(z') = - t^f_nu(1-z')")


def level_roots(al, be, zval):
    expr = sp.together((1 - f_expr(al, be)) - 1 / sp.nsimplify(zval))
    return sorted(sp.Poly(sp.expand(sp.numer(sp.simplify(expr))), t).nroots(n=30),
                  key=lambda r: (sp.re(r).evalf(), sp.im(r).evalf()))


worst = 0
for zp in [sp.Rational(3, 7), sp.Rational(5, 2), sp.Rational(-1, 3), sp.Rational(11, 5),
           sp.Rational(1, 2) + sp.I * sp.Rational(1, 3), sp.Rational(-2, 5) - sp.I]:
    lhs = level_roots(alphas_v, betas_v, zp)
    rhs = sorted([-r for r in level_roots(alphas, betas, 1 - zp)],
                 key=lambda r: (sp.re(r).evalf(), sp.im(r).evalf()))
    worst = max(worst, max(abs(complex(a) - complex(b)) for a, b in zip(lhs, rhs)))
check("level-root reflection at 6 values of z' (4 real, 2 complex)", worst < 1e-20,
      f"max discrepancy {worst:.1e}; moduli agree so the k-cluster selection commutes")

# ------------------------------------------------------------------ 4. other duality
print("\n4. a DIFFERENT duality also holds and must not be confused with it")
d_f, d_v = D_coeffs(alphas, betas, 12), D_coeffs(alphas_v, betas_v, 12)
ok, pairs = True, []
for n in range(1, 6):
    for k in range(1, 6):
        lhs, rhs = rect_minor(d_v, n, k), rect_minor(d_f, k, n)
        if sp.simplify(lhs - rhs) != 0:
            ok = False
        pairs.append((n, k, lhs))
check("Delta^vee_{n,k} = Delta_{k,n} (Jacobi-Trudi conjugation: transposes n,k)", ok,
      ", ".join(f"D^v_({n},{k})={v}" for n, k, v in pairs[:4]))

# ------------------------------------------------------------------ 5. terminal point
print("\n5. balanced terminal stratum: p_*(D^vee) = 1 - p_*(D)")
for al, be in [([1, 2, 3], [1, 1, 2]), ([1, 1, 1], [2, 1, 1]), ([2, 3, 5, 7], [1, 1, 2, 3])]:
    A, B = sp.prod(al), sp.prod(be)
    ps, psv = sp.Rational(B, A + B), sp.Rational(A, A + B)
    check(f"alpha={al}, beta={be}: p_*={ps}, p_*^vee={psv}", sp.simplify(psv - (1 - ps)) == 0)

print()
if FAILURES:
    raise SystemExit("FAILURES: " + "; ".join(FAILURES))
print("eq:Tk-reflection is an exact finite identity: no external duality required")
