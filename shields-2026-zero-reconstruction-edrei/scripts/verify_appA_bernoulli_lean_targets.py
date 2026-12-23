r"""Paper appendix A, lem:app-Bernoulli -- the statements formalized in Lean.

Independent of verify_appA_schur_tests.py (E): every quantity here is rebuilt from
the transform Xi_t(w) = w (1-w)^{-t} by explicit series reversion, never from the
closed form eq:app-Bernoulli-coefficients, so the closed form is a target rather
than an input.

Checks, in the order the Lean module proves them:

  (1) eq:app-Bernoulli-functional  D_t = 1 + z D_t^t, with D_t = 1 - eta_t(-z),
      eta_t the compositional inverse of Xi_t.  Also the uniqueness recursion.
  (2) eq:app-Bernoulli-coefficients d_n(t) = binom(nt, n-1)/n, against the
      reversion and against the moment route dhat_n of eq:dhat-mu at m_j = t.
      Settles binom(nt, n-1) against the competing binom(nt+n-2, n-1).
  (3) D_t(z) * D_{1-t}(-z) = 1, and the resulting conjugation
      eq:app-Bernoulli-conjugation shape by shape over the 15 shapes h11 <= 4.
  (4) eq:app-Bernoulli-table, five entries, and the five sign intervals
      cor:app-automatic-hook4 uses.
"""
import sympy as sp

t, z, w, u = sp.symbols('t z w u')
N = 9  # series order

FAIL = []


def ck(name, cond):
    print(f"  [{'ok ' if cond else 'FAIL'}] {name}")
    if not cond:
        FAIL.append(name)


def genchoose(x, k):
    """Generalized binomial coefficient x(x-1)...(x-k+1)/k!, k a natural number."""
    num = sp.Integer(1)
    for i in range(k):
        num *= (x - i)
    return sp.expand(num / sp.factorial(k))


# ---------------------------------------------------------------- (1) reversion
print("=== (1) eq:app-Bernoulli-functional, by explicit reversion of Xi_t ===")

# Xi_t(w) = w (1-w)^{-t}, a series in w with Xi_t = w + O(w^2).
Xi = sp.series(w * (1 - w) ** (-t), w, 0, N).removeO()
Xi = sp.Poly(sp.expand(Xi), w)

# Reverse it: eta = sum_{n>=1} e_n u^n with Xi(eta(u)) = u, solved order by order.
e = [sp.Integer(0)] * (N + 1)
e[1] = sp.Integer(1)
for n in range(2, N):
    tail = sp.Symbol('tail')
    trial = sum(e[k] * u ** k for k in range(1, n)) + tail * u ** n
    comp = sp.expand(Xi.as_expr().subs(w, trial))
    comp = sp.series(comp, u, 0, n + 1).removeO()
    e[n] = sp.simplify(sp.solve(sp.Eq(sp.expand(comp).coeff(u, n), 0), tail)[0])

eta = sum(e[n] * u ** n for n in range(1, N))
ck("Xi_t(eta_t(u)) = u to order %d" % (N - 1),
   sp.simplify(sp.series(Xi.as_expr().subs(w, eta), u, 0, N).removeO() - u) == 0)

# D_t(z) = 1 - eta_t(-z)
D = sp.expand(1 - eta.subs(u, -z))
d = [sp.simplify(sp.expand(D).coeff(z, n)) for n in range(N)]
print("  d_n(t) from reversion:")
for n in range(0, 7):
    print(f"    d_{n} = {sp.factor(d[n])}")

# The sign chain, verified as an identity of series:
#   Xi_t(eta_t(-z)) = -z  with eta_t(-z) = 1 - D_t
#   (1-D_t) * (1-(1-D_t))^{-t} = -z  ->  (1-D_t) D_t^{-t} = -z  ->  D_t - 1 = z D_t^t
Dser = sum(d[n] * z ** n for n in range(N))
Dpow_t = sp.series(sp.exp(t * sp.log(Dser)), z, 0, N).removeO()
ck("(1 - D_t) * D_t^{-t} = -z  (the intermediate form)",
   sp.simplify(sp.series((1 - Dser) * sp.exp(-t * sp.log(Dser)), z, 0, N).removeO() + z) == 0)
ck("D_t = 1 + z D_t^t  to order %d  (eq:app-Bernoulli-functional)" % (N - 2),
   all(sp.simplify(sp.expand(Dser - 1 - z * Dpow_t).coeff(z, n)) == 0 for n in range(N - 1)))

# uniqueness: [z^n] of 1 + z D^t involves only [z^{<n}] D
print("--- uniqueness of the formal solution with D(0) = 1 ---")
c = sp.symbols('c1:%d' % (N + 1))
Dg = 1 + sum(c[k - 1] * z ** k for k in range(1, 6))
rhs = sp.series(1 + z * sp.exp(t * sp.log(Dg)), z, 0, 6).removeO()
ok = True
for n in range(1, 6):
    r = sp.expand(rhs).coeff(z, n)
    ok = ok and (sp.diff(r, c[n - 1]) == 0)  # [z^n] RHS free of c_n
ck("[z^n](1 + z D^t) is free of c_n for 1 <= n <= 5, so the recursion determines D", ok)


# ------------------------------------------------- (2) the closed form, settled
print("\n=== (2) eq:app-Bernoulli-coefficients: binom(nt,n-1)/n vs binom(nt+n-2,n-1)/n ===")
for n in range(1, 8):
    paper = sp.expand(genchoose(n * t, n - 1) / n)
    rival = sp.expand(genchoose(n * t + n - 2, n - 1) / n)
    ck(f"d_{n} = binom({n}t, {n-1})/{n}   [paper]", sp.simplify(d[n] - paper) == 0)
    if n >= 3:
        ck(f"d_{n} != binom({n}t+{n-2}, {n-1})/{n}  [rival is refuted]",
           sp.simplify(d[n] - rival) != 0)

print("  numerics at n = 3, t = 1/2 (the discriminating case):")
n0, t0 = 3, sp.Rational(1, 2)
print(f"    reversion            d_3(1/2) = {sp.nsimplify(d[3].subs(t, t0))}")
print(f"    binom(3t, 2)/3       -> {genchoose(n0 * t0, n0 - 1) / n0}")
print(f"    binom(3t+1, 2)/3     -> {genchoose(n0 * t0 + n0 - 2, n0 - 1) / n0}")

print("  the brief's table, n = 1..4 at t = 1/2 and t = 1/3:")
for t0 in (sp.Rational(1, 2), sp.Rational(1, 3)):
    row = [sp.nsimplify(d[n].subs(t, t0)) for n in range(1, 5)]
    print(f"    t = {t0}:  d_1..d_4 = {row}")

# cross-check against the moment route eq:dhat-mu at m_j = t for all j >= 1
print("--- cross-check against eq:dhat-mu at m_j = t ---")
dhat = [sp.Integer(1)]
for r in range(1, 8):
    expo = -r * sum(sp.Rational(1, l) * t * w ** l for l in range(1, r + 1))
    ser = sp.series(sp.exp(expo), w, 0, r).removeO()
    dhat.append(sp.simplify(sp.Rational((-1) ** (r + 1), r) * sp.expand(ser).coeff(w, r - 1)))
for n in range(1, 8):
    ck(f"dhat_{n} (moment route) = d_{n} (reversion route)", sp.simplify(dhat[n] - d[n]) == 0)

# the paper's own dhat_2..dhat_4 in the moments, specialized to m_j = t
ck("dhat_3 = (3m1^2-m2)/2 at m_j=t  gives t(3t-1)/2",
   sp.simplify(d[3] - (3 * t ** 2 - t) / 2) == 0)
ck("dhat_4 = (8m1^3-6m1m2+m3)/3 at m_j=t  gives (8t^3-6t^2+t)/3",
   sp.simplify(d[4] - (8 * t ** 3 - 6 * t ** 2 + t) / 3) == 0)


# ------------------------------------------------ (3) reflection and conjugation
print("\n=== (3) D_t(z) * D_{1-t}(-z) = 1 ===")
Dt = sum(d[n] * z ** n for n in range(N))
Dr = sum(sp.expand(d[n].subs(t, 1 - t)) * (-z) ** n for n in range(N))
prod = sp.series(sp.expand(Dt * Dr), z, 0, N).removeO()
ck("D_t(z) D_{1-t}(-z) = 1 to order %d" % (N - 1),
   all(sp.simplify(sp.expand(prod).coeff(z, n)) == (1 if n == 0 else 0) for n in range(N)))


def jt(seq, lam):
    """Jacobi-Trudi det[ d_{lam_i - i + j} ]_{i,j=1..r}."""
    r = len(lam)
    if r == 0:
        return sp.Integer(1)
    M = sp.zeros(r, r)
    for i in range(r):
        for j in range(r):
            k = lam[i] - (i + 1) + (j + 1)
            M[i, j] = seq[k] if 0 <= k < len(seq) else sp.Integer(0)
    return sp.expand(M.det())


def conj(lam):
    if not lam:
        return ()
    return tuple(sum(1 for x in lam if x > j) for j in range(lam[0]))


shapes = []
for lam1 in range(1, 5):
    for ell in range(1, 6 - lam1):
        # weakly decreasing partitions with ell parts, each in 1..lam1, first part = lam1
        def gen(rem, prev):
            if rem == 0:
                yield ()
                return
            for x in range(1, prev + 1):
                for rest in gen(rem - 1, x):
                    yield (x,) + rest
        for tail in gen(ell - 1, lam1):
            shapes.append((lam1,) + tail)
shapes = sorted(set(shapes))
print(f"  {len(shapes)} nonempty shapes with h11 = lam1 + ell - 1 <= 4: {shapes}")
assert len(shapes) == 15, len(shapes)

dt_seq = [sp.expand(x) for x in d]
d1t_seq = [sp.expand(x.subs(t, 1 - t)) for x in d]
print("--- eq:app-Bernoulli-conjugation: S_{lam'}(mu_t) = S_lam(mu_{1-t}) ---")
for lam in shapes:
    lhs = jt(dt_seq, conj(lam))
    rhs = sp.expand(jt(d1t_seq, lam))
    ck(f"lam = {lam}, lam' = {conj(lam)}", sp.simplify(lhs - rhs) == 0)


# ------------------------------------------------------------- (4) table, signs
print("\n=== (4) eq:app-Bernoulli-table ===")
table = {
    (3,):     t * (3 * t - 1) / 2,
    (4,):     t * (2 * t - 1) * (4 * t - 1) / 3,
    (3, 1):   t * (1 - t) * (16 * t - 5) / 6,
    (3, 2):   t * (1 - t) * (7 * t - 2) / 6,
    (3, 3):   t ** 2 * (1 - t) * (5 * t - 1) / 12,
}
for lam, expr in table.items():
    got = jt(dt_seq, lam)
    ck(f"S_{lam}(mu_t) = {sp.factor(expr)}", sp.simplify(got - expr) == 0)
    print(f"        Jacobi-Trudi gives {sp.factor(got)}")

print("--- numerics at two rational t per row ---")
for lam, expr in table.items():
    for t0 in (sp.Rational(1, 3), sp.Rational(2, 5)):
        a, b = sp.nsimplify(jt(dt_seq, lam).subs(t, t0)), sp.nsimplify(expr.subs(t, t0))
        ck(f"S_{lam} at t={t0}: {a} = {b}", a == b)

print("--- sign intervals used by cor:app-automatic-hook4 ---")
intervals = {
    (3,):   (sp.Integer(0), sp.Rational(1, 3)),
    (4,):   (sp.Rational(1, 4), sp.Rational(1, 2)),
    (3, 1): (sp.Integer(0), sp.Rational(5, 16)),
    (3, 2): (sp.Integer(0), sp.Rational(2, 7)),
    (3, 3): (sp.Integer(0), sp.Rational(1, 5)),
}
for lam, (a, b) in intervals.items():
    expr = table[lam]
    neg = sp.solveset(expr < 0, t, sp.Interval.open(0, 1))
    want = sp.Interval.open(a, b)
    ck(f"S_{lam} < 0 on (0,1) exactly on ({a},{b});  solveset gave {neg}", neg == want)
    mid = (a + b) / 2
    print(f"        witness t = {mid}:  S_{lam} = {sp.nsimplify(expr.subs(t, mid))}")

print("\n" + ("ALL PASS" if not FAIL else f"FAILURES ({len(FAIL)}): " + "; ".join(FAIL)))
raise SystemExit(1 if FAIL else 0)
