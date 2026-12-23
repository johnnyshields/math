r"""Paper appendix A (Spectral-image Schur tests) -- app:spectral-tests.

Establishes the arithmetic that `lean/EdreiRecon/Hook4.lean` formalizes:

  (1) the complete enumeration of partitions with h11(lambda) = lambda_1 + len - 1 <= 4
      -- 15 nonempty shapes, 10 rectangles and 5 others -- and the Jacobi-Trudi
      closed form of each in the reconstructed coefficients a = dhat_2, b = dhat_3,
      c = dhat_4 (eq:app-hook4-rectangles and prop:app-hook4's list);
  (2) prop:app-automatic-block's five closed forms and the two obstruction formulas
      eq:app-obstruction-3, eq:app-obstruction-111, from the Jacobi-Trudi determinant
      of eq:app-first-coefficients;
  (3) lem:app-Bernoulli's table eq:app-Bernoulli-table, both from
      eq:app-Bernoulli-coefficients d_n(t) = binom(nt, n-1)/n and from the moment
      substitution m_j = t into eq:app-first-coefficients, and the conjugation
      identity eq:app-Bernoulli-conjugation shape by shape;
  (4) whether the nine rectangle inequalities alone imply the five non-rectangular
      shapes at the endpoints a = 0 and a = 1 of prop:app-hook4's proof.  They do
      NOT: explicit witnesses are exhibited.  What does close the endpoints is the
      Hausdorff moment chain 0 <= m3 <= m2 <= m1 <= 1, m1^2 <= m2, m2^2 <= m1*m3,
      which is weaker than the paper's "mu = delta_0" identification.
"""
import itertools
import sympy as sp

a, b, c, t = sp.symbols('a b c t')
m1, m2, m3, m4, m5, w = sp.symbols('m1 m2 m3 m4 m5 w')

FAIL = []


def ck(name, cond):
    print(f"  [{'ok  ' if cond else 'FAIL'}] {name}")
    if not cond:
        FAIL.append(name)


# ---------------------------------------------------------------- Jacobi-Trudi
def schur(shape, dh):
    """S_lambda = det[d_{lambda_i - i + j}]_{i,j=1..r}, with d_0 = 1, d_j = 0 for j < 0."""
    def dd(k):
        if k < 0:
            return sp.Integer(0)
        if k == 0:
            return sp.Integer(1)
        return dh[k]
    r = len(shape)
    return sp.expand(sp.Matrix(r, r, lambda i, j: dd(shape[i] - (i + 1) + (j + 1))).det())


# ------------------------------------------------- (1) the 15-shape enumeration
print("=== (1) partitions with h11 <= 4 ===")

shapes = []
for length in range(1, 6):
    for lam in itertools.product(range(1, 6), repeat=length):
        if all(lam[i] >= lam[i + 1] for i in range(length - 1)) and lam[0] + length - 1 <= 4:
            shapes.append(list(lam))
shapes.sort(key=lambda s: (len(s), s))
print("  shapes:", shapes)
ck("exactly 2^4 - 1 = 15 nonempty shapes", len(shapes) == 15)

rect = [s for s in shapes if len(set(s)) == 1]
nonrect = [s for s in shapes if len(set(s)) > 1]
ck("10 rectangles", len(rect) == 10)
ck("5 non-rectangular shapes, matching prop:app-hook4's list",
   sorted(nonrect) == sorted([[2, 1], [3, 1], [3, 2], [2, 1, 1], [2, 2, 1]]))

# The rectangle (k^r) has h11 = k + r - 1, so the nontrivial rectangular tests of
# eq:app-hook4-rectangles are the (r,k) with r + k <= 5 other than (1,1).
dh_abc = {1: sp.Integer(1), 2: a, 3: b, 4: c}
paper_rect = {
    (1, 2): a, (2, 1): 1 - a,
    (1, 3): b, (2, 2): a**2 - b, (3, 1): 1 - 2*a + b,
    (1, 4): c, (2, 3): b**2 - a*c, (3, 2): a**3 - 2*a*b - a*c + b**2 + c,
    (4, 1): a**2 - 3*a + 2*b - c + 1,
}
ck("nine nontrivial rectangles at hook depth 4",
   sorted(paper_rect) == sorted([(r, k) for r in range(1, 5) for k in range(1, 5)
                                 if r + k <= 5 and (r, k) != (1, 1)]))
for (r, k), val in sorted(paper_rect.items()):
    got = schur([k] * r, dh_abc)
    ck(f"R_{{{r},{k}}} = {val}", sp.expand(got - val) == 0)
ck("R_{1,1} = dhat_1 = 1", schur([1], dh_abc) == 1)

paper_nonrect = {
    (2, 1): a - b,
    (3, 1): b - c,
    (3, 2): a*b - c,
    (2, 1, 1): -a**2 + a - b + c,
    (2, 2, 1): a**2 - a*b - b + c,
}
for shape, val in sorted(paper_nonrect.items()):
    got = schur(list(shape), dh_abc)
    ck(f"S_{shape} = {val}", sp.expand(got - val) == 0)

# ------------------------------------------- (2) prop:app-automatic-block
print("=== (2) prop:app-automatic-block ===")


def dhat_from_moments(ms, N):
    """eq:app-dhat: dhat_n = (-1)^{n+1}/n [w^{n-1}] exp(-n sum_{l>=1} m_l w^l / l)."""
    out = [sp.Integer(1)]
    for n in range(1, N + 1):
        expo = -n * sum(ms[l - 1] / sp.Integer(l) * w**l for l in range(1, n))
        ser = sp.series(sp.exp(expo), w, 0, n).removeO()
        out.append(sp.nsimplify(sp.Rational((-1)**(n + 1), n) * ser.coeff(w, n - 1)))
    return out


D = dhat_from_moments([m1, m2, m3, m4, m5], 6)
ck("dhat_1 = 1", sp.simplify(D[1] - 1) == 0)
ck("dhat_2 = m1", sp.simplify(D[2] - m1) == 0)
ck("dhat_3 = (3m1^2 - m2)/2", sp.simplify(D[3] - (3*m1**2 - m2)/2) == 0)
ck("dhat_4 = (8m1^3 - 6m1m2 + m3)/3", sp.simplify(D[4] - (8*m1**3 - 6*m1*m2 + m3)/3) == 0)
ck("dhat_5 = (125m1^4 - 150m1^2m2 + 40m1m3 + 15m2^2 - 6m4)/24",
   sp.simplify(D[5] - (125*m1**4 - 150*m1**2*m2 + 40*m1*m3 + 15*m2**2 - 6*m4)/24) == 0)
print("  dhat_6 =", sp.factor(sp.simplify(D[6])))

dh_m = {j: D[j] for j in range(1, 7)}
auto = {
    (1,): sp.Integer(1),
    (2,): m1,
    (1, 1): 1 - m1,
    (2, 1): (m2 - m1**2 + 2*m1*(1 - m1)) / 2,
    (2, 2): (m2 - m1**2) / 2,
}
for shape, val in sorted(auto.items(), key=lambda kv: (len(kv[0]), kv[0])):
    got = schur(list(shape), dh_m)
    ck(f"S_{shape} = {sp.simplify(val)}", sp.simplify(got - val) == 0)

ck("2 S_(3) = 3m1^2 - m2 (eq:app-obstruction-3)",
   sp.simplify(2*schur([3], dh_m) - (3*m1**2 - m2)) == 0)
ck("2 S_(1,1,1) = 2 - 4m1 + 3m1^2 - m2 (eq:app-obstruction-111)",
   sp.simplify(2*schur([1, 1, 1], dh_m) - (2 - 4*m1 + 3*m1**2 - m2)) == 0)

# ------------------------------------------------------ (3) lem:app-Bernoulli
print("=== (3) lem:app-Bernoulli ===")

# eq:app-Bernoulli-coefficients: d_n(t) = binom(nt, n-1)/n, the generalized binomial
# binom(x, k) = x(x-1)...(x-k+1)/k! written out so it is a polynomial in t.
def gen_binom(x, k):
    return sp.prod([x - i for i in range(k)]) / sp.factorial(k)


dh_bern = {n: sp.expand(gen_binom(n*t, n - 1) / n) for n in range(1, 7)}
# and the same coefficients by substituting m_j = t into eq:app-dhat
dh_sub = {n: sp.expand(sp.simplify(D[n].subs({m1: t, m2: t, m3: t, m4: t, m5: t})))
          for n in range(1, 7)}
for n in range(1, 7):
    ck(f"d_{n}(t): binom(nt,n-1)/n agrees with m_j = t in eq:app-dhat",
       sp.expand(dh_bern[n] - dh_sub[n]) == 0)
for n in range(1, 7):
    print(f"  d_{n}(t) =", sp.factor(dh_bern[n]))

bern_table = {
    (3,): t*(3*t - 1)/2,
    (4,): t*(2*t - 1)*(4*t - 1)/3,
    (3, 1): t*(1 - t)*(16*t - 5)/6,
    (3, 2): t*(1 - t)*(7*t - 2)/6,
    (3, 3): t**2*(1 - t)*(5*t - 1)/12,
}
for shape, val in sorted(bern_table.items(), key=lambda kv: (len(kv[0]), kv[0])):
    got = sp.expand(schur(list(shape), dh_bern))
    ck(f"S_{shape}(mu_t) = {sp.factor(val)}", sp.expand(got - val) == 0)
    # numeric spot checks at t = 1/2 and t = 1/4
    for tv in (sp.Rational(1, 2), sp.Rational(1, 4), sp.Rational(1, 5)):
        ck(f"  S_{shape} at t = {tv}: {sp.nsimplify(got.subs(t, tv))}",
           sp.simplify(got.subs(t, tv) - val.subs(t, tv)) == 0)

# eq:app-Bernoulli-conjugation, shape by shape over the 15 shapes with h11 <= 4
print("--- eq:app-Bernoulli-conjugation, shape by shape ---")


def conj(shape):
    return [sum(1 for x in shape if x >= j) for j in range(1, shape[0] + 1)]


for shape in shapes:
    lhs = sp.expand(schur(conj(shape), dh_bern))
    rhs = sp.expand(schur(shape, dh_bern).subs(t, 1 - t))
    ck(f"S_{conj(shape)}(mu_t) = S_{shape}(mu_{{1-t}})", sp.expand(lhs - rhs) == 0)

# the negativity intervals of cor:app-automatic-hook4, and a rational witness each
print("--- cor:app-automatic-hook4 negativity intervals ---")
intervals = {
    (3,): (0, sp.Rational(1, 3)),
    (4,): (sp.Rational(1, 4), sp.Rational(1, 2)),
    (3, 1): (0, sp.Rational(5, 16)),
    (3, 2): (0, sp.Rational(2, 7)),
    (3, 3): (0, sp.Rational(1, 5)),
}
witness = {}
for shape, (lo, hi) in sorted(intervals.items(), key=lambda kv: (len(kv[0]), kv[0])):
    expr = sp.expand(schur(list(shape), dh_bern))
    sol = sp.solve_univariate_inequality(expr < 0, t, relational=False)
    ck(f"S_{shape} < 0 exactly on {sp.Interval.open(lo, hi)} within (0,1)",
       sol.intersect(sp.Interval.open(0, 1)) == sp.Interval.open(lo, hi))
    # pick a rational witness strictly inside
    for cand in (sp.Rational(1, 5), sp.Rational(1, 3), sp.Rational(1, 4), sp.Rational(2, 7),
                 sp.Rational(1, 6), sp.Rational(1, 10)):
        if lo < cand < hi:
            witness[shape] = cand
            break
    wv = witness[shape]
    ck(f"  witness t = {wv}: S_{shape} = {sp.nsimplify(expr.subs(t, wv))} < 0",
       expr.subs(t, wv) < 0)

# ------------------------------- (4) the endpoints of prop:app-hook4's proof
print("=== (4) endpoints a = 0 and a = 1 ===")

rects = [paper_rect[k] for k in sorted(paper_rect)]
nonrects = {k: paper_nonrect[k] for k in sorted(paper_nonrect)}


def all_rects_nonneg(av, bv, cv):
    return all(r.subs({a: av, b: bv, c: cv}) >= 0 for r in rects)


# a = 0: R_{1,3} = b >= 0 and R_{2,2} = -b >= 0 force b = 0, but c is left free in [0,1].
print("  a = 0: R_{2,2} = -b and R_{1,3} = b force b = 0; the remaining rectangles give")
for (r, k), val in sorted(paper_rect.items()):
    print(f"    R_{{{r},{k}}}|_(a=0,b=0) = {sp.simplify(val.subs({a: 0, b: 0}))}")
cex0 = {a: 0, b: 0, c: sp.Rational(1, 2)}
ck("a = 0, b = 0, c = 1/2 satisfies all nine rectangle inequalities",
   all_rects_nonneg(0, 0, sp.Rational(1, 2)))
neg0 = [(k, v.subs(cex0)) for k, v in nonrects.items() if v.subs(cex0) < 0]
ck(f"...and yet violates {[k for k, _ in neg0]}: {[str(v) for _, v in neg0]}", len(neg0) > 0)

cex1 = {a: 1, b: 1, c: sp.Rational(1, 2)}
print("  a = 1: R_{2,2} = 1 - b and R_{3,1} = b - 1 force b = 1; the remaining rectangles give")
for (r, k), val in sorted(paper_rect.items()):
    print(f"    R_{{{r},{k}}}|_(a=1,b=1) = {sp.simplify(val.subs({a: 1, b: 1}))}")
ck("a = 1, b = 1, c = 1/2 satisfies all nine rectangle inequalities",
   all_rects_nonneg(1, 1, sp.Rational(1, 2)))
neg1 = [(k, v.subs(cex1)) for k, v in nonrects.items() if v.subs(cex1) < 0]
ck(f"...and yet violates {[k for k, _ in neg1]}: {[str(v) for _, v in neg1]}", len(neg1) > 0)

print("  => the rectangle inequalities alone do NOT close prop:app-hook4 at the")
print("     endpoints; the paper's measure-theoretic step there is load-bearing.")

# What does close them: the Hausdorff difference conditions through order 3, i.e.
# the ten linear functionals int p^i (1-p)^j dmu >= 0 with i + j <= 3.  These are
# strictly weaker input than the paper's identification mu = delta_0.
print("  --- the Hausdorff difference conditions through order 3 ---")
p = sp.Symbol('p')
mom = {0: sp.Integer(1), 1: m1, 2: m2, 3: m3}
hausdorff = {}
for i in range(4):
    for j in range(4 - i):
        poly = sp.expand(p**i * (1 - p)**j)
        val = sp.expand(sum(poly.coeff(p, k) * mom[k] for k in range(4)))
        hausdorff[(i, j)] = val
        print(f"    int p^{i}(1-p)^{j} dmu = {val} >= 0")
ck("ten conditions with i + j <= 3", len(hausdorff) == 10)

# At m1 = 0 they force m2 = m3 = 0; at m1 = 1 they force m2 = m3 = 1.
print("  m1 = 0:  int p^2 >= 0 with int p(1-p) = -m2 >= 0 gives m2 = 0;")
print("           int p^3 >= 0 with int p^2(1-p) = -m3 >= 0 gives m3 = 0.")
print("  m1 = 1:  int (1-p)^2 = m2 - 1 >= 0 with int p(1-p) = 1 - m2 >= 0 gives m2 = 1;")
print("           int p(1-p)^2 = m3 - 1 >= 0 with int p^2(1-p) = 1 - m3 >= 0 gives m3 = 1.")
ck("m1 = 0: int p(1-p) = m1 - m2 is -m2", sp.simplify(hausdorff[(1, 1)].subs(m1, 0) + m2) == 0)
ck("m1 = 0: int p^2(1-p) = m2 - m3 is -m3 once m2 = 0",
   sp.simplify(hausdorff[(2, 1)].subs(m2, 0) + m3) == 0)
ck("m1 = 1: int (1-p)^2 = 1 - 2m1 + m2 is m2 - 1",
   sp.simplify(hausdorff[(0, 2)].subs(m1, 1) - (m2 - 1)) == 0)
ck("m1 = 1: int p(1-p)^2 = m1 - 2m2 + m3 is m3 - 1 once m2 = 1",
   sp.simplify(hausdorff[(1, 2)].subs({m1: 1, m2: 1}) - (m3 - 1)) == 0)
ck("hence b = dhat_3 = 0 at m1 = m2 = 0",
   sp.simplify(D[3].subs({m1: 0, m2: 0})) == 0)
ck("hence c = dhat_4 = 0 at m1 = m2 = m3 = 0",
   sp.simplify(D[4].subs({m1: 0, m2: 0, m3: 0})) == 0)
ck("hence b = dhat_3 = 1 at m1 = m2 = 1",
   sp.simplify(D[3].subs({m1: 1, m2: 1})) == 1)
ck("hence c = dhat_4 = 1 at m1 = m2 = m3 = 1",
   sp.simplify(D[4].subs({m1: 1, m2: 1, m3: 1})) == 1)
ck("the Bernoulli triple (t,t,t) satisfies all ten for 0 <= t <= 1",
   all(sp.simplify(v.subs({m1: t, m2: t, m3: t}).subs(t, tv)) >= 0
       for v in hausdorff.values()
       for tv in [sp.Rational(k, 12) for k in range(13)]))
for shape, val in sorted(paper_nonrect.items()):
    ck(f"S_{shape} at (a,b,c) = (0,0,0) is {val.subs({a: 0, b: 0, c: 0})} >= 0",
       val.subs({a: 0, b: 0, c: 0}) >= 0)
for shape, val in sorted(paper_nonrect.items()):
    ck(f"S_{shape} at (a,b,c) = (1,1,1) is {val.subs({a: 1, b: 1, c: 1})} >= 0",
       val.subs({a: 1, b: 1, c: 1}) >= 0)

# ------- cor:app-automatic-hook4: a witness for each of the ten shapes outside (2,2)
print("=== cor:app-automatic-hook4: a Bernoulli witness for each shape outside (2,2) ===")
sub22 = [s for s in shapes if len(s) <= 2 and all(x <= 2 for x in s)]
ck("the shapes contained in (2,2) are exactly the paper's five",
   sorted(sub22) == sorted([[1], [2], [1, 1], [2, 1], [2, 2]]))
outside = [s for s in shapes if s not in sub22]
ck("ten shapes with h11 <= 4 outside (2,2)", len(outside) == 10)
for shape in outside:
    expr = sp.expand(schur(shape, dh_bern))
    found = None
    for num in range(1, 12):
        for den in (3, 4, 5, 6, 7, 8, 12):
            cand = sp.Rational(num, den)
            if 0 < cand < 1 and expr.subs(t, cand) < 0:
                found = cand
                break
        if found is not None:
            break
    ck(f"S_{shape}(mu_t) < 0 at t = {found}: value {sp.nsimplify(expr.subs(t, found))}",
       found is not None and expr.subs(t, found) < 0)

# ---------------------------------------------- interior chain of prop:app-hook4
print("=== interior 0 < a < 1: the paper's chain ===")
ck("eq:app-factor-211: L(a,b) - (a^2 - a + b) = (a-b)(1+b-2a)/(1-a)",
   sp.simplify((2*a*b - a**3 - b**2)/(1 - a) - (a**2 - a + b)
               - (a - b)*(1 + b - 2*a)/(1 - a)) == 0)
ck("eq:app-factor-221: L(a,b) - (ab + b - a^2) = (a^2-b)(1+b-2a)/(1-a)",
   sp.simplify((2*a*b - a**3 - b**2)/(1 - a) - (a*b + b - a**2)
               - (a**2 - b)*(1 + b - 2*a)/(1 - a)) == 0)

# ------------------------------------------------------------------- verdict
print()
if FAIL:
    print("FAILURES:")
    for f in FAIL:
        print("  -", f)
    raise SystemExit(1)
print("ALL CHECKS PASS")
