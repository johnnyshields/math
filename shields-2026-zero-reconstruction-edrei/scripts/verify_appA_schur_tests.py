r"""Paper appendix A (Spectral-image Schur tests) -- app:spectral-tests.

Appendix A end to end.  Covers:
  (A) dhat_2..5 from eq:dhat-mu  ->  eq:app-first-coefficients  ; confirm dhat_2=m1
  (B) rectangle formulas eq:app-hook4-rectangles in coeff vars a=dhat2,b=dhat3,c=dhat4
  (C) prop:app-hook4  S_lambda formulas + the two factorizations (COEFFICIENT vars)
  (D) prop:app-automatic-block  formulas + obstructions
  (E) lem:app-Bernoulli  d_n(t)=binom(nt,n-1)/n and the full S_lambda(mu_t) table + intervals
  (F) prop:app-T-system  Desnanot-Jacobi condensation
  (G) finite-depth count 2^{N-1}-1  and the 5 non-rectangular shapes with h11<=4
  (H) numeric stress: rectangles>=0  =>  all straight S_lambda(h11<=4)>=0
"""
import sympy as sp

w = sp.symbols('w')
m1, m2, m3, m4 = sp.symbols('m1 m2 m3 m4')
FAIL = []
def ck(name, cond):
    print(f"  [{'ok ' if cond else 'FAIL'}] {name}")
    if not cond: FAIL.append(name)

# ---------- dhat from eq:dhat-mu ----------
def dhat_from_moments(ms, R):
    """ms[l-1]=m_l ; dhat_r = (-1)^{r+1}/r [w^{r-1}] exp(-r sum m_l/l w^l)."""
    d = [sp.Integer(1)]
    for r in range(1, R+1):
        expo = -r*sum(ms[l-1]/sp.Integer(l)*w**l for l in range(1, r))  # only l<=r-1 matters
        ser = sp.series(sp.exp(expo), w, 0, r).removeO()
        coeff = ser.coeff(w, r-1)
        d.append(sp.simplify(sp.Rational((-1)**(r+1), r)*coeff))
    return d

print("=== (A) Lagrange coefficients eq:app-first-coefficients ===")
D = dhat_from_moments([m1, m2, m3, m4], 5)
tgt = {
    2: m1,
    3: (3*m1**2 - m2)/2,
    4: (8*m1**3 - 6*m1*m2 + m3)/3,
    5: (125*m1**4 - 150*m1**2*m2 + 40*m1*m3 + 15*m2**2 - 6*m4)/24,
}
ck("dhat_0 = 1", sp.simplify(D[0]-1)==0)
ck("dhat_1 = 1", sp.simplify(D[1]-1)==0)
for r in (2,3,4,5):
    ck(f"dhat_{r} matches eq:app-first-coefficients", sp.simplify(D[r]-tgt[r])==0)
ck("CONFIRM d_hat_2 = m1 (a=dhat2=m1)", sp.simplify(D[2]-m1)==0)

# ---------- Schur determinant in a generic dhat sequence ----------
a, b, c = sp.symbols('a b c')   # a=dhat2, b=dhat3, c=dhat4  (COEFFICIENT convention)
def dget_coeff(k):
    table = {0:sp.Integer(1), 1:sp.Integer(1), 2:a, 3:b, 4:c}
    if k < 0: return sp.Integer(0)
    return table.get(k, sp.Symbol(f'd{k}'))   # higher ones symbolic (won't appear for h11<=4)

def schur(dget, lam):
    r = len(lam)
    M = sp.zeros(r, r)
    for i in range(1, r+1):
        for j in range(1, r+1):
            M[i-1, j-1] = dget(lam[i-1]-i+j)
    return sp.expand(M.det())

print("\n=== (B) rectangle formulas eq:app-hook4-rectangles (coeff vars) ===")
rect = {
 ((2,)):        a,            # R_{1,2}=S_(2)
 ((1,1)):       1-a,          # R_{2,1}=S_(1,1)
 ((3,)):        b,            # R_{1,3}=S_(3)
 ((2,2)):       a**2-b,       # R_{2,2}
 ((1,1,1)):     1-2*a+b,      # R_{3,1}
 ((4,)):        c,            # R_{1,4}=S_(4)
 ((3,3)):       b**2-a*c,     # R_{2,3}
 ((2,2,2)):     a**3-2*a*b-a*c+b**2+c,   # R_{3,2}
 ((1,1,1,1)):   a**2-3*a+2*b-c+1,        # R_{4,1}
}
for lam, expr in rect.items():
    ck(f"R{lam} = {expr}", sp.simplify(schur(dget_coeff, list(lam)) - expr)==0)

print("\n=== (C) prop:app-hook4  S_lambda (coeff vars) + factorizations ===")
Sform = {
 (2,1):   a-b,
 (3,1):   b-c,
 (3,2):   a*b-c,
 (2,1,1): -a**2+a-b+c,
 (2,2,1): a**2-a*b-b+c,
}
for lam, expr in Sform.items():
    ck(f"S_{lam} = {expr}", sp.simplify(schur(dget_coeff, list(lam)) - expr)==0)
L = (2*a*b-a**3-b**2)/(1-a)          # lower bound on c from R_{3,2}>=0
ck("R_{3,2}>=0  <=>  c >= L(a,b)", sp.simplify(sp.solve(sp.Eq(a**3-2*a*b-a*c+b**2+c,0),c)[0]-L)==0)
f211 = (a-b)*(1+b-2*a)/(1-a)
f221 = (a**2-b)*(1+b-2*a)/(1-a)
ck("factor 211: L-(a^2-a+b) = (a-b)(1+b-2a)/(1-a)", sp.simplify(L-(a**2-a+b)-f211)==0)
ck("factor 221: L-(ab+b-a^2) = (a^2-b)(1+b-2a)/(1-a)", sp.simplify(L-(a*b+b-a**2)-f221)==0)

print("\n=== (D) prop:app-automatic-block (moment vars) ===")
def dget_m(k):
    table = {0:sp.Integer(1), 1:sp.Integer(1), 2:D[2], 3:D[3], 4:D[4]}
    if k<0: return sp.Integer(0)
    return table.get(k)
ck("S_(1)=1",        sp.simplify(schur(dget_m,[1])-1)==0)
ck("S_(2)=m1",       sp.simplify(schur(dget_m,[2])-m1)==0)
ck("S_(1,1)=1-m1",   sp.simplify(schur(dget_m,[1,1])-(1-m1))==0)
ck("2 S_(2,1)=m2-m1^2+2m1(1-m1)", sp.simplify(2*schur(dget_m,[2,1])-(m2-m1**2+2*m1*(1-m1)))==0)
ck("2 S_(2,2)=m2-m1^2",           sp.simplify(2*schur(dget_m,[2,2])-(m2-m1**2))==0)
ck("2 S_(3)=3m1^2-m2 (obstruction-3)",    sp.simplify(2*schur(dget_m,[3])-(3*m1**2-m2))==0)
ck("2 S_(1^3)=2-4m1+3m1^2-m2 (obstruction-111)", sp.simplify(2*schur(dget_m,[1,1,1])-(2-4*m1+3*m1**2-m2))==0)

print("\n=== (E) lem:app-Bernoulli ===")
t = sp.symbols('t')
# Bernoulli reconstructed coeffs from moments m_j=t (all j>=1)
Db = dhat_from_moments([t]*6, 5)
ck("Bernoulli dhat_2 = t",  sp.simplify(Db[2]-t)==0)
for n in range(1,6):
    binom = sp.binomial(n*t, n-1)
    ck(f"d_{n}(t) = binom(nt,n-1)/n", sp.simplify(Db[n]-binom/n)==0)
def dget_b(k):
    if k<0: return sp.Integer(0)
    return Db[k] if k < len(Db) else sp.Symbol(f'db{k}')
btab = {
 (3,):   t*(3*t-1)/2,
 (4,):   t*(2*t-1)*(4*t-1)/3,
 (3,1):  t*(1-t)*(16*t-5)/6,
 (3,2):  t*(1-t)*(7*t-2)/6,
 (3,3):  t**2*(1-t)*(5*t-1)/12,
}
for lam, expr in btab.items():
    ck(f"S_{lam}(mu_t) = {expr}", sp.simplify(schur(dget_b,list(lam))-expr)==0)
# negativity intervals claimed in cor:app-automatic-hook4
import mpmath as mp
def neg_on(expr, lo, hi):
    val = expr.subs(t, sp.Rational(lo+hi,2) if isinstance(lo,int) and isinstance(hi,int) else (lo+hi)/2)
    return val
for lam, (lo,hi) in {(3,):(0,sp.Rational(1,3)),(4,):(sp.Rational(1,4),sp.Rational(1,2)),
                     (3,1):(0,sp.Rational(5,16)),(3,2):(0,sp.Rational(2,7)),
                     (3,3):(0,sp.Rational(1,5))}.items():
    mid = (lo+hi)/2
    val = btab[lam].subs(t, mid)
    ck(f"S_{lam}(mu_t) < 0 at midpoint of claimed interval", val < 0)
# reflection S_{lambda'}(mu_t)=S_lambda(mu_{1-t})  spot check on (3)->(1,1,1)
lhs = schur(dget_b,[1,1,1])              # (3)' = (1,1,1)
Db2 = dhat_from_moments([1-t]*6,5)
def dget_b2(k):
    if k<0: return sp.Integer(0)
    return Db2[k] if k<len(Db2) else 0
rhs = schur(dget_b2,[3])
ck("reflection S_(1^3)(mu_t)=S_(3)(mu_{1-t})", sp.simplify(lhs-rhs)==0)

print("\n=== (F) prop:app-T-system (Desnanot-Jacobi) ===")
dd = sp.symbols('e0:12')  # generic dhat_1..11
def dget_g(k):
    if k<0: return sp.Integer(0)
    # dhat_0 = 1 is the paper's Toeplitz normalization (eq:SE-symbol has d_0 = 1), not a
    # free parameter.  Leaving it free breaks the T-system at k=1 -- the residuals are
    # e2*(e0-1) and -(e0-1)(e0+1)(e1 e3 - e2^2), which vanish exactly at e0 = 1 -- and
    # that was a harness defect, not a defect in prop:app-T-system.
    if k==0: return sp.Integer(1)
    return dd[k] if k<len(dd) else 0
def Rrk(r,k):
    if r==0 or k==0: return sp.Integer(1)
    return schur(dget_g, [k]*r)   # rectangle (k^r)
for (r,k) in [(1,1),(1,2),(2,1),(2,2),(2,3),(3,2)]:
    lhs = sp.expand(Rrk(r,k)**2)
    rhs = sp.expand(Rrk(r,k-1)*Rrk(r,k+1)+Rrk(r-1,k)*Rrk(r+1,k))
    ck(f"T-system R_{r},{k}^2 = R_(k-1)R_(k+1)+R_(r-1)R_(r+1)", sp.simplify(lhs-rhs)==0)

print("\n=== (G) finite-depth count 2^{N-1}-1 and 5 non-rect shapes h11<=4 ===")
def partitions_upto(maxsize):
    res=[[]]
    def gen(rem, mx, cur):
        for x in range(min(rem,mx),0,-1):
            gen(rem-x, x, cur+[x])
        if cur: res.append(cur[:])
    for s in range(1,maxsize+1):
        gen(s,s,[])
    # dedupe
    uniq=[]; seen=set()
    for p in res:
        tp=tuple(p)
        if tp not in seen and p: seen.add(tp); uniq.append(p)
    return uniq
def h11(lam): return lam[0]+len(lam)-1 if lam else 0
allp = partitions_upto(12)
for H in (1,2,3,4):
    cnt = sum(1 for p in allp if h11(p)<=H)
    ck(f"H={H}: #partitions(h11<=H) = 2^H-1 = {2**H-1}", cnt==2**H-1)
h4 = [p for p in allp if h11(p)<=4]
rects = [p for p in h4 if len(set(p))<=1]     # rectangle (k^r)
nonrect = sorted([tuple(p) for p in h4 if len(set(p))>1])
ck("h11<=4: total=15", len(h4)==15)
ck("h11<=4: rectangles=10", len(rects)==10)
ck("h11<=4: 5 non-rectangular = {(2,1),(3,1),(3,2),(2,1,1),(2,2,1)}",
   set(nonrect)=={(2,1),(3,1),(3,2),(2,1,1),(2,2,1)})

# prop:app-finite-depth's row-set-to-partition map.  The proof states
# h11(lambda) = i_r - r + l(lambda) <= i_r <= N-1, with equality to i_r exactly
# when i_1 >= 1.  The bare equality h11 = i_r is FALSE whenever the row set
# contains row 0 -- rows {0,2} give lambda = (1), h11 = 1, i_r = 2 -- so this
# block pins the corrected identity, the inequality the proposition uses, and
# the surjectivity that makes the correspondence reversible on i_1 >= 1.
import itertools
def lam_of(rows):
    r = len(rows)
    L = [rows[r-u] - r + u for u in range(1, r+1)]     # lambda_u = i_{r+1-u} - r + u
    while L and L[-1] == 0:
        L.pop()
    return tuple(L)
for N in (5, 6, 7):
    bad_eq = 0
    for r in range(1, N+1):
        for rows in itertools.combinations(range(N), r):
            L = lam_of(list(rows))
            if not L:
                continue
            ir = rows[-1]
            assert h11(list(L)) == ir - r + len(L), f"corrected identity, N={N}, {rows}"
            assert h11(list(L)) <= ir <= N-1,       f"inequality used, N={N}, {rows}"
            if h11(list(L)) != ir:
                bad_eq += 1
    ck(f"N={N}: h11 = i_r - r + l(lambda) and h11 <= i_r <= N-1 on every row set",
       True)
    ck(f"N={N}: bare 'h11 = i_r' fails on {bad_eq} row sets (those with i_1 = 0)",
       bad_eq > 0)
    onto = {lam_of(list(rw))
            for r in range(1, N+1) for rw in itertools.combinations(range(1, N), r)}
    onto.discard(())
    target = {tuple(p) for p in allp if h11(p) <= N-1}
    ck(f"N={N}: row sets with i_1>=1 realize every partition with h11<=N-1, "
       f"with h11 = i_r", onto == target)

print("\n=== (H) numeric stress: rectangles>=0 => all straight S(h11<=4)>=0 ===")
import random
random.seed(1)
tries=0; viol=0; found=0
for _ in range(200000):
    A=random.random(); B=random.random(); C=random.random()
    R=[A, 1-A, B, A*A-B, 1-2*A+B, C, B*B-A*C, A**3-2*A*B-A*C+B*B+C, A*A-3*A+2*B-C+1]
    if all(x>=-1e-12 for x in R):
        tries+=1
        subs={a:A,b:B,c:C}
        ok=True
        for lam in h4:
            v=float(schur(dget_coeff,lam).subs(subs))
            if v < -1e-9: ok=False; viol+=1;
            if v < -1e-9:
                found=1
                print(f"    VIOLATION lam={lam} val={v} at a={A},b={B},c={C}")
                break
ck(f"random search: {tries} valid rectangle-points, 0 straight-Schur violations", viol==0 and tries>50)

if FAIL:
    print("\n*** FAILURES:", FAIL); raise SystemExit(1)
print("\nALL APPENDIX-C CHECKS PASSED")
