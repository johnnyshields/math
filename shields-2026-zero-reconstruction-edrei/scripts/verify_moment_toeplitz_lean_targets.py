r"""Paper §5 `sec:scalar-exterior` -- the statements formalized in Lean.

Targets `lean/EdreiRecon/MomentToeplitz.lean`: `thm:moment-Toeplitz`,
`prop:functor-logistic`, `cor:fugacity-reconstruction`, `prop:terminal-Xi`.

Independent of verify_moments.py, verify_functor.py, verify_fugacity_reconstruction.py
and verify_terminal_xi.py: every matrix here is rebuilt entrywise from the Lean
definitions (`shiftPow`, `momentToeplitz`, `pencil`, `pencilReduced`, `dilConj`,
`branchPoly`), so what is checked is the Lean statement rather than the paper's
displayed formula.  Where the two differ the discrepancy is the finding.

Checks, in the order the Lean module proves them:

  (1) `det_pencil` / `pow_dvd_det_pencil`: det(p T_{n,k} + (1-p) S_n^k)
      = p^k * det(pencilReduced), an identity of polynomials in a free coefficient
      sequence, hence p^k | det.  Plus the degree bound deg_p Pi <= n-k that the
      cleared form makes visible, and the column count k = #{j : j+k >= n} that
      produces the exponent.
  (2) `det_dilConj` / `det_pencil_dilate` / `pencilQuotient_dilate`: the dilation
      d_m -> c^m d_m conjugates the pencil by dilConj, fixes S_n^k, and multiplies
      both det and the quotient by c^{kn}.
  (3) `momentToeplitz_index_le` / `pencil_determined_by_moments`: the largest index
      used is n+k-1, attained at (i,j) = (0,n-1); with dhat_r depending only on
      m_s for s <= r-1 the pencil depends only on m_s for s <= n+k-2, and the bound
      is sharp.
  (4) `det_logistic_pencil` / `det_smul_one_add_smul` / `charpoly_roots_logistic`:
      det(x Id - L) det(Id + K) = det(x Id + (x-1) K) when L(Id+K) = K, and the
      spectrum of L is the logistic image lambda/(1+lambda) with multiplicity.
  (5) `eval_fugacityPoly` / `fugacityPoly_roots` / `bijOn_fugacity` /
      `fugacity_logistic`: Z(z) = det(Id + zK) = prod (1 + z lambda), its zeros are
      -1/lambda_j, and s(p) = -(1-p)/p is a bijection (0,1] -> (-inf,0] with inverse
      1/(1-z).  Settles the sign in the charpoly route, where a det(K) factor and a
      (-1)^m are both easy to get wrong.
  (6) `branchPoly_coeff_zero` / `branchPoly_coeff_top` / `branchPoly_roots_prod` /
      `frakX_div_aR`: (1-w)C(t) - A(t) has constant term -w and degree-R coefficient
      (1-w)B_* - (-1)^R A_*, so the paper's (1-w)B_* + A_* holds exactly for odd R;
      the Vieta product is Xfrak_R(w) = w/((A_*+B_*) - B_* w) and
      Xfrak_R/a_R = Xi_{delta_{p_*}}.
"""
import sympy as sp

p, w, x, z, c, t = sp.symbols('p w x z c t')

FAIL = []


def ck(name, cond):
    print(f"  [{'ok ' if cond else 'FAIL'}] {name}")
    if not cond:
        FAIL.append(name)


# ------------------------------------------------------------------ Lean defs
_DS = {}


def dfree(m):
    """A free coefficient d_m for every integer index, negative included: Lean's
    `d : Z -> R` is unconstrained, so the pencil identities must hold there."""
    m = int(m)
    if m not in _DS:
        _DS[m] = sp.Symbol(f'd_{m}' if m >= 0 else f'dn{-m}')
    return _DS[m]


def dcausal(m):
    """The paper's convention dhat_m = 0 for m < 0, used for the degree readout."""
    return sp.Integer(0) if m < 0 else dfree(m)


def shiftPow(n, k):
    """`shiftPow n k i j = if i = j + k then 1 else 0`."""
    return sp.Matrix(n, n, lambda i, j: sp.Integer(1) if i == j + k else sp.Integer(0))


def momentToeplitz(d, n, k):
    """`momentToeplitz d n k i j = d (k + j - i)`."""
    return sp.Matrix(n, n, lambda i, j: d(k + j - i))


def pencil(d, n, k, pv):
    """`pencil d n k p = p • momentToeplitz d n k + (1-p) • shiftPow n k`."""
    return pv * momentToeplitz(d, n, k) + (1 - pv) * shiftPow(n, k)


def pencilReduced(d, n, k, pv):
    """`pencilReduced ... i j = if j + k < n then pencil ... i j else momentToeplitz ... i j`."""
    P = pencil(d, n, k, pv)
    T = momentToeplitz(d, n, k)
    return sp.Matrix(n, n, lambda i, j: P[i, j] if j + k < n else T[i, j])


def det(M):
    return sp.expand(M.det(method='berkowitz'))


CASES = [(2, 1), (3, 1), (3, 2), (4, 1), (4, 3), (5, 3)]

# ---------------------------------------------------- (1) det_pencil, p^k | det
print("=== (1) det_pencil:  det(pencil) = p^k * pencilQuotient ===")
for n, k in CASES:
    lhs = det(pencil(dfree, n, k, p))
    rhs = sp.expand(p**k * det(pencilReduced(dfree, n, k, p)))
    ck(f"(n,k)=({n},{k}): det(p T + (1-p) S^k) = p^{k} * det(pencilReduced), free d_m",
       sp.expand(lhs - rhs) == 0)
    ck(f"(n,k)=({n},{k}): p^{k} | det  (quotient exact in QQ[p, d])",
       sp.simplify(sp.cancel(lhs / p**k) - det(pencilReduced(dfree, n, k, p))) == 0)

print("--- the exponent is the number of columns S_n^k kills ---")
for n, k in CASES:
    zero_cols = [j for j in range(n) if all(shiftPow(n, k)[i, j] == 0 for i in range(n))]
    ck(f"(n,k)=({n},{k}): S^k has exactly {k} zero columns, at j = {zero_cols}",
       len(zero_cols) == k and zero_cols == [j for j in range(n) if j + k >= n])
    ck(f"(n,k)=({n},{k}): rank S^k = n-k = {n-k}", shiftPow(n, k).rank() == n - k)

print("--- deg_p of the quotient is at most n-k (the cleared form's k columns are p-free) ---")
for n, k in CASES:
    q_free = sp.Poly(det(pencilReduced(dfree, n, k, p)), p)
    ck(f"(n,k)=({n},{k}): deg_p Pi = {q_free.degree()} <= n-k = {n-k}, free d_m",
       q_free.degree() <= n - k)
    q_caus = sp.Poly(det(pencilReduced(dcausal, n, k, p)), p)
    print(f"        under dhat_m = 0 (m<0):  deg_p Pi = {q_caus.degree()}")

print("--- the (2,1) quotient in full ---")
print(f"        Pi_{{2,1}}(p) = {sp.factor(det(pencilReduced(dcausal, 2, 1, p)))}")

# --------------------------------------------------- (2) dilation invariance
print("\n=== (2) det_dilConj / det_pencil_dilate:  the exponent is c^{kn} ===")


def dilate(d):
    """`dilate c d m = c^m * d m`."""
    return lambda m: c**int(m) * d(m)


def dilConj(k, M):
    """`dilConj c k M i j = c^(k+j-i) * M i j`."""
    n = M.shape[0]
    return sp.Matrix(n, n, lambda i, j: c**(k + j - i) * M[i, j])


for n, k in [(2, 1), (3, 1), (3, 2), (4, 1), (4, 3), (5, 2)]:
    T = momentToeplitz(dfree, n, k)
    ck(f"(n,k)=({n},{k}): momentToeplitz_dilate, T[c^m d] = dilConj c k T[d]",
       sp.simplify(momentToeplitz(dilate(dfree), n, k) - dilConj(k, T)) == sp.zeros(n, n))
    ck(f"(n,k)=({n},{k}): shiftPow_dilConj, dilConj c k S^k = S^k",
       sp.simplify(dilConj(k, shiftPow(n, k)) - shiftPow(n, k)) == sp.zeros(n, n))
    ck(f"(n,k)=({n},{k}): det_dilConj, det(dilConj c k T) = c^{{{k*n}}} det T",
       sp.simplify(sp.factor(det(dilConj(k, T))) - c**(k * n) * det(T)) == 0)
    lhs = det(pencil(dilate(dfree), n, k, p))
    rhs = sp.expand(c**(k * n) * det(pencil(dfree, n, k, p)))
    ck(f"(n,k)=({n},{k}): det_pencil_dilate, det = c^{{{k*n}}} * det", sp.simplify(lhs - rhs) == 0)
    lq = det(pencilReduced(dilate(dfree), n, k, p))
    rq = sp.expand(c**(k * n) * det(pencilReduced(dfree, n, k, p)))
    ck(f"(n,k)=({n},{k}): pencilQuotient_dilate, Pi = c^{{{k*n}}} * Pi", sp.simplify(lq - rq) == 0)

print("--- the conjugation factorizes as c^k diag(c^{-i}) . diag(c^{j}), reciprocal determinants ---")
for n, k in [(3, 2), (4, 3)]:
    Dl = sp.diag(*[c**(-i) for i in range(n)])
    Dr = sp.diag(*[c**j for j in range(n)])
    T = momentToeplitz(dfree, n, k)
    ck(f"(n,k)=({n},{k}): dilConj c k T = c^k Dl T Dr",
       sp.simplify(dilConj(k, T) - c**k * Dl * T * Dr) == sp.zeros(n, n))
    ck(f"(n,k)=({n},{k}): det(Dl) det(Dr) = 1", sp.simplify(Dl.det() * Dr.det() - 1) == 0)
    ck(f"(n,k)=({n},{k}): the whole factor is (c^k)^n = c^{{{k*n}}}",
       sp.simplify(c**(k * n) - (c**k)**n) == 0)

print("--- c is a unit, so dilation kills no zero and creates none ---")
n, k = 3, 2
q = det(pencilReduced(dcausal, n, k, p))
qd = det(pencilReduced(lambda m: c**int(m) * dcausal(m), n, k, p))
ck("pencilQuotient_dilate_eq_zero_iff at (3,2): the two quotients have the same p-roots",
   set(sp.roots(sp.Poly(sp.simplify(qd / c**(k * n)), p)).keys())
   == set(sp.roots(sp.Poly(q, p)).keys()))

# ----------------------------------------------------- (3) the moment count
print("\n=== (3) momentToeplitz_index_le / pencil_determined_by_moments ===")
for n, k in CASES + [(5, 3)]:
    idx = [k + j - i for i in range(n) for j in range(n)]
    ck(f"(n,k)=({n},{k}): max index = {max(idx)} = n+k-1, min = {min(idx)} = k-n+1",
       max(idx) == n + k - 1 and min(idx) == k - n + 1)
    ck(f"(n,k)=({n},{k}): the max is attained at (i,j) = (0,{n-1})", k + (n - 1) - 0 == n + k - 1)

print("--- the moment bookkeeping: dhat_r uses m_s for s <= r-1, so the pencil stops at m_{n+k-2} ---")
ms = sp.symbols('m0:12')


def dhat(mvec, r):
    """A stand-in for `prop:app-Lagrange-coefficients`' dependence: dhat_r is a
    function of m_0..m_{r-1} only, which is the `hdhat` hypothesis of the Lean
    theorem.  Nondegenerate weights so nothing cancels by accident."""
    r = int(r)
    if r <= 0:
        return sp.Integer(1)
    return sp.Integer(1) + sum((s + 1) * mvec[s] for s in range(min(r, len(mvec))))


for n, k in [(3, 2), (4, 1), (4, 3)]:
    top = n + k - 1          # highest coefficient index used
    last_m = n + k - 2       # highest moment reached
    base = det(pencil(lambda m: dhat(ms, m), n, k, p))
    bumped_hi = base.subs(ms[top], ms[top] + 1)          # m_{n+k-1}: must not matter
    bumped_lo = base.subs(ms[last_m], ms[last_m] + 1)    # m_{n+k-2}: must matter
    ck(f"(n,k)=({n},{k}): pencil is independent of m_{{{top}}} = m_{{n+k-1}}",
       sp.expand(base - bumped_hi) == 0)
    ck(f"(n,k)=({n},{k}): pencil does depend on m_{{{last_m}}} = m_{{n+k-2}} (bound is sharp)",
       sp.expand(base - bumped_lo) != 0)

# ------------------------------------------------------------- (4) logistic
print("\n=== (4) prop:functor-logistic ===")
K2 = sp.Matrix([[2, 1], [sp.Rational(1, 2), 3]])
K3 = sp.Matrix([[2, 1, 0], [sp.Rational(1, 2), 3, 1], [0, sp.Rational(1, 3), 4]])
I2, I3 = sp.eye(2), sp.eye(3)

for lbl, K, I in [("2x2", K2, I2), ("3x3", K3, I3)]:
    m = K.shape[0]
    L = sp.simplify(K * (I + K).inv())
    ck(f"{lbl}: logistic_mul, L (Id+K) = K", sp.simplify(L * (I + K) - K) == sp.zeros(m, m))
    ck(f"{lbl}: logistic_eq_one_sub, L = Id - (Id+K)^-1",
       sp.simplify(L - (I - (I + K).inv())) == sp.zeros(m, m))
    ck(f"{lbl}: logistic_comm, L K = K L", sp.simplify(L * K - K * L) == sp.zeros(m, m))
    ck(f"{lbl}: logistic_pencil, (x Id - L)(Id + K) = x Id + (x-1) K",
       sp.simplify((x * I - L) * (I + K) - (x * I + (x - 1) * K)) == sp.zeros(m, m))
    ck(f"{lbl}: det_logistic_pencil, det(x Id - L) det(Id+K) = det(x Id + (x-1) K)",
       sp.simplify(sp.expand((x * I - L).det() * (I + K).det() - (x * I + (x - 1) * K).det())) == 0)

# a fully symbolic 2x2 K, so nothing rests on the numeric sample
a11, a12, a21, a22 = sp.symbols('a11 a12 a21 a22')
Ks = sp.Matrix([[a11, a12], [a21, a22]])
Ls = sp.simplify(Ks * (I2 + Ks).inv())
ck("symbolic 2x2: det_logistic_pencil holds identically",
   sp.simplify(sp.expand((x * I2 - Ls).det() * (I2 + Ks).det() - (x * I2 + (x - 1) * Ks).det())) == 0)

print("--- det_smul_one_add_smul: det(a Id + b K) = prod (a + b lambda) ---")
aa, bb = sp.symbols('aa bb')
Tsym = sp.Symbol('T')


def prod_over_spectrum(K, g):
    """prod_j g(lambda_j) over the roots of chi_K with multiplicity, computed exactly
    as Res_T(chi_K(Tsym), g(Tsym)): chi_K is monic, so the resultant is that product with
    no leading-coefficient correction.  Avoids expanding CRootOf radicals, which
    sympy cannot reduce past degree 2."""
    return sp.expand(sp.resultant(sp.Poly(K.charpoly(Tsym), Tsym).as_expr(), g, Tsym))


# a full 3x3 with rational spectrum {1,2,4}, so the literal product over roots is
# also formable and the resultant route is cross-checked against it
K3r = sp.Matrix([[sp.Rational(5, 2), sp.Rational(-3, 2), sp.Rational(3, 2)],
                 [sp.Rational(-1, 2), sp.Rational(3, 2), sp.Rational(1, 2)],
                 [1, -1, 3]])
ck("K3r has spectrum {1,2,4} with multiplicity one each",
   sp.Poly(K3r.charpoly(Tsym), Tsym).all_roots() == [sp.Integer(1), sp.Integer(2), sp.Integer(4)])

for lbl, K, I in [("2x2", K2, I2), ("3x3", K3, I3), ("3x3 rational spec", K3r, I3)]:
    lhs = sp.expand((aa * I + bb * K).det())
    ck(f"{lbl}: det(aa Id + bb K) = prod (aa + bb lambda) [product by resultant]",
       sp.simplify(lhs - prod_over_spectrum(K, aa + bb * Tsym)) == 0)

lam3r = sp.Poly(K3r.charpoly(Tsym), Tsym).all_roots()
ck("3x3 rational spec: the literal product prod (aa + bb lambda) agrees, with multiplicity",
   sp.expand((aa * I3 + bb * K3r).det() - sp.prod([aa + bb * l for l in lam3r])) == 0)

print("--- charpoly_logistic_mul / charpoly_roots_logistic on K = [[2,1],[1/2,3]] ---")
lam2 = sp.Poly(K2.charpoly(sp.Symbol('Tsym')), sp.Symbol('Tsym')).all_roots()
L2 = sp.simplify(K2 * (I2 + K2).inv())
mu2 = sp.Poly(L2.charpoly(sp.Symbol('Tsym')), sp.Symbol('Tsym')).all_roots()
print(f"        spec K = {[sp.nsimplify(sp.radsimp(l)) for l in lam2]}")
print(f"        L       = {L2.tolist()}")
print(f"        spec L  = {[sp.nsimplify(sp.radsimp(l)) for l in mu2]}")
ck("charpoly_logistic_mul: chi_L * det(Id+K) = prod ((1+lambda) X - lambda)",
   sp.simplify(sp.expand(sp.expand((x * I2 - L2).det()) * (I2 + K2).det()
                         - sp.prod([(1 + l) * x - l for l in lam2]))) == 0)
ck("det_one_add_eq_prod: det(Id+K) = prod (1+lambda)",
   sp.simplify((I2 + K2).det() - sp.prod([1 + l for l in lam2])) == 0)
ck("charpoly_roots_logistic: spec L = { lambda/(1+lambda) }, as multisets",
   sorted([sp.nsimplify(sp.radsimp(v)) for v in mu2], key=sp.default_sort_key)
   == sorted([sp.nsimplify(sp.radsimp(l / (1 + l))) for l in lam2], key=sp.default_sort_key))
ck("L2 is the stated matrix [[15/23,2/23],[1/23,17/23]]",
   L2 == sp.Matrix([[sp.Rational(15, 23), sp.Rational(2, 23)],
                    [sp.Rational(1, 23), sp.Rational(17, 23)]]))

# ------------------------------------------------------------- (5) fugacity
print("\n=== (5) cor:fugacity-reconstruction ===")
for lbl, K, I in [("2x2", K2, I2), ("3x3", K3, I3), ("3x3 rational spec", K3r, I3)]:
    m = K.shape[0]
    Zdet = sp.expand((I + z * K).det())
    ck(f"{lbl}: eval_fugacityPoly, det(Id + zK) = prod (1 + z lambda) [by resultant]",
       sp.simplify(Zdet - prod_over_spectrum(K, 1 + z * Tsym)) == 0)
    ck(f"{lbl}: fugacityPoly_ne_zero, Z(0) = det Id = 1 unconditionally",
       Zdet.subs(z, 0) == 1)
    # the charpoly route, and the two ways to get its normalization wrong
    chi = sp.Poly(K.charpoly(Tsym), Tsym).as_expr()
    good = sp.simplify(Zdet - sp.expand((-1)**m * z**m * chi.subs(Tsym, -1 / z)))
    bad = sp.simplify(Zdet - sp.expand(z**m * K.det() * chi.subs(Tsym, -1 / z)))
    ck(f"{lbl}: det(Id+zK) = (-1)^{m} z^{m} chi_K(-1/z)   [the correct normalization]", good == 0)
    ck(f"{lbl}: det(Id+zK) != z^{m} det(K) chi_K(-1/z)    [refutes the det(K) form]", bad != 0)

ck("3x3 rational spec: the literal product prod (1 + z lambda) agrees, with multiplicity",
   sp.expand((I3 + z * K3r).det() - sp.prod([1 + z * l for l in lam3r])) == 0)
ck("3x3 rational spec: zeros of Z are -1/lambda = {-1, -1/2, -1/4}",
   sorted(sp.Poly(sp.expand((I3 + z * K3r).det()), z).all_roots(), key=sp.default_sort_key)
   == sorted([-sp.Rational(1, l) for l in lam3r], key=sp.default_sort_key))

print("--- fugacityPoly_roots: zeros of Z are -1/lambda_j ---")
Z2 = sp.expand((I2 + z * K2).det())
print(f"        Z(z) = {Z2}")
zr = sorted([sp.nsimplify(sp.radsimp(r)) for r in sp.Poly(Z2, z).all_roots()], key=sp.default_sort_key)
inv = sorted([sp.nsimplify(sp.radsimp(-1 / l)) for l in lam2], key=sp.default_sort_key)
print(f"        roots Z = {zr}")
print(f"        -1/lam  = {inv}")
ck("roots of Z(z) = { -1/lambda_j }, with multiplicity", zr == inv)
ck("K2 invertible (det = 11/2), which is what fugacityPoly_roots needs",
   K2.det() == sp.Rational(11, 2))

print("--- the fugacity coordinate s(p) = -(1-p)/p ---")
s = -(1 - p) / p
sinv = 1 / (1 - z)
ck("fugacity_eq: s(p) = 1 - 1/p", sp.simplify(s - (1 - 1 / p)) == 0)
ck("s'(p) = 1/p^2 > 0, so strictMonoOn on (0,inf)", sp.simplify(sp.diff(s, p) - 1 / p**2) == 0)
ck("s(1) = 0", s.subs(p, 1) == 0)
ck("s(p) -> -oo as p -> 0+", sp.limit(s, p, 0, '+') == -sp.oo)
ck("fugacityInv_fugacity: 1/(1 - s(p)) = p", sp.simplify(sinv.subs(z, s) - p) == 0)
ck("fugacity_fugacityInv: s(1/(1-z)) = z", sp.simplify(s.subs(p, sinv) - z) == 0)
lsym = sp.Symbol('lam')
ck("fugacity_logistic: s(lambda/(1+lambda)) = -1/lambda",
   sp.simplify(s.subs(p, lsym / (1 + lsym)) - (-1 / lsym)) == 0)
ck("bijOn_fugacity endpoints: s maps (0,1] onto (-oo,0]",
   s.subs(p, 1) == 0 and sp.limit(s, p, 0, '+') == -sp.oo
   and all(sp.simplify(sinv.subs(z, zv)) > 0 and sp.simplify(sinv.subs(z, zv)) <= 1
           for zv in [0, -sp.Rational(1, 2), -1, -10, -1000]))
ck("the fugacity image of spec L is the fugacity zero set (the two routes agree)",
   sorted([sp.nsimplify(sp.radsimp(s.subs(p, v))) for v in mu2], key=sp.default_sort_key) == inv)

# ------------------------------------------------------------ (6) prop:terminal-Xi
print("\n=== (6) prop:terminal-Xi ===")


def branch_data(R):
    al = sp.symbols(f'al1:{R+1}', positive=True)
    be = sp.symbols(f'be1:{R+1}', positive=True)
    A = sp.prod([1 - al[i] * t for i in range(R)])
    C = sp.prod([1 + be[j] * t for j in range(R)])
    return al, be, sp.expand((1 - w) * C - A)


for R in [1, 2, 3, 5]:
    al, be, F = branch_data(R)
    P = sp.Poly(F, t)
    Aprod = sp.prod(al)
    Bprod = sp.prod(be)
    ck(f"R={R}: branchPoly_coeff_zero, constant term = -w", sp.simplify(P.coeff_monomial(1) + w) == 0)
    top = sp.expand(P.coeff_monomial(t**R))
    ck(f"R={R}: branchPoly_coeff_top, [t^{R}] = (1-w) B_* - (-1)^{R} A_*",
       sp.simplify(top - ((1 - w) * Bprod - (-1)**R * Aprod)) == 0)
    odd_form = sp.simplify(top - ((1 - w) * Bprod + Aprod))
    if R % 2 == 1:
        ck(f"R={R} (odd): the paper's (1-w) B_* + A_* is the same coefficient", odd_form == 0)
    else:
        ck(f"R={R} (even): the paper's (1-w) B_* + A_* is NOT the coefficient "
           f"(it is (1-w) B_* - A_*); the odd-R hypothesis is load-bearing",
           odd_form != 0 and sp.simplify(top - ((1 - w) * Bprod - Aprod)) == 0)

print("--- branchPoly_roots_prod: Vieta product for odd R, symbolically ---")
for R in [1, 3]:
    al, be, F = branch_data(R)
    P = sp.Poly(F, t)
    Aprod, Bprod = sp.prod(al), sp.prod(be)
    vieta = sp.simplify((-1)**R * P.coeff_monomial(1) / P.coeff_monomial(t**R))
    frakX = w / ((Aprod + Bprod) - Bprod * w)
    ck(f"R={R}: prod of roots = Xfrak_R(w) = w/((A_*+B_*) - B_* w)",
       sp.simplify(sp.together(vieta - frakX)) == 0)

print("--- the R=3 numeric instance, three routes to the product ---")
alv, bev, wv = (1, 2, 3), (1, 1, 2), sp.Rational(1, 5)
A3 = sp.prod([1 - a * t for a in alv])
C3 = sp.prod([1 + b * t for b in bev])
F3 = sp.expand((1 - wv) * C3 - A3)
Aq, Bq = sp.prod(alv), sp.prod(bev)
print(f"        branch polynomial = {sp.nsimplify(F3)}")
print(f"        A_* = {Aq}, B_* = {Bq}, p_* = {sp.Rational(Bq, Aq + Bq)}")
pred = sp.Rational(1, 1) * wv / ((Aq + Bq) - Bq * wv)
P3 = sp.Poly(F3, t)
vieta3 = sp.simplify((-1)**3 * P3.coeff_monomial(1) / P3.coeff_monomial(t**3))
roots3 = sp.prod(P3.all_roots())
print(f"        Xfrak_3(1/5) predicted = {pred}, Vieta = {vieta3}, root product = "
      f"{sp.nsimplify(sp.radsimp(roots3))}")
ck("R=3 numeric: predicted = Vieta", sp.simplify(pred - vieta3) == 0)
ck("R=3 numeric: predicted = actual product of all 3 branches",
   sp.simplify(sp.nsimplify(sp.radsimp(roots3)) - pred) == 0)
ck("R=3 numeric: constant term is -w = -1/5", P3.coeff_monomial(1) == -wv)
ck("R=3 numeric: leading coefficient is (1-w) B_* + A_* = 38/5",
   sp.simplify(P3.coeff_monomial(t**3) - ((1 - wv) * Bq + Aq)) == 0)

print("--- frakX_div_aR: Xfrak_R / a_R = Xi_{delta_{p_*}} ---")
As, Bs = sp.symbols('A_star B_star', positive=True)
frakX = w / ((As + Bs) - Bs * w)
aR = 1 / (As + Bs)
pstar = Bs / (As + Bs)
xiDirac = w / (1 - pstar * w)
ck("frakX_div_aR: Xfrak_R(w)/a_R = w/(1 - p_* w) symbolically in A_*, B_*",
   sp.simplify(sp.together(frakX / aR - xiDirac)) == 0)
ck("frakX_eq_aR_mul_xiDirac: Xfrak_R = a_R * Xi_{delta_{p_*}}",
   sp.simplify(sp.together(frakX - aR * xiDirac)) == 0)
ck("a_R is the normalizing constant: lim_{w->0} Xfrak_R(w)/w = 1/(A_*+B_*)",
   sp.simplify(sp.limit(frakX / w, w, 0) - aR) == 0)
ck("p_* = B_*/(A_*+B_*) matches prop:no-Markov's p_*(D) = prod beta / (prod alpha + prod beta)",
   sp.simplify(pstar - Bs / (As + Bs)) == 0)

print("\n" + ("ALL PASS" if not FAIL else f"FAILURES ({len(FAIL)}): " + "; ".join(FAIL)))
raise SystemExit(1 if FAIL else 0)
