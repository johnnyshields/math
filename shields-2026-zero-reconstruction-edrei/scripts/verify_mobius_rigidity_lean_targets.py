r"""Paper section 2.3 (`thm:mobius-rigidity`), section 2.1 (`eq:candD`, `eq:pencil-matrix`),
section 3.3 (`cor:variance-defect`) -- the statements formalized in Lean.

Independent of `lean/EdreiRecon/MobiusRigidity.lean`: every matrix here is rebuilt
entrywise from the Lean definitions

    momentToeplitz d n k  (i,j) = d(k + j - i)
    shiftPow n k          (i,j) = 1 if i = j + k else 0
    mixedStaircase d q n        = momentToeplitz d n 2 + q * shiftPow n 2
    pencil d n k p              = p * momentToeplitz d n k + (1-p) * shiftPow n k

and every determinant is taken by sympy over a free coefficient sequence, never from a
displayed formula.  The general-`n` leading coefficient is the claim under test, so it
is computed by brute-force determinant expansion at each `n` and compared against
`d_n^2 - d_{n-1}d_{n+1}` rather than derived from it.

Checks:

  (1) `natDegree_mixedStaircasePoly_le`: deg_q det(T_{n,2} + q S_n^2) <= n - 2, and the
      bound is attained for a generic sequence, so the summation range of the paper's
      expansion Sum_{r=0}^{n-2} a_{n,r} q^r is exact rather than merely sufficient.
  (2) `coeff_zero_mixedStaircasePoly`: a_{n,0} = Delta_{n,2} = det T_{n,2}.
  (3) `coeff_mixedStaircasePoly_top`: a_{n,n-2} = d_n^2 - d_{n-1}d_{n+1}, for n = 2..8.
      The sign is settled, not assumed: the opposite sign is refuted at every n >= 3
      where the two differ.
  (4) `det_mixedStaircase_two/_three/_four`: the three displayed expansions, with the
      two 3x3 minors of the n = 4 linear coefficient exactly as the Lean states them.
  (5) `mobiusSeries_mul_eq`: (1 - beta z) * Sum_m d_m z^m = 1 + alpha z for
      d_0 = 1, d_m = beta^{m-1}(alpha+beta), the certificate that `mobiusCoeff` is the
      expansion of D(z) = (1+alpha z)/(1-beta z).
  (6) `mobius_hook_eq_zero`, `mobiusCoeff_hook`: d_2^2 - d_1 d_3 = 0, and
      d_m^2 = d_{m-1}d_{m+1} for m >= 2.  The restriction m >= 2 is load-bearing: at
      m = 1 the identity fails, so `thm:mobius-rigidity`(1) sits at the first index
      where the Hankel degenerates.
  (7) `det_mixedStaircase_mobius`, `det_pencil_two_mobius`, `toeplitzMinor_two_mobius`:
      the mixed staircase, the pencil of `eq:pencil-matrix`, and Delta_{n,2} all vanish
      identically on the Moebius family, for n = 2..7.  The hypothesis n >= 2 is load-
      bearing: at n = 1 the determinant is d_2 = beta(alpha+beta), not zero.
  (8) `mobius_variance_eq_zero`: the limiting variance 2(d_2^2 - d_1d_3)/d_1^4 of
      `cor:variance-defect` is zero on the family, which is what
      `XiTransform.variance_defect_field` consumes.
"""
import sympy as sp

FAIL = []


def ck(name, cond):
    print(f"  [{'ok ' if cond else 'FAIL'}] {name}")
    if not cond:
        FAIL.append(name)


q, p, z = sp.symbols('q p z')
alpha, beta = sp.symbols('alpha beta')

# A free coefficient sequence d : Z -> R, supported on N, indices reached below.
NMAX = 14
dsym = {m: sp.Symbol(f'd{m}') for m in range(0, NMAX + 1)}


def dfree(m):
    """Free sequence, extended by zero to the negative indices (eq:SE-symbol)."""
    return dsym[m] if m >= 0 else sp.Integer(0)


def moment_toeplitz(d, n, k):
    """Lean `momentToeplitz d n k`: entry (i,j) = d(k + j - i).  This is T_{n,k}."""
    return sp.Matrix(n, n, lambda i, j: d(k + j - i))


def shift_pow(n, k):
    """Lean `shiftPow n k`: entry (i,j) = 1 exactly when i = j + k.  This is S_n^k."""
    return sp.Matrix(n, n, lambda i, j: sp.Integer(1) if i == j + k else sp.Integer(0))


def mixed_staircase(d, qv, n):
    """Lean `mixedStaircase d q n` = T_{n,2} + q S_n^2."""
    return moment_toeplitz(d, n, 2) + qv * shift_pow(n, 2)


def pencil(d, n, k, pv):
    """Lean `pencil d n k p` = p T_{n,k} + (1-p) S_n^k, the matrix of eq:pencil-matrix."""
    return pv * moment_toeplitz(d, n, k) + (1 - pv) * shift_pow(n, k)


print("--- (1) natDegree_mixedStaircasePoly_le: deg_q <= n-2, and attained ---")
polys = {}
for n in range(2, 9):
    det = sp.expand(mixed_staircase(dfree, q, n).det(method='berkowitz'))
    polys[n] = sp.Poly(det, q)
    ck(f"n={n}: deg_q det(T_(n,2) + q S_n^2) = n-2 = {n - 2}", polys[n].degree() == n - 2)

print("--- (2) coeff_zero_mixedStaircasePoly: a_(n,0) = Delta_(n,2) ---")
for n in range(2, 9):
    delta = sp.expand(moment_toeplitz(dfree, n, 2).det(method='berkowitz'))
    ck(f"n={n}: constant term equals det T_(n,2)",
       sp.expand(polys[n].coeff_monomial(1) - delta) == 0)

print("--- (3) coeff_mixedStaircasePoly_top: a_(n,n-2) = d_n^2 - d_(n-1) d_(n+1) ---")
for n in range(2, 9):
    top = polys[n].coeff_monomial(q ** (n - 2)) if n > 2 else polys[n].coeff_monomial(1)
    hook = dfree(n) * dfree(n) - dfree(n - 1) * dfree(n + 1)
    ck(f"n={n}: leading coefficient is the Hankel d_{n}^2 - d_{n-1} d_{n+1}",
       sp.expand(top - hook) == 0)
    # The sign is settled rather than assumed.
    ck(f"n={n}: the opposite sign is refuted", sp.expand(top + hook) != 0)

print("--- (4) det_mixedStaircase_two/_three/_four: the displayed expansions ---")
d = dfree
ck("n=2: det = d_2 d_2 - d_1 d_3, constant in q",
   sp.expand(mixed_staircase(d, q, 2).det() - (d(2) * d(2) - d(1) * d(3))) == 0)

three = moment_toeplitz(d, 3, 2).det() + q * (d(3) * d(3) - d(2) * d(4))
ck("n=3: det = Delta_(3,2) + q (d_3^2 - d_2 d_4)",
   sp.expand(mixed_staircase(d, q, 3).det() - three) == 0)

m41 = sp.Matrix([[d(3), d(4), d(5)], [d(2), d(3), d(4)], [d(0), d(1), d(2)]])
m42 = sp.Matrix([[d(2), d(4), d(5)], [d(1), d(3), d(4)], [d(0), d(2), d(3)]])
four = (moment_toeplitz(d, 4, 2).det()
        + q * (m41.det() + m42.det())
        + q ** 2 * (d(4) * d(4) - d(3) * d(5)))
ck("n=4: det = Delta_(4,2) + q (M1 + M2) + q^2 (d_4^2 - d_3 d_5), Lean's two 3x3 minors",
   sp.expand(mixed_staircase(d, q, 4).det() - four) == 0)

print("--- (4b) det_pencil_two_eq_smul: the pencil is p times the mixed staircase ---")
for n in range(2, 7):
    qq = (1 - p) / p
    ck(f"n={n}: p T_(n,2) + (1-p) S_n^2 = p (T_(n,2) + q S_n^2) at p q = 1 - p",
       sp.simplify(pencil(dfree, n, 2, p) - p * mixed_staircase(dfree, qq, n)) == sp.zeros(n, n))
    ck(f"n={n}: det(pencil) = p^n det(mixed staircase) at p q = 1 - p",
       sp.simplify(sp.expand(pencil(dfree, n, 2, p).det(method='berkowitz')
                             - p ** n * mixed_staircase(dfree, qq, n).det(method='berkowitz'))) == 0)

print("--- (5) mobiusSeries_mul_eq: (1 - beta z) D(z) = 1 + alpha z ---")


def dmob(m):
    """Lean `mobiusCoeff alpha beta`: 0 for m<0, 1 at m=0, beta^(m-1)(alpha+beta) else."""
    if m < 0:
        return sp.Integer(0)
    if m == 0:
        return sp.Integer(1)
    return beta ** (m - 1) * (alpha + beta)


ORD = 10
series = sum(dmob(m) * z ** m for m in range(ORD + 1))
lhs = sp.expand((1 - beta * z) * series)
tail = sp.expand(lhs - (1 + alpha * z))
ck("(1 - beta z) * Sum_(m<=ORD) d_m z^m = 1 + alpha z through order ORD",
   all(sp.simplify(tail.coeff(z, m)) == 0 for m in range(ORD + 1)))
ck("the closed form matches the series reversion of (1+alpha z)/(1-beta z)",
   all(sp.simplify(sp.series((1 + alpha * z) / (1 - beta * z), z, 0, ORD + 1)
                   .removeO().coeff(z, m) - dmob(m)) == 0 for m in range(ORD + 1)))

print("--- (6) mobius_hook_eq_zero, mobiusCoeff_hook ---")
ck("d_2^2 - d_1 d_3 = 0 on the Moebius family",
   sp.simplify(dmob(2) ** 2 - dmob(1) * dmob(3)) == 0)
for m in range(2, 9):
    ck(f"d_{m}^2 = d_{m-1} d_{m+1}", sp.simplify(dmob(m) ** 2 - dmob(m - 1) * dmob(m + 1)) == 0)
ck("m >= 2 is load-bearing: d_1^2 = d_0 d_2 fails",
   sp.simplify(dmob(1) ** 2 - dmob(0) * dmob(2)) != 0)

print("--- (7) det_mixedStaircase_mobius, det_pencil_two_mobius, toeplitzMinor_two_mobius ---")
for n in range(2, 8):
    ck(f"n={n}: det(T_(n,2) + q S_n^2) = 0 identically in q on the family",
       sp.simplify(sp.expand(mixed_staircase(dmob, q, n).det(method='berkowitz'))) == 0)
    ck(f"n={n}: det(p T_(n,2) + (1-p) S_n^2) = 0 identically in p on the family",
       sp.simplify(sp.expand(pencil(dmob, n, 2, p).det(method='berkowitz'))) == 0)
    ck(f"n={n}: Delta_(n,2) = det T_(n,2) = 0 on the family",
       sp.simplify(sp.expand(moment_toeplitz(dmob, n, 2).det(method='berkowitz'))) == 0)
ck("n >= 2 is load-bearing: at n=1 the determinant is d_2 = beta(alpha+beta), not zero",
   sp.simplify(mixed_staircase(dmob, q, 1).det() - beta * (alpha + beta)) == 0)

print("--- (8) mobius_variance_eq_zero: cor:variance-defect on the family ---")
var = 2 * (dmob(2) ** 2 - dmob(1) * dmob(3)) / dmob(1) ** 4
ck("Var(mu_f) = 2(d_2^2 - d_1 d_3)/d_1^4 = 0 on the Moebius family",
   sp.simplify(var) == 0)
c = sp.Symbol('c', positive=True)
ck("eq:variance-equality: the normalized symbol (1+(1-c)z)/(1-cz) is the family at "
   "alpha=1-c, beta=c",
   sp.simplify(sp.series((1 + (1 - c) * z) / (1 - c * z), z, 0, 6).removeO()
               - sum(dmob(m).subs({alpha: 1 - c, beta: c}) * z ** m for m in range(6))) == 0)

print("\n" + ("ALL PASS" if not FAIL else f"FAILURES ({len(FAIL)}): " + "; ".join(FAIL)))
raise SystemExit(1 if FAIL else 0)
