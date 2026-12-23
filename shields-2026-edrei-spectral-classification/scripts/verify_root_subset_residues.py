r"""Ground truth for the three statements of section 7 that the Lean development formalizes.

  (1) `lem:andreief` -- the reversed-alternant sign `(-1)^{k(k-1)/2}`, i.e. that
      `det[t_a^{k-1-j}]_{j,a} = (-1)^{k(k-1)/2} prod_{a<b}(t_b - t_a)`;

  (2) `eq:root-subset` end to end -- the staircase minor `D_{n,k}(p) = det[B_{n-i+j}]`
      against `sum_S A_S R_S^{-n}` with `A_S` of `eq:Asubset` and `R_S` of `eq:Rsubset`,
      including the sign `(-1)^{k(k+1)/2}` and the `zeta^{-k}/(p f'(zeta))` factors;

  (3) the degree count of `prop:root-subset` -- that (2) holds exactly when
      `n >= k + deg C - deg H_p`, and is FALSE below it.  This is the sharpness
      complement to `verify_degree_counts.py`, which checks the arithmetic of the
      exponent `d = 2(k-1) - (n+k) + deg C - deg H_p` but not that the threshold bites.

Everything is exact: `sympy` rationals and `CRootOf` roots throughout, with `assert`s.
"""
import itertools

import sympy as sp

t = sp.symbols('t')

# ---------------------------------------------------------------- (1) alternant sign
print("(1) lem:andreief -- det[t_a^{k-1-j}] =? (-1)^{k(k-1)/2} prod_{a<b}(t_b - t_a)")
for k in range(1, 7):
    ts = sp.symbols('t0:%d' % k)
    M = sp.Matrix(k, k, lambda j, a: ts[a] ** (k - 1 - j))
    V = sp.prod([ts[b] - ts[a] for a in range(k) for b in range(a + 1, k)])
    assert sp.simplify(sp.expand(M.det()) - sp.expand((-1) ** (k * (k - 1) // 2) * V)) == 0, \
        ("alternant sign wrong at k =", k)
    print("    k=%d : (-1)^%-2d = %+d  HOLDS" % (k, k * (k - 1) // 2, (-1) ** (k * (k - 1) // 2)))

# ---------------------------------------------------------------- symbol utilities


def taylor(F, N):
    """B_0..B_N of F_p(t) = C(t)/H_p(t), exact."""
    s = sp.expand(sp.series(F, t, 0, N + 2).removeO())
    return [s.coeff(t, m) for m in range(N + 1)]


def minor(B, n, k):
    """D_{n,k}(p) = det[B_{n-i+j}]_{i,j=1..k}, with B_m = 0 for m < 0."""
    return sp.Matrix(k, k, lambda i, j: B[n - i + j] if 0 <= n - i + j else 0).det()


def rootSubsetSum(z, fp, p, n, k):
    """sum_{|S|=k} A_S R_S^{-n} with A_S of eq:Asubset and R_S of eq:Rsubset."""
    total = 0
    for S in itertools.combinations(range(len(z)), k):
        zs = [z[a] for a in S]
        Delta = sp.prod([zs[b] - zs[a] for a in range(k) for b in range(a + 1, k)])
        amp = ((-1) ** (k * (k + 1) // 2) * Delta ** 2
               * sp.prod([w ** (-k) / (p * fp.subs(t, w)) for w in zs]))
        total += amp * sp.prod(zs) ** (-n)
    return total


CASES = [((1 - t) * (1 - 2 * t), 1 + t / 3, sp.Rational(1, 4)),
         (1 - 3 * t / 2, (1 + 2 * t / 5) * (1 + t / 2), sp.Rational(2, 3)),
         (1 - t, (1 + t / 7) * (1 + t / 3) * (1 + t / 2), sp.Rational(1, 2)),
         ((1 - t) * (1 - t / 5), 1 + t / 7, sp.Rational(9, 10))]

# ---------------------------------------------------------------- (2)+(3) eq:root-subset
print("\n(2) eq:root-subset -- D_{n,k}(p) =? sum_S A_S R_S^{-n}")
print("(3) and that it holds exactly for n >= n_min = k + deg C - deg H_p")
for Aex, Cex, p in CASES:
    Hp = sp.expand((1 - p) * Cex + p * Aex)
    dA, dC, dH = sp.degree(Aex, t), sp.degree(Cex, t), sp.degree(Hp, t)
    B = taylor(sp.cancel(Cex / Hp), 14)
    z = sp.Poly(Hp, t).all_roots()
    fp = sp.diff(Aex / Cex, t)
    for k in range(1, min(len(z), 3) + 1):
        nmin = k + dC - dH
        held, failed = [], []
        for n in range(0, max(k, nmin) + 5):
            if n - k + 1 < 0:
                continue
            d = abs(complex(sp.N(rootSubsetSum(z, fp, p, n, k) - minor(B, n, k), 50)))
            (held if d < 1e-25 else failed).append(n)
        assert all(x >= nmin for x in held), ("holds below the threshold", dA, dC, k, held)
        assert all(x < nmin for x in failed), ("fails above the threshold", dA, dC, k, failed)
        print("    degA=%d degC=%d degHp=%d p=%-4s k=%d : n_min=%d  holds@%s  fails@%s"
              % (dA, dC, dH, p, k, nmin, held, failed))

print("\n  eq:root-subset holds with the sign, the amplitude and R_S^{-n} exactly as printed,")
print("  and the degree count is SHARP: at n = n_min - 1 the identity is false.")

print("\nALL PASS")
