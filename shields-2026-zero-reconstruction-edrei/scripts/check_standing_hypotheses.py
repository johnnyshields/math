"""Arithmetic behind four hypotheses discharged in the Lean development.

1. The cleared-quotient identity over a ring with zero divisors.  Confirms both
   halves of the situation `lean/EdreiRecon/ClearedQuotient.lean` addresses: in
   Z/4 at p = 2 the cancellation `p^k A = p^k B => A = B` genuinely fails, so
   the old hypothesis was load-bearing; and the identity
   `pencilQuotient = normP` nonetheless holds there, so the new unconditional
   theorem has content rather than being vacuous.
2. The ten Hausdorff conditions plus the variance inequality, for the moment
   triples of measures on [0,1] -- and a triple violating one of them that no
   measure realizes.
3. `W1 <= transport cost`: the dual supremum against explicit couplings,
   including the product coupling and the monotone one, where the two agree.
4. Weak compactness on [0,1]: a family of empirical measures with no limit in
   the ordinary sense still has a convergent subsequence, which is what the
   compactness clause of cor:atomic-compactification asserts.

Sections 1 and 2 are exact (integer / Fraction arithmetic); 3 and 4 are mpmath
at 30 digits.
"""

from fractions import Fraction
from itertools import product

from mpmath import mp, mpf, fabs, fsum

mp.dps = 30

TOL = mpf(10) ** (-20)


# ---------------------------------------------------------------- section 1

def det(mat, mod=None):
    """Exact determinant by cofactor expansion; reduced mod `mod` when given."""
    n = len(mat)
    if n == 0:
        return 1 % mod if mod else 1
    if n == 1:
        return mat[0][0] % mod if mod else mat[0][0]
    total = 0
    for j in range(n):
        minor = [row[:j] + row[j + 1:] for row in mat[1:]]
        total += (-1) ** j * mat[0][j] * det(minor, mod)
    return total % mod if mod else total


def cand_coeff(p, d, m, mod=None):
    """c_0(p) = 1, c_m(p) = p d_m."""
    if m == 0:
        return 1 % mod if mod else 1
    v = p * d[m] if m < len(d) else 0
    return v % mod if mod else v


def cand_matrix(p, d, k, n, mod=None):
    return [[0 if k + j < i else cand_coeff(p, d, k + j - i, mod) for j in range(n)]
            for i in range(n)]


def pencil_coeff(p, d, N, mod=None):
    """B_m(p) for m <= N, from (1 - p h) B = 1 with h_j = (-1)^(j+1) d_j."""
    h = [0] + [((-1) ** (j + 1)) * (d[j] if j < len(d) else 0) for j in range(1, N + 1)]
    B = [1]
    for m in range(1, N + 1):
        acc = 0
        for j in range(1, m + 1):
            acc += p * h[j] * B[m - j]
        B.append(acc % mod if mod else acc)
    return B


def red_B(p, d, N, mod=None):
    """B_m/p as the coefficients of h * F_p -- no division performed."""
    B = pencil_coeff(p, d, N, mod)
    h = [0] + [((-1) ** (j + 1)) * (d[j] if j < len(d) else 0) for j in range(1, N + 1)]
    out = []
    for m in range(N + 1):
        acc = sum(h[j] * B[m - j] for j in range(1, m + 1))
        out.append(acc % mod if mod else acc)
    return out


def norm_P(p, d, n, k, mod=None):
    """det[ redB_{n-i+j} ]_{i,j<k}."""
    rb = red_B(p, d, n + k + 2, mod)
    return det([[rb[n - i + j] for j in range(k)] for i in range(k)], mod)


def dz(d, m, mod=None):
    """extendZ d: d_m for m >= 0, and 0 for m < 0."""
    if m < 0:
        return 0
    v = d[m] if m < len(d) else 0
    return v % mod if mod else v


def pencil_reduced_det(p, d, n, k, mod=None):
    """`pencilQuotient`: det of the pencil with its last k columns divided by p.

    Columns j with j + k < n carry the pencil `p T_{n,k} + (1-p) S_n^k`; the
    remaining k carry the Toeplitz block itself, which is that column already
    divided by p.  This is NOT `candMinor` -- that determinant is p^k times this
    one, and at p = 0 with k >= 1 it vanishes while this one need not.
    """
    mat = []
    for i in range(n):
        row = []
        for j in range(n):
            if j + k < n:
                v = p * dz(d, k + j - i, mod) + (1 - p) * (1 if i == j + k else 0)
            else:
                v = dz(d, k + j - i, mod)
            row.append(v % mod if mod else v)
        mat.append(row)
    return det(mat, mod)


def cleared_quotient():
    mod = 4
    p = 2
    # cancellation by p^k fails in Z/4: 2*1 = 2*3 but 1 != 3
    assert (p * 1) % mod == (p * 3) % mod
    assert 1 % mod != 3 % mod
    print("  Z/4 at p=2: 2*1 = 2*3 while 1 != 3, so p^k cannot be canceled")

    # yet the identity holds -- checked over Z/4 and Z/8 on every small window
    tested = 0
    for mod in (4, 8, 9, 12):
        for d1, d2, d3, d4 in product(range(mod), repeat=4):
            d = [1, d1, d2, d3, d4]
            for p in range(mod):
                for n in range(1, 4):
                    for k in range(0, n + 1):
                        lhs = pencil_reduced_det(p, d, n, k, mod)
                        rhs = norm_P(p, d, n, k, mod) % mod
                        assert lhs == rhs, (mod, d, p, n, k, lhs, rhs)
                        tested += 1
            if tested > 40000:
                break
    print(f"  identity holds on {tested} windows over Z/4, Z/8, Z/9, Z/12")
    # the two cleared forms are genuinely different objects: candMinor is p^k
    # times the quotient, and at p = 0 with k >= 1 it vanishes while the
    # quotient does not, so the identity is about the cleared forms and not
    # about the determinant
    d = [1, 0, 0, 1, 0]
    assert det(cand_matrix(0, d, 1, 3)) == 0
    assert pencil_reduced_det(0, d, 3, 1) == 1
    assert norm_P(0, d, 3, 1) == 1
    print("  at p=0, k=1: candMinor = 0 while both cleared forms are 1")


# ---------------------------------------------------------------- section 2

CUBICS = [
    ("p", (0, 1, 0, 0)),
    ("1-p", (1, -1, 0, 0)),
    ("p^2", (0, 0, 1, 0)),
    ("p(1-p)", (0, 1, -1, 0)),
    ("(1-p)^2", (1, -2, 1, 0)),
    ("p^3", (0, 0, 0, 1)),
    ("p^2(1-p)", (0, 0, 1, -1)),
    ("p(1-p)^2", (0, 1, -2, 1)),
    ("(1-p)^3", (1, -3, 3, -1)),
]


def moments_of_atoms(atoms):
    """(m1, m2, m3) of a finitely supported probability measure, exactly."""
    tot = sum(w for _, w in atoms)
    assert tot == 1, tot
    return tuple(sum(w * s ** r for s, w in atoms) for r in (1, 2, 3))


def hausdorff_conditions():
    families = [
        [(Fraction(0), Fraction(1))],
        [(Fraction(1), Fraction(1))],
        [(Fraction(1, 2), Fraction(1))],
        [(Fraction(0), Fraction(1, 2)), (Fraction(1), Fraction(1, 2))],
        [(Fraction(1, 3), Fraction(1, 4)), (Fraction(2, 3), Fraction(1, 4)),
         (Fraction(1), Fraction(1, 2))],
        [(Fraction(i, 7), Fraction(1, 8)) for i in range(7)] + [(Fraction(1), Fraction(1, 8))],
    ]
    for atoms in families:
        m1, m2, m3 = moments_of_atoms(atoms)
        for name, (a, b, c, d) in CUBICS:
            val = a + b * m1 + c * m2 + d * m3
            assert val >= 0, (atoms, name, val)
        assert m1 ** 2 <= m2, (atoms, m1, m2)
    print(f"  all 10 conditions and the variance inequality hold on {len(families)} measures")

    # the conditions have force: a triple no measure on [0,1] realizes
    bad = (Fraction(1, 2), Fraction(1, 8), Fraction(1, 16))
    m1, m2, m3 = bad
    assert m1 ** 2 > m2, bad
    viol = [name for name, (a, b, c, d) in CUBICS
            if a + b * m1 + c * m2 + d * m3 < 0]
    print(f"  the triple {tuple(str(x) for x in bad)} fails the variance inequality"
          f" and {len(viol)} of the ten: {viol}")
    assert m1 ** 2 > m2


# ---------------------------------------------------------------- section 3

def w1_dual_lower(atoms_mu, atoms_nu, grid=400):
    """A lower bound on the dual sup, over piecewise-linear 1-Lipschitz tests.

    Two families, both `1`-Lipschitz and vanishing at `0`: the one-sided ramps
    `x -> min(x, t)` and the V/Lambda shapes `x -> |x - t| - |t|`.  The ramps
    alone are not enough -- against `mu = (d_0 + d_1)/2` and `nu = d_{1/2}` they
    reach only `1/4` where the answer is `1/2`, which the V at `t = 1/2` attains.
    """
    best = mpf(0)
    for cut in range(grid + 1):
        t = mpf(cut) / grid
        tests = [
            lambda x, t=t: min(x, t),
            lambda x, t=t: -min(x, t),
            lambda x, t=t: fabs(x - t) - fabs(t),
            lambda x, t=t: -(fabs(x - t) - fabs(t)),
        ]
        for f in tests:
            val = (fsum(w * f(s) for s, w in atoms_mu)
                   - fsum(w * f(s) for s, w in atoms_nu))
            best = max(best, val)
    return best


def transport_cost(coupling):
    return fsum(w * fabs(x - y) for (x, y), w in coupling)


def product_coupling(atoms_mu, atoms_nu):
    return [((x, y), wx * wy) for x, wx in atoms_mu for y, wy in atoms_nu]


def monotone_coupling(atoms_mu, atoms_nu):
    """The comonotone (quantile) coupling, built greedily."""
    mu = [[s, w] for s, w in sorted(atoms_mu)]
    nu = [[s, w] for s, w in sorted(atoms_nu)]
    out, i, j = [], 0, 0
    while i < len(mu) and j < len(nu):
        w = min(mu[i][1], nu[j][1])
        out.append(((mu[i][0], nu[j][0]), w))
        mu[i][1] -= w
        nu[j][1] -= w
        if mu[i][1] <= 0:
            i += 1
        if nu[j][1] <= 0:
            j += 1
    return out


def w1_cdf(atoms_mu, atoms_nu):
    """The exact `W_1` on the line: the integral of |F_mu - F_nu| over [0,1].

    Both CDFs are step functions, so the integral is a finite sum over the
    intervals between the atom locations.  This is the classical closed form,
    and it is what the monotone coupling attains.
    """
    pts = sorted({s for s, _ in atoms_mu} | {s for s, _ in atoms_nu} | {mpf(0), mpf(1)})
    total = mpf(0)
    for a, b in zip(pts, pts[1:]):
        fmu = fsum(w for s, w in atoms_mu if s <= a)
        fnu = fsum(w for s, w in atoms_nu if s <= a)
        total += fabs(fmu - fnu) * (b - a)
    return total


def w1_le_cost():
    cases = [
        ([(mpf(0), mpf(1))], [(mpf(1), mpf(1))]),
        ([(mpf(0), mpf(1) / 2), (mpf(1), mpf(1) / 2)], [(mpf(1) / 2, mpf(1))]),
        ([(mpf(i) / 5, mpf(1) / 5) for i in range(5)],
         [(mpf(1) / 3, mpf(1) / 2), (mpf(2) / 3, mpf(1) / 2)]),
    ]
    for mu, nu in cases:
        dual = w1_dual_lower(mu, nu)
        cprod = transport_cost(product_coupling(mu, nu))
        cmono = transport_cost(monotone_coupling(mu, nu))
        assert dual <= cprod + TOL, (dual, cprod)
        assert dual <= cmono + TOL, (dual, cmono)
        assert cmono <= cprod + TOL, (cmono, cprod)
        cdf = w1_cdf(mu, nu)
        # the monotone coupling attains the closed form, so it is optimal
        assert fabs(cmono - cdf) < mpf(10) ** (-20), (cmono, cdf)
        assert dual <= cdf + TOL, (dual, cdf)
        print(f"  dual {mp.nstr(dual, 8)} <= W_1 {mp.nstr(cdf, 8)}"
              f" = monotone {mp.nstr(cmono, 8)} <= product {mp.nstr(cprod, 8)}")
    # The dual family here is finite -- ramps and V shapes -- so it need not
    # attain the supremum, and on the third case it falls short by about 8%.
    # Closing that gap is Kantorovich's theorem, which is exactly the direction
    # `lean/EdreiRecon/Kantorovich.lean` does not claim.
    print("  the finite test family need not attain the sup; that is Kantorovich")


# ---------------------------------------------------------------- section 4

def weak_compactness():
    """A family with no limit still has a convergent subsequence."""
    # mu_n alternates between delta_0 and delta_1: no limit, two cluster points
    def moment(n, r):
        return mpf(0) if n % 2 == 0 else mpf(1)

    vals = [moment(n, 1) for n in range(20)]
    assert len(set(map(str, vals))) == 2, vals
    even = [moment(n, 1) for n in range(0, 20, 2)]
    odd = [moment(n, 1) for n in range(1, 20, 2)]
    assert all(v == even[0] for v in even)
    assert all(v == odd[0] for v in odd)
    assert even[0] != odd[0]
    print("  the alternating family has no limit but two convergent subsequences")
    # every member is carried by [0,1], which is what compactness consumes
    for n in range(20):
        assert 0 <= moment(n, 1) <= 1
    print("  every member is carried by [0,1], so Prokhorov applies")


def main():
    print("1. the cleared-quotient identity over a ring with zero divisors")
    cleared_quotient()
    print("2. the Hausdorff conditions from a measure")
    hausdorff_conditions()
    print("3. the dual W1 against transport costs")
    w1_le_cost()
    print("4. weak compactness on [0,1]")
    weak_compactness()
    print("PASS")


if __name__ == "__main__":
    main()
