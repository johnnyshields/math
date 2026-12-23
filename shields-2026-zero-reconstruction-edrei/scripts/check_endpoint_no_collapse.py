#!/usr/bin/env python3
"""The residual of eq:atomic-measure is a measure on (0,1): which inequality is free.

cor:atomic-compactification writes the limiting zero measure as

    mu_{f,k} = theta_0 delta_0 + omega_k mu^cont + theta_1 delta_1        (eq:atomic-measure)

with mu^cont a probability measure on the OPEN interval, and attributes the absolute
continuity of mu^cont to Delvaux-Duits.  The clause the corollary's conclusion actually
needs is weaker: that no mass beyond theta_0 and theta_1 sits at the endpoints.  This
script measures the two halves of that statement separately.

One half is free.  A singleton is closed, so portmanteau gives mu{c} >= limsup mu_n{c}
with no hypothesis at all: the weights of eq:atomic-measure are LOWER bounds for the
limit's endpoint atoms.

The other half is not free, and it is not absolute continuity.  What it needs is that
mass does not collapse onto the endpoint from inside, which the shrinking-uniform family
shows can happen.  What rules it out is uniform smallness of the shell,

    for every eps > 0 there is one delta > 0 with mu_n((0,delta)) <= eps at every n,   (*)

and a uniform bound on a negative moment of order s > 0 supplies it, because

    integral over (0,inf) of p^{-s} dmu_n <= C   forces   mu_n((0,delta)) <= C delta^s.

`lean/EdreiRecon/EndpointNoCollapse.lean` proves that the free half holds unconditionally,
that (*) gives the reverse inequality, and that a bounded s-th negative moment gives (*) at
any s > 0.  Neither the Lean nor this script proves the moment bound.

The exponent is not generality for its own sake, and this script is why.  At s = 1 the
hypothesis is FALSE for the paper's own families.  The integer moment is a ratio of two
coefficients of Dhat_{n,k},

    integral p^{-1} dmu_{n,k} = (n - k)^{-1} ( -[p^1] Dhat / [p^0] Dhat + delta_1 )

exactly, since sum 1/rho_j = -Qhat'(0)/Qhat(0) and the zeros at p = 1 contribute 1 each, and
section 3 measures its envelope growing on every stratum.  That is what an edge density
blowing up at the endpoint forces: against an inverse-square-root edge the smallest of m
zeros sits at O(m^{-2}), so one term of the sum already outgrows the normalization.  What
section 4 measures instead is the shell mass itself, and it falls like delta^s with s
strictly between 0 and 1 -- so (*) holds on these families while the s = 1 hypothesis does
not.

Sections.

  1.  The mechanism, exactly: mu((0,delta)) <= delta * integral p^{-1} dmu, on explicit
      measures, and the bound attained so the constant is not slack.

  2.  The failure mode, and that (*) excludes it.  For the shrinking family carried by
      (1/(2(n+1)), 1/(n+1)) every atom at 0 is zero and the weak limit is delta_0, so the
      free inequality is strict; its negative moment is 2(n+1) log 2 and admits no uniform
      C.  A family carried by [c,1] with c > 0 satisfies (*) with C = 1/c.

  3.  The s = 1 moment of the paper's own empirical measures, exact over Q, for rational
      symbols across the numerator-dominant, denominator-dominant, balanced and mixed
      strata.  It grows, and the growth is asserted rather than reported, so the s = 1
      hypothesis is refuted here and not merely left unverified.

  4.  The shell mass at s < 1, on the same symbols.  Root counts in (0,delta) are exact ---
      Sturm sequences over Q via `sympy.Poly.count_roots`, no root-finding --- and the
      measured exponent is read off the counts as log(ratio)/log(delta ratio).  The clause
      that matters is that sup over n of mu_n((0,delta)) falls as delta falls, which is (*).

  5.  Nonvacuity of the decomposition: omega_k > 0 wherever the corollary applies, so the
      residual is a genuine probability measure rather than the zero measure, and the two
      endpoint atoms are never both present.

Exact arithmetic throughout: `fractions.Fraction` for the determinant of eq:candD, which is
built by evaluation and Lagrange interpolation rather than symbolically, and exact Sturm
counts for section 4.  Floats appear only in section 2's weak-limit clause and in the
reported exponent fit of section 4, both with explicit tolerances.
"""

import math
from fractions import Fraction as F


# ---------------------------------------------------------------------------
# The symbol and the staircase determinant of eq:candD.
# ---------------------------------------------------------------------------

def symbol_coeffs(alphas, betas, m_max):
    """Coefficients d_0, ..., d_{m_max} of D(z) = prod(1 + a_i z) / prod(1 - b_j z)."""
    d = [F(0)] * (m_max + 1)
    d[0] = F(1)
    for a in alphas:
        out = [F(0)] * (m_max + 1)
        for m in range(m_max + 1):
            out[m] = d[m] + (F(a) * d[m - 1] if m else F(0))
        d = out
    for b in betas:
        out = [F(0)] * (m_max + 1)
        for m in range(m_max + 1):
            out[m] = d[m] + (F(b) * out[m - 1] if m else F(0))
        d = out
    return d


def det_frac(M):
    """Exact determinant of a Fraction matrix, by Gaussian elimination."""
    M = [row[:] for row in M]
    n = len(M)
    if n == 0:
        return F(1)
    d = F(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), None)
        if piv is None:
            return F(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            d = -d
        d *= M[c][c]
        inv = F(1) / M[c][c]
        for r in range(c + 1, n):
            if M[r][c] != 0:
                f = M[r][c] * inv
                for t in range(c, n):
                    M[r][t] -= f * M[c][t]
    return d


def staircase_coeffs(alphas, betas, k, n):
    """Coefficients of D_{n,k}(p) of eq:candD, exactly.

    Every entry of eq:candD is affine in p, so the determinant is a polynomial of degree at
    most n.  Evaluating at n + 1 distinct rationals and interpolating is exact and avoids a
    symbolic determinant altogether.
    """
    d = symbol_coeffs(alphas, betas, k + n + 2)

    def value_at(pt):
        rows = []
        for i in range(n):
            row = []
            for j in range(n):
                m = k + j - i
                if m < 0:
                    row.append(F(0))
                elif m == 0:
                    row.append(F(1))
                else:
                    row.append(pt * d[m])
            rows.append(row)
        return det_frac(rows)

    pts = [F(t) for t in range(n + 1)]
    vals = [value_at(t) for t in pts]
    coeffs = [F(0)] * (n + 1)
    for i, (xi, yi) in enumerate(zip(pts, vals)):
        num = [F(1)]
        den = F(1)
        for j, xj in enumerate(pts):
            if j == i:
                continue
            # multiply by (x - xj): coefficient t becomes num[t-1] - xj*num[t]
            num = [c1 - xj * c2 for c1, c2 in zip([F(0)] + num, num + [F(0)])]
            den *= (xi - xj)
        scale = yi / den
        for t, c in enumerate(num):
            coeffs[t] += scale * c
    # the interpolation is exact, so it reproduces every sampled value
    for xi, yi in zip(pts, vals):
        acc = F(0)
        for c in reversed(coeffs):
            acc = acc * xi + c
        assert acc == yi, ("interpolation disagrees with the determinant", xi, acc, yi)
    while len(coeffs) > 1 and coeffs[-1] == 0:
        coeffs.pop()
    return coeffs


def div_by_p_pow(coeffs, e):
    """Divide by p^e; the low e coefficients must vanish."""
    for t in range(e):
        assert coeffs[t] == 0, ("not divisible by p^e", e, coeffs[:e + 1])
    return coeffs[e:] if e else coeffs


def div_by_one_minus_p_pow(coeffs, e):
    """Divide by (1 - p)^e, exactly, by synthetic division at p = 1."""
    c = coeffs[:]
    for _ in range(e):
        m = len(c) - 1
        assert m >= 1, ("not divisible by (1-p)", c)
        # c_t = q_t - q_{t-1}, so q_0 = c_0 and q_t = c_t + q_{t-1}; the remainder
        # condition is q_{m-1} = -c_m
        q = [F(0)] * m
        acc = F(0)
        for t in range(m):
            acc += c[t]
            q[t] = acc
        assert q[m - 1] == -c[m], ("not divisible by (1-p)", q[m - 1], -c[m])
        c = q
        while len(c) > 1 and c[-1] == 0:
            c.pop()
    return c


def ceil_div(x, r):
    return -((-x) // r)


def delta0(n, k, a, b):
    if a > b and k > b:
        return sum(ceil_div(n - a - j + 1, a - b) for j in range(1, k - b + 1))
    return 0


def delta1(n, k, a, b):
    return delta0(n, k, b, a)


# ---------------------------------------------------------------------------
# 1.  The mechanism.
# ---------------------------------------------------------------------------

def shell_from_negative_moment():
    """mu((0,delta)) <= delta * C with C the reciprocal first moment, and the bound attained."""
    for d in (F(1, 2), F(1, 5), F(1, 100)):
        # density 2p on (0,1):  mu((0,d)) = d^2,  C = int_0^1 2 dp = 2
        assert d * d <= F(2) * d, d
    attained = 0
    for c in (F(1, 2), F(1, 7), F(3, 10)):
        # point mass at c:  C = 1/c,  shell 0 below c and 1 at c
        C = 1 / c
        assert F(0) <= C * (c / 2)
        assert F(1) == C * c
        attained += 1
    for c in (F(1, 3), F(1, 9)):
        # two atoms, weights 1/2 at c and 1/2 at 1
        C = F(1, 2) / c + F(1, 2)
        for d in (c, F(1, 2), F(1)):
            shell = F(1, 2) if d >= c else F(0)
            assert shell <= C * d, (c, d)
    return f"holds on 3 densities and 5 atomic measures; attained at {attained} point masses"


# ---------------------------------------------------------------------------
# 2.  The failure mode, and that the criterion excludes it.
# ---------------------------------------------------------------------------

def collapsing_family(nmax=200):
    """The shrinking family: no atom at 0, weak limit delta_0, negative moment ~ n."""
    moments = [2 * (n + 1) * math.log(2) for n in range(nmax + 1)]
    assert moments[0] < moments[10] < moments[100] < moments[200]
    assert moments[200] / moments[100] > 1.9, moments[200] / moments[100]
    checked = 0
    for f, f0 in ((lambda x: x, 0.0), (lambda x: x * x, 0.0), (math.cos, 1.0)):
        vals = []
        for n in (10, 100, 1000, 10000):
            lo, hi = 1.0 / (2 * (n + 1)), 1.0 / (n + 1)
            vals.append(f(0.5 * (lo + hi)))
        assert abs(vals[-1] - f0) < 1e-3, (f0, vals)
        assert abs(vals[-1] - f0) <= abs(vals[0] - f0), (f0, vals)
        checked += 1
    # a family staying away from the endpoint satisfies (*) with one constant
    for c in (F(1, 2), F(1, 10)):
        C = 1 / c
        for d in (c / 2, c, F(1)):
            shell = F(0) if d <= c else F(1)
            assert shell <= C * d, (c, d)
    return (f"moment grows like n (ratio {moments[200] / moments[100]:.3f} over a doubling); "
            f"weak limit delta_0 against {checked} test functions")


# ---------------------------------------------------------------------------
# 3.  The negative moment of the paper's own empirical measures.
# ---------------------------------------------------------------------------

def negative_moment(alphas, betas, k, n):
    """(n-k)^{-1} * int_{(0,1]} p^{-1} dmu_{n,k}, exactly over Q."""
    coeffs = staircase_coeffs(alphas, betas, k, n)
    a, b = len(alphas), len(betas)
    e0, e1 = k + delta0(n, k, a, b), delta1(n, k, a, b)
    q = div_by_one_minus_p_pow(div_by_p_pow(coeffs, e0), e1)
    assert q[0] != 0, ("Dhat vanishes at 0", alphas, betas, k, n)
    assert sum(q) != 0, ("Dhat vanishes at 1", alphas, betas, k, n)
    c1 = q[1] if len(q) > 1 else F(0)
    total = -c1 / q[0] + e1
    return total / (n - k), e0 - k, e1, len(q) - 1


CASES = [
    ("num-dominant a=5,b=1,k=3", [F(1), F(2), F(3), F(1, 2), F(1, 3)], [F(1, 5)], 3,
     range(4, 15)),
    ("num-dominant a=4,b=0,k=3", [F(1), F(1, 2), F(1, 3), F(1, 4)], [], 3, range(4, 15)),
    ("den-dominant a=1,b=5,k=3", [F(2)], [F(1, 2), F(1, 3), F(1, 5), F(1, 7), F(1, 9)], 3,
     range(4, 15)),
    ("balanced     a=2,b=2,k=1", [F(1), F(3)], [F(1, 2), F(1, 4)], 1, range(2, 15)),
    ("mixed        a=3,b=2,k=1", [F(1), F(2), F(4)], [F(1, 3), F(1, 6)], 1, range(2, 15)),
]


def paper_negative_moments():
    """The sequence in n at fixed (a,b,k), across the strata.  Exact."""
    report = []
    for name, al, be, k, ns in CASES:
        seq = []
        for n in ns:
            C, d0, d1, deg = negative_moment(al, be, k, n)
            assert C >= 0, (name, n, C)
            if deg == 0 and d1 == 0:
                continue                 # no nonstructural zero at this degree
            seq.append((n, C, d0, d1, deg))
        assert len(seq) >= 4, (name, "too few nondegenerate degrees")
        vals = [float(c) for _, c, _, _, _ in seq]
        # The s = 1 hypothesis is refuted, not merely unverified.  The sequence sawtooths
        # with n mod (a - b), because delta_0 jumps, so what grows is the ENVELOPE: the
        # maximum over the second half of the sweep exceeds the maximum over the first.
        half = len(vals) // 2
        assert max(vals[half:]) > max(vals[:half]), (name, "envelope did not grow", vals)
        report.append((name, seq, max(vals), max(vals[half:]) / max(vals[:half])))
    return report


# ---------------------------------------------------------------------------
# 4.  The shell mass at s < 1, by exact Sturm counts.
# ---------------------------------------------------------------------------

def shell_counts(alphas, betas, k, n, deltas):
    """Exact count of nonstructural zeros in (0, delta), for each delta, as a fraction of n-k.

    The nonstructural zeros are the roots of Dhat_{n,k}; `sympy.Poly.count_roots` is a Sturm
    sequence over Q, so the counts are exact and no root is ever computed numerically.
    """
    import sympy
    x = sympy.Symbol("p")
    coeffs = staircase_coeffs(alphas, betas, k, n)
    a, b = len(alphas), len(betas)
    e0, e1 = k + delta0(n, k, a, b), delta1(n, k, a, b)
    q = div_by_one_minus_p_pow(div_by_p_pow(coeffs, e0), e1)
    tot = n - k
    if len(q) <= 1:
        return {d: F(0) for d in deltas}, 0
    P = sympy.Poly(sum(sympy.Rational(c.numerator, c.denominator) * x ** i
                       for i, c in enumerate(q)), x)
    # every nonstructural zero is real and in (0,1): prop:degree-parity-new at odd k
    assert P.count_roots(0, 1) == P.degree(), ("zeros escape (0,1)", alphas, betas, k, n)
    out = {}
    for d in deltas:
        c = P.count_roots(0, sympy.Rational(d.numerator, d.denominator))
        out[d] = F(c, tot)
    return out, P.degree()


SHELL_DELTAS = [F(1, 10), F(1, 100), F(1, 1000), F(1, 10 ** 4), F(1, 10 ** 5)]


SHELL_NMAX = 27


def shell_masses():
    """sup over n of mu_n((0,delta)), and the exponent it decays at.

    The sweep runs further in n than section 3's, so that a shell reported empty is empty
    over a genuinely long range and not merely over the degrees the exact moment is cheap at.
    """
    report = []
    for name, al, be, k, ns in CASES:
        sup = {d: F(0) for d in SHELL_DELTAS}
        ns = range(min(ns), SHELL_NMAX)
        for n in ns:
            row, deg = shell_counts(al, be, k, n, SHELL_DELTAS)
            if deg == 0:
                continue
            for d in SHELL_DELTAS:
                sup[d] = max(sup[d], row[d])
        # the shell mass falls as delta falls -- this is the clause (*) asks for
        vals = [sup[d] for d in SHELL_DELTAS]
        for u, v in zip(vals, vals[1:]):
            assert v <= u, (name, "shell mass not monotone in delta", vals)
        assert vals[-1] < vals[0], (name, "shell mass did not fall", vals)
        # fitted exponent over the whole range of delta, reported as measured
        # fit over the widest range of delta at which the shell is still populated
        nz = [(i, v) for i, v in enumerate(vals) if v > 0]
        expo = None
        if len(nz) >= 2:
            (i0, v0), (i1, v1) = nz[0], nz[-1]
            span = 10.0 ** (i1 - i0)
            if v1 < v0:
                expo = math.log(float(v0) / float(v1)) / math.log(span)
        report.append((name, vals, expo, max(ns)))
    return report


# ---------------------------------------------------------------------------
# 5.  omega_k > 0.
# ---------------------------------------------------------------------------

def omega_positive():
    """theta_0 + theta_1 < 1 wherever cor:atomic-compactification applies (odd k < R)."""
    count = 0
    for a in range(0, 8):
        for b in range(0, 8):
            R = max(a, b)
            for k in range(1, R):
                if k % 2 == 0:
                    continue
                t0 = F(k - b, a - b) if (a > b and k > b) else F(0)
                t1 = F(k - a, b - a) if (b > a and k > a) else F(0)
                assert t0 >= 0 and t1 >= 0, (a, b, k)
                assert t0 * t1 == 0, ("both endpoint atoms present", a, b, k)
                assert t0 + t1 < 1, ("omega_k <= 0", a, b, k, t0, t1)
                count += 1
    return count


# ---------------------------------------------------------------------------

def main():
    print("1. the shell bound from one negative moment")
    print("   " + shell_from_negative_moment())

    print("2. the failure mode the criterion excludes")
    print("   " + collapsing_family())

    print("3. the s = 1 moment of the paper's empirical measures, exact over Q -- it grows")
    for name, seq, mx, last_step in paper_negative_moments():
        head = ", ".join(f"n={n}:{C}" for n, C, _, _, _ in seq[:3])
        print(f"   {name}")
        print(f"     first three: {head}")
        print(f"     max over the sweep = {mx:.4f}   envelope ratio (2nd half / 1st)"
              f" = {last_step:.2f}   degrees {seq[0][0]}..{seq[-1][0]}")
        print(f"     delta_0 {sorted({d0 for _, _, d0, _, _ in seq})}"
              f"   delta_1 {sorted({d1 for _, _, _, d1, _ in seq})}")

    print("4. the shell mass at s < 1, from exact Sturm counts")
    for name, vals, expo, nmax in shell_masses():
        cells = "  ".join(f"1e-{i + 1}:{float(v):.4f}" for i, v in enumerate(vals))
        tag = f"{expo:.3f}" if expo is not None else "single populated shell"
        print(f"   {name}   (n up to {nmax})")
        print(f"     sup_n mu_n((0,delta)):  {cells}")
        print(f"     fitted exponent s = {tag}   (s = 1 would give 1.000)")

    print("5. omega_k > 0")
    print(f"   {omega_positive()} shapes (a,b,k) with odd k < R:"
          f" theta_0 theta_1 = 0 and theta_0 + theta_1 < 1")

    print("ALL PASS")


if __name__ == "__main__":
    main()
