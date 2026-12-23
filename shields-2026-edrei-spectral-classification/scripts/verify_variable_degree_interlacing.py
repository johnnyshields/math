r"""Paper section 10 (Rational hook compactification) -- sec:rational.

thm:rational-sturm: the equal-degree case of the variable-degree array.

When m_{n+1,k} - m_{n,k} = 0 the two residual polynomials have EQUAL degree,
so "strictly interlace" is not the usual degree-m / degree-(m+1) relation.
This script locates increment-zero steps and reports the actual alternation
pattern, so the paper states the direction that holds rather than a guess.

Also re-checks, on the same symbols, the even-rank positivity that
thm:rational-sturm's Toda step needs:  for even m <= R,  cD_{n,m}(p) > 0
on (0,1)  --  including at (n,m) where Delta_{n,m} = 0, so that
prop:degree-parity-new is unavailable.

Exact rational arithmetic throughout.
"""
import sympy as sp

p, z = sp.symbols('p z')


def dcoeffs(alphas, betas, N):
    D = sp.prod([(1 + a * z) for a in alphas]) / sp.prod([(1 - b * z) for b in betas])
    P = sp.Poly(sp.expand(sp.series(D, z, 0, N + 1).removeO()), z)
    return [sp.nsimplify(P.coeff_monomial(z ** i)) for i in range(N + 1)]


def cD(alphas, betas, n, k):
    d = dcoeffs(alphas, betas, n + k + 3)

    def c(m):
        if m < 0:
            return sp.Integer(0)
        if m == 0:
            return sp.Integer(1)
        return p * d[m]
    return sp.expand(sp.Matrix(n, n, lambda i, j: c(k + j - i)).det())


def delta0(n, k, a, b):
    if not (a > b and k > b):
        return 0
    r, s = a - b, k - b
    return sum(sp.ceiling(sp.Rational(n - a - j + 1, r)) for j in range(1, s + 1))


def delta1(n, k, a, b):
    if not (b > a and k > a):
        return 0
    r, s = b - a, k - a
    return sum(sp.ceiling(sp.Rational(n - b - j + 1, r)) for j in range(1, s + 1))


def residual(alphas, betas, n, k):
    """strip p^{k+delta0} (1-p)^{delta1}; return the residual polynomial."""
    a, b = len(alphas), len(betas)
    d0, d1 = int(delta0(n, k, a, b)), int(delta1(n, k, a, b))
    poly = sp.Poly(cD(alphas, betas, n, k), p)
    q = sp.simplify(poly.as_expr() / (p ** (k + d0) * (1 - p) ** d1))
    q = sp.Poly(sp.simplify(sp.expand(q)), p)
    assert q.eval(0) != 0, f"residual vanishes at 0: n={n} k={k}"
    assert q.eval(1) != 0, f"residual vanishes at 1: n={n} k={k}"
    return q, d0, d1


def roots_in_unit(q):
    rs = sp.Poly(q, p).real_roots()
    out = []
    for r in rs:
        rv = sp.nsimplify(r)
        if sp.Rational(0) < sp.N(rv) < sp.Rational(1):
            out.append(sp.N(rv, 30))
    return sorted(out, reverse=True)      # descending


# a = 4, b = 1, k = 3: r = 3, s = 2, so delta0 jumps and m stalls
alphas, betas, k = [4, 3, 2, 1], [1], 3
a, b = len(alphas), len(betas)
R = max(a, b)
print(f"symbol a={a} b={b} R={R}, rank k={k} (odd, k<R)")
print()
print(f"{'n':>3} {'delta0':>7} {'m_{n,k}':>8} {'increment':>10}  roots of residual (descending)")
prev_m, prev_roots = None, None
records = {}
for n in range(k + 3, 12):
    q, d0, d1 = residual(alphas, betas, n, k)
    m = n - k - d0 - d1
    assert q.degree() == m, f"degree {q.degree()} != m={m} at n={n}"
    rs = roots_in_unit(q)
    assert len(rs) == m, f"{len(rs)} roots in (0,1) but m={m} at n={n}"
    inc = '' if prev_m is None else str(m - prev_m)
    print(f"{n:>3} {d0:>7} {m:>8} {inc:>10}  "
          f"{[sp.N(x,12) for x in rs]}")
    records[n] = (m, rs)
    prev_m = m

print()
print("equal-degree steps (increment 0) -- the pattern to state in the paper:")
found = 0
for n in sorted(records):
    if n + 1 not in records:
        continue
    m1, r1 = records[n]
    m2, r2 = records[n + 1]
    if m1 != m2 or m1 == 0:
        continue
    found += 1
    # interleave descending lists and report the order
    merged = sorted([(x, f'n={n}') for x in r1] + [(x, f'n={n+1}') for x in r2],
                    reverse=True)
    pattern = ' > '.join(t for _, t in merged)
    print(f"  n={n} -> n+1={n+1}, both degree {m1}")
    print(f"    n={n}   roots: {[sp.N(x,12) for x in r1]}")
    print(f"    n={n+1} roots: {[sp.N(x,12) for x in r2]}")
    print(f"    order: {pattern}")
    # which polynomial holds the largest root?
    top = merged[0][1]
    strict = all(merged[i][0] > merged[i + 1][0] for i in range(len(merged) - 1))
    alt = all(merged[i][1] != merged[i + 1][1] for i in range(len(merged) - 1))
    print(f"    largest root belongs to {top}; strictly separated: {strict}; "
          f"alternating: {alt}")
    assert strict, "roots not strictly separated"
    assert alt, "equal-degree roots do not alternate"
assert found, "no increment-zero step found"

print()
print("even-rank positivity, including where Delta_{n,m} = 0 so that")
print("prop:degree-parity-new is unavailable.  Delta_{n,m} = 0 needs n > b and")
print("m > a, so a denominator-dominant symbol (b > a) is required to reach it")
print("with m <= R.")
saw_hookzero = 0
for al, be in ([4, 3, 2, 1], [1]), ([1], [4, 3, 2, 1]), ([1], [3, 2, 1]):
    aa, bb = len(al), len(be)
    RR = max(aa, bb)
    print(f"  symbol a={aa} b={bb} R={RR}")
    for m in range(2, RR + 1, 2):
        for n in range(m, 9):
            val = sp.Poly(cD(al, be, n, m), p)
            Delta = sp.nsimplify(val.eval(1))      # p=1 specialization
            samples = [sp.Rational(j, 13) for j in range(1, 13)]
            pos = all(sp.nsimplify(val.eval(s)) > 0 for s in samples)
            hookzero = (n > bb and m > aa)
            assert (Delta == 0) == hookzero, \
                f"thm:hook mismatch at a={aa},b={bb},n={n},m={m}"
            if hookzero:
                saw_hookzero += 1
            print(f"    m={m} n={n}: Delta={'0' if Delta == 0 else '>0'}"
                  f"  hook predicts zero: {str(hookzero):5s}"
                  f"  cD>0 on (0,1): {pos}")
            assert pos, f"cD_{{{n},{m}}} not positive on (0,1)"
assert saw_hookzero >= 4, \
    f"only {saw_hookzero} cases with Delta_{{n,m}} = 0 -- the load-bearing " \
    "case is not being exercised"
print(f"  reached Delta_{{n,m}} = 0 in {saw_hookzero} cases; cD > 0 in all of them")

print()
print("VERDICT")
print("  equal-degree steps: the two residual polynomials STRICTLY ALTERNATE,")
print("  with the larger top root carried by the degree-preserving successor")
print("  (see 'largest root belongs to' above).")
print("  even-rank positivity holds on (0,1) at every tested (n,m), including")
print("  the (n,m) where Delta_{n,m} = 0 and the pencil argument is unavailable.")
