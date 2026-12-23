r"""Paper section 2 (Schoenberg–Edrei symbols, pencils, and principal results) -- sec:setup-main.

Is  p^k | cD_{n,k}(p)  UNIVERSALLY, with no
positivity hypothesis?

eq:Pnk defines P_{n,k} = cD_{n,k}/p^k for every n >= k, and thm:main-duality
asserts eq:P-duality "across rational degree drops and identically vanishing
strata", so the division must be exact on every stratum, cD_{n,k} == 0 included.  That is
legitimate only if p^k divides cD_{n,k} for arbitrary d_1,d_2,... (no total
positivity, no hook hypothesis), including when cD_{n,k} == 0.

Two independent routes:

  (1) symbolic: free symbols d_1..d_N, exact Leibniz determinant, check
      cD_{n,k}/p^k is a polynomial and that the exact p-order is >= k;
  (2) the counting argument that would go into the paper: in
      cD_{n,k} = det[c_{k+j-i}]_{i,j=0}^{n-1} with c_0 = 1, c_m = p d_m (m>=1),
      c_m = 0 (m<0), a permutation sigma contributes only if k+sigma(i)-i >= 0 for
      every i, and the entry is p-free only when k+sigma(i)-i = 0, i.e.
      sigma(i) = i-k, which needs i >= k.  At most n-k indices qualify, so every
      surviving monomial carries at least n-(n-k) = k factors of p.
      Route (2) is checked by brute-force enumeration of the permutations.

Also checks that the hypothesis-free order can EXCEED k (so "not divisible by
p^{k+1}" genuinely needs prop:degree-parity-new's positivity input, and the
universal definition does not silently strengthen that proposition).
"""

from itertools import permutations

import sympy as sp

p = sp.symbols("p")
NMAX = 6


def cD_symbolic(n, k, dsyms):
    def c(m):
        if m < 0:
            return sp.Integer(0)
        if m == 0:
            return sp.Integer(1)
        return p * dsyms[m]

    M = sp.Matrix(n, n, lambda i, j: c(k + j - i))
    return sp.expand(M.det(method="berkowitz"))


print("route (1): symbolic determinant with free d_m")
print(" n  k  p-order of cD_{n,k}   p^k | cD ?   cD == 0 ?")
maxorder = {}
for n in range(1, NMAX + 1):
    for k in range(1, n + 1):
        dsyms = {m: sp.Symbol(f"d{m}") for m in range(1, k + n + 2)}
        D = cD_symbolic(n, k, dsyms)
        if D == 0:
            order = sp.oo
            div = True
        else:
            poly = sp.Poly(D, p)
            # exact order at p=0
            order = min(m for (m,), co in poly.terms() if co != 0)
            div = order >= k
        maxorder[(n, k)] = order
        print(f"{n:2d} {k:2d}   {str(order):>8}              {str(div):>5}"
              f"        {D == 0}")
        assert div, (n, k, order)
        # the quotient must be a polynomial in p and the d's
        Q = sp.simplify(D / p**k)
        assert sp.denom(sp.together(Q)) == 1, (n, k, Q)
print("route (1): p^k | cD_{n,k} in every tested (n,k), no positivity used: OK")

# does the order ever strictly exceed k?  (then "not divisible by p^{k+1}" is a
# genuine extra claim needing prop:degree-parity-new's Delta_{k,n} > 0.)
strict = [(nk, o) for nk, o in maxorder.items() if o != sp.oo and o > nk[1]]
print("route (1): (n,k) with p-order strictly > k, free d_m:", strict)

print()
print("route (2): permutation count (the argument for the paper)")
for n in range(1, NMAX + 3):
    for k in range(1, n + 1):
        worst = None
        for sigma in permutations(range(n)):
            if any(k + sigma[i] - i < 0 for i in range(n)):
                continue                       # a zero entry kills the term
            pfree = sum(1 for i in range(n) if k + sigma[i] - i == 0)
            npow = n - pfree
            worst = npow if worst is None else min(worst, npow)
        assert worst is not None, (n, k)
        assert worst >= k, (n, k, worst)
        # the bound is attained: some surviving permutation carries exactly k
        if k <= n:
            assert worst == k, (n, k, worst)
print("route (2): every surviving permutation carries >= k factors of p, and")
print("           the bound k is attained: OK")

print()
print("VERDICT: p^k | cD_{n,k} holds for arbitrary d_m, with no positivity and")
print("         no hook hypothesis, so eq:Pnk := cD_{n,k}/p^k is well defined in")
print("         EVERY case (the zero polynomial included).")
print("         With FREE d_m the order is exactly k (empty list above): the")
print("         coefficient of p^k is +-det T_{k,n}, a nonzero polynomial in the")
print("         d's.  Specializing to a symbol CAN raise the order, which is")
print("         exactly what prop:degree-parity-new excludes via Delta_{k,n} > 0;")
print("         that half of the proposition is therefore untouched, only its")
print("         'divisible by p^k' half becomes redundant.")
