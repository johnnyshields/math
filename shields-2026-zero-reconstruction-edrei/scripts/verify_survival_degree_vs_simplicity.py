"""What survival supplies: the degree count and the simplicity of the zeros.

subsec:functor-limit closes with "Survival supplies the degree count
deg P_{n,k} = n - k and the simplicity of the zeros, and both fail without it."

The two consequences are tested separately on a non-surviving stratum.  For
D(z) = (1+z)^3 the symbol is rational with a = 3, b = 0, so R = 3 and the
terminal rank k = 3 does not survive.  This checks whether the degree count
also fails there, or only the simplicity.

Run: python3 verify_survival_degree_vs_simplicity.py
"""

import sympy as sp

p, z = sp.symbols("p z")


def coeffs(expr, mmax):
    ser = sp.series(expr, z, 0, mmax + 1).removeO()
    poly = sp.Poly(sp.expand(ser), z)
    return [poly.coeff_monomial(z**m) for m in range(mmax + 1)]


def staircase_det(d, n, k):
    def c(m):
        if m < 0:
            return sp.Integer(0)
        if m == 0:
            return sp.Integer(1)
        return p * d[m] if m < len(d) else sp.Integer(0)
    M = sp.zeros(n, n)
    for i in range(n):
        for j in range(n):
            M[i, j] = c(k + j - i)
    return sp.expand(sp.det(M))


def report(expr, name, n, k):
    d = coeffs(expr, n + k + 4)
    cD = staircase_det(d, n, k)
    P = sp.simplify(sp.cancel(cD / p**k))
    P = sp.expand(P)
    deg = sp.Poly(P, p).degree() if P != 0 else None
    roots = sp.roots(sp.Poly(P, p)) if P != 0 and deg and deg > 0 else {}
    simple = all(m == 1 for m in roots.values()) if roots else None
    print(f"{name}  n={n} k={k}:  P_{{{n},{k}}} = {sp.factor(P)}")
    print(f"    degree = {deg}   n-k = {n-k}   degree matches: {deg == n-k}")
    print(f"    roots (with multiplicity) = {roots}   all simple: {simple}")
    return deg, roots


def main():
    # D = (1+z)^3: a = 3, b = 0, R = 3.  Terminal rank k = 3 does not survive
    # (Delta_{k,n} involves d_m with m > 3, all zero).
    D3 = (1 + z) ** 3
    deg, roots = report(D3, "D=(1+z)^3", n=5, k=3)

    # The degree count SURVIVES here: deg P_{5,3} = 2 = n - k.
    assert deg == 2, f"expected degree 2, got {deg}"
    # while simplicity FAILS: the only root is p = 0 with multiplicity 2.
    assert roots == {sp.Integer(0): 2}, f"expected a double root at 0, got {roots}"
    print("\n  -> degree count HOLDS, simplicity FAILS."
          "\n     So 'both fail without it' is too strong: on this stratum only"
          "\n     the simplicity claim fails.")

    # A second non-surviving instance, to check it is not a coincidence.
    print()
    deg2, roots2 = report((1 + z) ** 4, "D=(1+z)^4", n=6, k=4)

    print("\nAll assertions passed.")


if __name__ == "__main__":
    main()
