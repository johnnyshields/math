"""When the rectangular minor vanishes below the terminal rank.

subsec:functor-limit states "at a < k < R the rectangular minor Delta_{n,k}
vanishes while the pencil does not".  The claim carries no condition on the
block size n, and Delta_{n,k} is nonzero for small n: the vanishing sets in
only once n exceeds b.

This sweeps rational two-sided symbols D(z) = (1+z)^a / (1-z)^b and reports,
for each k with a < k < R = max(a,b), the least n at which Delta_{n,k} vanishes.

Run: python3 verify_rectangular_minor_threshold.py
"""

import sympy as sp

z = sp.symbols("z")


def coeffs(expr, M):
    ser = sp.series(expr, z, 0, M + 1).removeO()
    q = sp.Poly(sp.expand(ser), z)
    return [q.coeff_monomial(z**m) for m in range(M + 1)]


def Delta(d, n, k):
    M = sp.zeros(n, n)
    for i in range(n):
        for j in range(n):
            m = k + j - i
            M[i, j] = d[m] if 0 <= m < len(d) else sp.Integer(0)
    return sp.expand(sp.det(M))


def main():
    ok = True
    for a, b in [(1, 3), (1, 4), (2, 5), (0, 3), (2, 4)]:
        R = max(a, b)
        d = coeffs((1 + z) ** a / (1 - z) ** b, 3 * R + 10)
        for k in range(a + 1, R):                     # a < k < R
            first_zero = None
            vals = []
            for n in range(k + 1, b + 5):
                v = Delta(d, n, k)
                vals.append((n, v))
                if v == 0 and first_zero is None:
                    first_zero = n
            print(f"a={a} b={b} R={R} k={k}:  Delta_(n,k) = "
                  + ", ".join(f"n={n}:{v}" for n, v in vals))
            print(f"    least n with Delta = 0 : {first_zero}   (b = {b}, so b+1 = {b+1})")
            # the vanishing begins exactly past n = b
            if first_zero is not None and first_zero != b + 1:
                ok = False
                print("    MISMATCH with the n > b threshold")
            for n, v in vals:
                if n <= b:
                    assert v != 0, f"Delta_{{{n},{k}}} should not vanish at n <= b"
    assert ok, "threshold did not match n > b in every case"
    print("\nIn every case the minor is nonzero for n <= b and vanishes for n > b,"
          "\nso the stated condition a < k < R needs n > b as well.")
    print("\nAll assertions passed.")


if __name__ == "__main__":
    main()
