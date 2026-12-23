#!/usr/bin/env python3
r"""Paper section 6 (Oscillatory exterior transfer matrices) -- sec:transfer.

Pins the SIGNS in the three algebraic identities of thm:transfer, which the paper
states with an absolute value in one place and leaves implicit in the others.  The
Lean formalization of this section states the signed forms, so each one is settled
here first by exact rational arithmetic.

Conventions (paper, indices from 0):
  d_j     = [z^j] D(z),  D(z) = exp(gamma z) prod_i (1+alpha_i z) / prod_j (1-beta_j z)
  T_{n,k} = [d_{k+j-i}]_{i,j=0}^{n-1},              Delta_{n,k} = det T_{n,k}
  T_{k,n} = [d_{n+j-i}]_{i,j=0}^{k-1},              Delta_{k,n} = det T_{k,n}
  S_n     = nilpotent lower shift, (S_n^k)[i][j] = 1 iff i = j+k
  D_{n,k}(p) = det(p T_{n,k} + (1-p) S_n^k)                        (eq:pencil-matrix)
  E_n     = diag(1,-1,1,...),  K_{n,k} = E_n T_{n,k}^{-1} E_n,  m = n-k
  Khat    = K_{n,k}[{0..m-1}, {k..n-1}]                            (eq:K-nk)

Checked:
  (1) eq:operator-det, as an exact polynomial identity in p:
        D_{n,k}(p) = Delta_{n,k} * p^k * det(p Id_m + (-1)^k (1-p) Khat).
  (2) eq:transfer-entry, exactly and WITH SIGN (the paper's formula carries none):
        Khat[u][v] = det T_{n,k}[all rows except k+v, all cols except u] / Delta_{n,k}.
  (3) eq:transfer-determinant, SIGNED.  The paper states |det Khat| = Delta_{k,n}/Delta_{n,k};
      the absolute value is not needed.  The signed statement measured here is
        det Khat = Delta_{k,n} / Delta_{n,k},   m = n-k,
      with no sign at all.  Jacobi's identity produces the exponent
        eps = k*m + C(m,2) + C(n,2) - C(k,2),
      which is identically even because C(n,2) = C(m,2) + C(k,2) + k*m for n = m+k;
      `parity_identity` checks that cancellation over a range of (n,k) independently.
  (4) the block-reduction lemma that carries the n x n determinant down to m x m:
      for any M whose last k COLUMNS vanish,
        det(p Id_n + M) = p^k * det(p Id_m + M[{0..m-1},{0..m-1}]),
      tested on random integer matrices with symbolic p.
  (5) the two orientation facts the reduction consumes:
        E_n S_n^k E_n = (-1)^k S_n^k     and    (K_{n,k} S_n^k)[i][j] = Khat[i][j] for j < m,
      the remaining columns of K_{n,k} S_n^k being zero.

Everything is exact sympy over the rationals; no floating point enters an assertion.
"""

import random
import sys

import sympy as sp

p = sp.symbols('p')

FAIL = []


def check(name, cond, detail=""):
    status = "ok" if cond else "FAIL"
    print(f"  [{status}] {name}" + (f"  --  {detail}" if detail else ""))
    if not cond:
        FAIL.append(name)


def d_coeffs(gamma, alphas, betas, order):
    """Exact [z^j] D(z) for j = 0..order, all rational and positive."""
    z = sp.symbols('z')
    s = sum((gamma * z) ** j / sp.factorial(j) for j in range(order + 1))
    for a in alphas:
        s = sp.expand(s * (1 + a * z))
    for b in betas:
        s = sp.expand(s * sum((b * z) ** j for j in range(order + 1)))
    s = sp.Poly(sp.expand(s), z)
    return [sp.nsimplify(s.coeff_monomial(z ** j)) for j in range(order + 1)]


def T(d, n, k):
    """T_{n,k} = [d_{k+j-i}], zero where the index is negative."""
    return sp.Matrix(n, n, lambda i, j: d[k + j - i] if 0 <= k + j - i else sp.Integer(0))


def shift_pow(n, k):
    """(S_n^k)[i][j] = 1 iff i = j + k."""
    return sp.Matrix(n, n, lambda i, j: sp.Integer(1) if i == j + k else sp.Integer(0))


def sig(n):
    return sp.diag(*[sp.Integer(-1) ** i for i in range(n)])


def Khat(d, n, k):
    m = n - k
    K = sig(n) * T(d, n, k).inv() * sig(n)
    return sp.Matrix(m, m, lambda u, v: K[u, k + v])


def minor_drop(M, drop_row, drop_col):
    """det of M with one row and one column deleted."""
    rows = [i for i in range(M.rows) if i != drop_row]
    cols = [j for j in range(M.cols) if j != drop_col]
    return M[rows, cols].det()


def run_symbol(label, gamma, alphas, betas, pairs):
    print(f"\n{label}:  gamma={gamma}, alphas={alphas}, betas={betas}")
    order = max(n + k for n, k in pairs) + 2
    d = d_coeffs(gamma, alphas, betas, order)
    check(f"{label}: d_j >= 0 for j <= {order}", all(dj >= 0 for dj in d))

    for (n, k) in pairs:
        m = n - k
        Tnk = T(d, n, k)
        Dnk = sp.expand((p * Tnk + (1 - p) * shift_pow(n, k)).det())
        Delta_nk = Tnk.det()
        Delta_kn = sp.Matrix(k, k, lambda i, j: d[n + j - i]).det()
        if Delta_nk == 0:
            check(f"{label}: ({n},{k}) strict stratum", False, "Delta_{n,k} = 0")
            continue
        Kh = Khat(d, n, k)

        # (1) eq:operator-det
        rhs = sp.expand(Delta_nk * p ** k *
                        (p * sp.eye(m) + (-1) ** k * (1 - p) * Kh).det())
        check(f"{label}: eq:operator-det at (n,k)=({n},{k})",
              sp.simplify(sp.expand(Dnk - rhs)) == 0)

        # (2) eq:transfer-entry, signed and exact
        ok_entry = True
        for u in range(m):
            for v in range(m):
                claimed = minor_drop(Tnk, k + v, u) / Delta_nk
                if sp.simplify(Kh[u, v] - claimed) != 0:
                    ok_entry = False
        check(f"{label}: eq:transfer-entry (signed, all {m}x{m} entries) at ({n},{k})",
              ok_entry)

        # (3) eq:transfer-determinant, signed: no sign at all
        detK = sp.nsimplify(Kh.det())
        check(f"{label}: SIGNED det Khat = Delta_{{k,n}}/Delta_{{n,k}} at ({n},{k})",
              sp.simplify(detK - Delta_kn / Delta_nk) == 0,
              f"det Khat = {detK}")
        check(f"{label}: paper's |det Khat| = Delta_{{k,n}}/Delta_{{n,k}} at ({n},{k})",
              sp.simplify(abs(detK) - Delta_kn / Delta_nk) == 0)

        # (5) orientation facts
        En, Sk = sig(n), shift_pow(n, k)
        check(f"{label}: E_n S_n^k E_n = (-1)^k S_n^k at ({n},{k})",
              sp.simplify(En * Sk * En - (-1) ** k * Sk) == sp.zeros(n, n))
        KS = sig(n) * Tnk.inv() * sig(n) * Sk
        ok_block = all(sp.simplify(KS[i, j]) == 0
                       for i in range(n) for j in range(m, n))
        ok_lead = all(sp.simplify(KS[i, j] - Kh[i, j]) == 0
                      for i in range(m) for j in range(m))
        check(f"{label}: K S^k has last k columns zero at ({n},{k})", ok_block)
        check(f"{label}: leading m x m block of K S^k is Khat at ({n},{k})", ok_lead)


def run_block_reduction():
    """(4) det(p Id_n + M) = p^k det(p Id_m + M[0:m,0:m]) when the last k columns of M vanish."""
    print("\nblock reduction (last k columns zero):")
    random.seed(20260801)
    ok = True
    for (n, k) in [(3, 1), (4, 1), (4, 2), (5, 2), (5, 3), (6, 2)]:
        m = n - k
        M = sp.Matrix(n, n, lambda i, j: sp.Integer(random.randint(-6, 6)) if j < m
                      else sp.Integer(0))
        lhs = sp.expand((p * sp.eye(n) + M).det())
        rhs = sp.expand(p ** k * (p * sp.eye(m) + M[0:m, 0:m]).det())
        if sp.simplify(lhs - rhs) != 0:
            ok = False
            print(f"    mismatch at (n,k)=({n},{k})")
    check("det(p Id_n + M) = p^k det(p Id_m + M') for last-k-columns-zero M", ok)


def run_parity_identity():
    """The Jacobi sign exponent eps = k*m + C(m,2) + C(n,2) - C(k,2) is identically even."""
    print("\nJacobi sign cancellation:")
    ok = True
    for n in range(1, 30):
        for k in range(0, n + 1):
            m = n - k
            eps = k * m + m * (m - 1) // 2 + n * (n - 1) // 2 - k * (k - 1) // 2
            if eps % 2 != 0:
                ok = False
                print(f"    odd exponent at (n,k)=({n},{k})")
    check("eps = k*m + C(m,2) + C(n,2) - C(k,2) is even for all 1 <= n <= 29, 0 <= k <= n", ok)


def main():
    # (5,3) and beyond are omitted for the two-sided rational symbol: with a = b = 2 the
    # hook criterion makes Delta_{n,k} = 0 for n > 2 and k > 2, so those are not strata.
    run_symbol("two-sided rational", sp.Integer(0),
               [sp.Rational(2), sp.Rational(1, 2)],
               [sp.Rational(1, 3), sp.Rational(1, 5)],
               [(3, 1), (4, 1), (4, 2), (5, 1), (5, 2)])
    run_symbol("with exponential factor", sp.Rational(7, 10),
               [sp.Rational(3, 2)],
               [sp.Rational(1, 4)],
               [(3, 1), (4, 2), (5, 3), (5, 4)])
    run_symbol("pure numerator", sp.Integer(0),
               [sp.Rational(1), sp.Rational(2), sp.Rational(3)],
               [],
               [(4, 1), (4, 2), (5, 2)])
    run_block_reduction()
    run_parity_identity()

    print()
    if FAIL:
        print(f"FAILED ({len(FAIL)}): " + "; ".join(FAIL))
        return 1
    print("ALL PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
