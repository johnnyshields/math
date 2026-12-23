r"""Paper appendix B (Rational endpoint-order combinatorics) -- the arithmetic and
sign facts that the Lean formalization of `app:rational-combinatorics` states.

`verify_appB_packing_bound.py` already settles the packing minimum itself and
`verify_appB_endpoint_orders.py` the endpoint valuations.  What is checked here
is a different question: *in which integer type* each displayed identity is true,
and what the fixed-sign step of `lem:app-Laplace` actually asserts.  A Lean
statement over `Nat` inherits truncated subtraction, so an identity that holds
over `Int` can be silently false once transcribed; that is the failure mode this
script is aimed at.

Six checks:

  (1) eq:app-packing-bound, right-hand identity, in the semantics Lean's
      `Nat.ceilDiv` gives it -- `a ⌈/⌉ b = (a + b - 1) / b` with truncated
      subtraction, and `L - j + 1` parsed as `(L - j) + 1`.  The sweep locates
      the exact hypothesis under which the Nat reading is correct.

  (2) The passage eq:app-order-raw -> eq:app-order-delta,
      ceil((n-b-j+1)/r) = 1 + ceil((n-a-j+1)/r) with r = a-b, over Int, and the
      matching Nat reading -- which is exhibited failing.

  (3) eq:delta0: whether the ceiling arguments in delta0 can be negative on the
      paper's own range n >= k, 1 <= j <= k-b.  If they can, delta0 is not
      statable over Nat at all.

  (4) The complementary-minor expansion used to prove eq:app-Laplace,

          det(S + qT) = sum_{|I|=|J|} q^{|I|} (-1)^{sum I + sum J}
                         det T[I,J] det S[I^c,J^c],

      verified with symbolic q on random integer matrices, then specialized to
      S = S_n^k (ones on the k-th subdiagonal) to confirm eq:app-Laplace itself
      and the sign collapse (-1)^{sum I_C + sum J_C} = (-1)^{k|C|}.

  (5) The row-subset form of the same expansion, det(pA+(1-p)B) summed over
      subsets of ROWS with exponents |s| and |s^c| -- the shape multilinearity
      in the rows gives it, and the shape the formal statement takes.  The
      swapped-exponent reading is exhibited failing.

  (6) prop:app-order-one, last sentence: delta0 and delta1 are never both
      nonzero.

Exact integer / sympy arithmetic throughout.  No floats: the ceilings and the
signs are the statements under test.
"""

from itertools import combinations

import sympy as sp


# --------------------------------------------------------------------------
# integer helpers
# --------------------------------------------------------------------------

def ceil_div(x, r):
    """Exact ceil(x/r) for x in Z, r > 0.  Correct for negative x."""
    return -((-x) // r)


def nat_sub(a, b):
    """Lean's `Nat` subtraction: truncates at zero."""
    return a - b if a >= b else 0


def nat_ceil_div(a, b):
    """Lean's `Nat.ceilDiv`: `a ⌈/⌉ b = (a + b - 1) / b`, Nat subtraction."""
    if b == 0:
        return 0
    return nat_sub(a + b, 1) // b


# --------------------------------------------------------------------------
# (1) eq:app-packing-bound closed form, read over Nat
# --------------------------------------------------------------------------

def check_packing_identity_over_nat():
    """The Lean reading of

        sum_{j=1}^{s} ceil((L-j+1)/r) = s*floor(L/r) + min(s, L mod r)

    is  sum_{j in Icc 1 s} ((L - j) + 1) ceilDiv r  with Nat subtraction.  Sweep
    r, s, L and record where it holds.  The bound is only claimed for 1 <= s <= r
    and, through `lem:app-packing`'s hypothesis that E contains 0,...,s-1 inside
    {0,...,L-1}, only for s <= L.
    """
    ok_in_scope = 0
    fails_in_scope = []
    fails_out_of_scope = []
    for r in range(1, 26):
        for s in range(1, r + 1):
            for L in range(0, 220):
                lhs = sum(nat_ceil_div(nat_sub(L, j) + 1, r) for j in range(1, s + 1))
                rhs = s * (L // r) + min(s, L % r)
                if s <= L:
                    if lhs == rhs:
                        ok_in_scope += 1
                    else:
                        fails_in_scope.append((r, s, L, lhs, rhs))
                else:
                    if lhs != rhs:
                        fails_out_of_scope.append((r, s, L, lhs, rhs))

    assert not fails_in_scope, f"Nat reading fails inside s<=L: {fails_in_scope[:5]}"
    assert ok_in_scope > 20000, f"sweep too small: {ok_in_scope}"
    # The hypothesis s <= L is not decoration: without it the Nat reading breaks.
    assert fails_out_of_scope, "expected the Nat reading to fail somewhere for s > L"
    print(f"(1) Nat reading of eq:app-packing-bound: {ok_in_scope} cases pass "
          f"under 1<=s<=r and s<=L")
    print(f"    without s<=L it fails, e.g. (r,s,L)="
          f"{fails_out_of_scope[0][:3]} lhs={fails_out_of_scope[0][3]} "
          f"rhs={fails_out_of_scope[0][4]}")

    # Same identity over Z, where `L-j+1` is genuine integer subtraction: this
    # needs no s <= L at all, only 1 <= s <= r.
    bad_int = []
    for r in range(1, 26):
        for s in range(1, r + 1):
            for L in range(0, 220):
                lhs = sum(ceil_div(L - j + 1, r) for j in range(1, s + 1))
                rhs = s * (L // r) + min(s, L % r)
                if lhs != rhs:
                    bad_int.append((r, s, L, lhs, rhs))
    assert not bad_int, f"Int reading fails: {bad_int[:5]}"
    print("    over Z the same identity needs only 1<=s<=r (no s<=L)")


# --------------------------------------------------------------------------
# (2) eq:app-order-raw -> eq:app-order-delta
# --------------------------------------------------------------------------

def check_ceiling_shift():
    """ceil((n-b-j+1)/r) = 1 + ceil((n-a-j+1)/r) with r = a-b > 0.

    Over Z this is the trivial ceil(x+r over r) = 1 + ceil(x/r).  Over Nat the
    argument n-a-j+1 truncates and the identity is false.
    """
    checked = 0
    for a in range(1, 16):
        for b in range(0, a):
            r = a - b
            for n in range(0, 90):
                for j in range(1, 12):
                    lhs = ceil_div(n - b - j + 1, r)
                    rhs = 1 + ceil_div(n - a - j + 1, r)
                    assert lhs == rhs, (a, b, n, j, lhs, rhs)
                    checked += 1
    print(f"(2) ceiling shift over Z: {checked} cases pass, unconditionally")

    nat_fails = []
    for a in range(1, 16):
        for b in range(0, a):
            r = a - b
            for n in range(0, 40):
                for j in range(1, 12):
                    lhs = nat_ceil_div(nat_sub(nat_sub(n, b), j) + 1, r)
                    rhs = 1 + nat_ceil_div(nat_sub(nat_sub(n, a), j) + 1, r)
                    if lhs != rhs:
                        nat_fails.append((a, b, n, j, lhs, rhs))
    assert nat_fails, "expected the Nat reading of the ceiling shift to fail"
    a, b, n, j, lhs, rhs = nat_fails[0]
    print(f"    the Nat reading is FALSE: a={a} b={b} n={n} j={j} "
          f"gives {lhs} != {rhs}  ({len(nat_fails)} counterexamples in the box)")


# --------------------------------------------------------------------------
# (3) eq:delta0 -- sign of the ceiling arguments on the paper's range
# --------------------------------------------------------------------------

def check_delta0_arguments():
    """In eq:delta0 the summand is ceil((n-a-j+1)/(a-b)) for a > b, k > b,
    1 <= j <= k-b, on the range n >= k, k <= R = max(a,b) = a.

    Two things matter for a Lean statement: whether the ARGUMENT can be negative
    (it can -- so delta0 is not statable over Nat), and whether the ceiling VALUE
    can be negative (it cannot -- so delta0 itself is a nonnegative integer).
    """
    neg_arg = []
    min_value = None
    checked = 0
    for a in range(1, 14):
        for b in range(0, a):
            r = a - b
            for k in range(b + 1, a + 1):
                for n in range(k, 70):
                    for j in range(1, k - b + 1):
                        x = n - a - j + 1
                        v = ceil_div(x, r)
                        if x < 0:
                            neg_arg.append((a, b, k, n, j, x, v))
                        if min_value is None or v < min_value:
                            min_value = v
                        checked += 1
    assert neg_arg, "expected some negative ceiling arguments"
    assert min_value == 0, f"a delta0 summand went negative: {min_value}"
    a, b, k, n, j, x, v = neg_arg[0]
    print(f"(3) eq:delta0 over {checked} in-range cases: arguments DO go negative "
          f"(e.g. a={a} b={b} k={k} n={n} j={j}: n-a-j+1={x}, ceil={v}); "
          f"every ceiling value is >= 0 (min {min_value})")


# --------------------------------------------------------------------------
# (4) the complementary-minor expansion and the sign collapse
# --------------------------------------------------------------------------

def submatrix_det(M, rows, cols):
    """det M[rows, cols] with both index lists taken in increasing order."""
    rows = sorted(rows)
    cols = sorted(cols)
    if not rows:
        return sp.Integer(1)
    return sp.Matrix([[M[i, j] for j in cols] for i in rows]).det()


def check_laplace_general(n, seed):
    """det(S + qT) = sum_{|I|=|J|} q^{|I|} (-1)^{sum I+sum J} detT[I,J] detS[Ic,Jc]
    on pseudo-random integer S, T."""
    q = sp.symbols('q')
    rng = [(seed * (7 * i + 11 * j + 3) % 17) - 8 for i in range(n) for j in range(n)]
    S = sp.Matrix(n, n, rng)
    rng2 = [(seed * (5 * i + 13 * j + 2) % 19) - 9 for i in range(n) for j in range(n)]
    T = sp.Matrix(n, n, rng2)
    lhs = sp.expand((S + q * T).det())
    full = list(range(n))
    rhs = sp.Integer(0)
    for m in range(n + 1):
        for I in combinations(full, m):
            Ic = [i for i in full if i not in I]
            for J in combinations(full, m):
                Jc = [j for j in full if j not in J]
                sign = (-1) ** (sum(I) + sum(J))
                rhs += q ** m * sign * submatrix_det(T, I, J) * submatrix_det(S, Ic, Jc)
    assert sp.expand(lhs - rhs) == 0, f"complementary-minor expansion failed at n={n}"
    return True


def check_laplace_staircase(n, k, seed):
    """eq:app-Laplace itself: with S = S_n^k (ones on the k-th subdiagonal, so
    S[i,j] = 1 iff i = j + k) and T = [d_{k+j-i}],

        det(S + qT) = sum_{C subset {0..n-k-1}} (-1)^{k|C|} q^{n-|C|} Delta_C,

    Delta_C = det T[I_C, J_C], I_C = [n]\\(C+k), J_C = [n]\\C.

    Also confirms the two structural claims the proof of `lem:app-Laplace` makes:
    a minor of S_n^k is nonzero exactly at (I^c, J^c) = (C+k, C) where it is 1,
    and there the Laplace sign collapses to (-1)^{k|C|}.
    """
    q = sp.symbols('q')
    d = {m: sp.Integer((seed * (3 * m + 5)) % 23 - 11) for m in range(-n, 2 * n + 2)}
    S = sp.Matrix(n, n, lambda i, j: 1 if i == j + k else 0)
    T = sp.Matrix(n, n, lambda i, j: d[k + j - i])
    lhs = sp.expand((S + q * T).det())

    full = list(range(n))
    rhs = sp.Integer(0)
    for c in range(0, n - k + 1):
        for C in combinations(range(n - k), c):
            IC = [i for i in full if i not in [x + k for x in C]]
            JC = [j for j in full if j not in C]
            mC = n - len(C)
            assert len(IC) == mC and len(JC) == mC
            rhs += (-1) ** (k * len(C)) * q ** mC * submatrix_det(T, IC, JC)
    assert sp.expand(lhs - rhs) == 0, f"eq:app-Laplace failed at n={n}, k={k}"

    # the two structural claims, checked directly
    for m in range(n + 1):
        for I in combinations(full, m):
            Ic = [i for i in full if i not in I]
            for J in combinations(full, m):
                Jc = [j for j in full if j not in J]
                dS = submatrix_det(S, Ic, Jc)
                is_shift = (Jc == sorted(Jc) and all(x < n - k for x in Jc)
                            and Ic == sorted(x + k for x in Jc))
                if is_shift:
                    assert dS == 1, f"shift minor not 1 at {Ic},{Jc}"
                    assert (-1) ** (sum(I) + sum(J)) == (-1) ** (k * len(Jc)), \
                        f"sign collapse failed at C={Jc}"
                else:
                    assert dS == 0, f"nonzero non-shift minor of S_n^k at {Ic},{Jc}"
    return True


def check_row_subset_pencil(n, seed):
    """The row-subset expansion of the pencil determinant, in the form the Lean
    statement takes it:

        det(p A + (1-p) B) = sum_{s subset rows} p^{|s|} (1-p)^{|s^c|} det W_s,

    W_s the matrix taking row i from A when i in s and from B otherwise.  This is
    multilinearity in the rows, so it holds over any commutative ring; what is
    checked here is that the two exponents are |s| and |s^c| and not swapped --
    the one way to get the statement wrong while keeping it plausible.
    """
    p = sp.symbols('p')
    A = sp.Matrix(n, n, [(seed * (7 * i + 11 * j + 3) % 17) - 8
                         for i in range(n) for j in range(n)])
    B = sp.Matrix(n, n, [(seed * (5 * i + 13 * j + 2) % 19) - 9
                         for i in range(n) for j in range(n)])
    lhs = sp.expand((p * A + (1 - p) * B).det())
    rhs = sp.Integer(0)
    swapped = sp.Integer(0)
    full = list(range(n))
    for m in range(n + 1):
        for s in combinations(full, m):
            W = sp.Matrix(n, n, lambda i, j: A[i, j] if i in s else B[i, j])
            dW = W.det()
            rhs += p ** m * (1 - p) ** (n - m) * dW
            swapped += p ** (n - m) * (1 - p) ** m * dW
    assert sp.expand(lhs - rhs) == 0, f"row-subset pencil expansion failed at n={n}"
    return sp.expand(lhs) != 0, sp.expand(lhs - swapped) != 0


def check_sign_collapse_arith():
    """(-1)^{sum I_C + sum J_C} = (-1)^{k|C|} reduced to arithmetic:
    sum(C+k) + sum(C) = 2 sum(C) + k|C|, and the complements shift both sums by
    the same total sum([n]).  Checked directly over subsets."""
    checked = 0
    for n in range(1, 9):
        for k in range(0, n + 1):
            for c in range(0, n - k + 1):
                for C in combinations(range(n - k), c):
                    IC = [i for i in range(n) if i not in [x + k for x in C]]
                    JC = [j for j in range(n) if j not in C]
                    assert (-1) ** (sum(IC) + sum(JC)) == (-1) ** (k * len(C)), \
                        (n, k, C)
                    # the underlying identity, before complementation
                    assert sum(x + k for x in C) + sum(C) == 2 * sum(C) + k * len(C)
                    checked += 1
    print(f"(4b) sign collapse (-1)^(sum I_C + sum J_C) = (-1)^(k|C|): "
          f"{checked} subsets pass")


# --------------------------------------------------------------------------
# (6) prop:app-order-one -- delta0 and delta1 are never both nonzero
# --------------------------------------------------------------------------

def delta0(n, k, a, b):
    if a > b and k > b:
        return sum(ceil_div(n - a - j + 1, a - b) for j in range(1, k - b + 1))
    return 0


def delta1(n, k, a, b):
    if b > a and k > a:
        return sum(ceil_div(n - b - j + 1, b - a) for j in range(1, k - a + 1))
    return 0


def check_delta_exclusive():
    checked = 0
    both = []
    for a in range(0, 12):
        for b in range(0, 12):
            R = max(a, b)
            for k in range(0, R + 1):
                for n in range(k, 60):
                    d0 = delta0(n, k, a, b)
                    d1 = delta1(n, k, a, b)
                    assert d0 >= 0 and d1 >= 0, (a, b, k, n, d0, d1)
                    if d0 != 0 and d1 != 0:
                        both.append((a, b, k, n, d0, d1))
                    checked += 1
    assert not both, f"delta0 and delta1 both nonzero: {both[:5]}"
    print(f"(6) prop:app-order-one exclusivity: {checked} cases, never both "
          f"nonzero (delta0 needs a>b, delta1 needs b>a)")


def main():
    check_packing_identity_over_nat()
    check_ceiling_shift()
    check_delta0_arguments()
    for n in (2, 3, 4):
        for seed in (1, 2, 3):
            check_laplace_general(n, seed)
    print("(4a) complementary-minor expansion det(S+qT): verified n=2,3,4, "
          "3 seeds each")
    for n, k in ((3, 1), (4, 1), (4, 2), (5, 2), (5, 3)):
        for seed in (1, 2):
            check_laplace_staircase(n, k, seed)
    print("(4a) eq:app-Laplace with S = S_n^k: verified (n,k) in "
          "{(3,1),(4,1),(4,2),(5,2),(5,3)}, 2 seeds each; every nonzero minor of "
          "S_n^k is a shift minor of value 1")
    check_sign_collapse_arith()
    results = [check_row_subset_pencil(n, seed)
               for n in (2, 3, 4) for seed in (1, 2, 3)]
    nontrivial = sum(1 for nz, _ in results if nz)
    distinguishing = sum(1 for _, sw in results if sw)
    # Not every case can distinguish the swap: exchanging the exponents sends the
    # right-hand side to the expansion of det((1-p)A + pB), so the two readings
    # agree whenever the pencil determinant happens to be invariant under
    # p -> 1-p (and trivially when it vanishes identically).  What matters is
    # that the swap is refuted somewhere, so the identity above is not vacuous.
    assert nontrivial >= 7, f"too many degenerate pencils: {nontrivial}/9 nonzero"
    assert distinguishing >= 7, \
        f"swapped-exponent reading refuted in only {distinguishing}/9 cases"
    print("(5) row-subset pencil expansion det(pA+(1-p)B) = sum_s p^|s| (1-p)^|s^c| "
          f"det W_s:\n    verified n=2,3,4, 3 seeds each ({nontrivial}/9 pencils "
          f"not identically zero);\n    the swapped-exponent reading is refuted in "
          f"{distinguishing}/9 (it coincides only where the\n    pencil is "
          "invariant under p -> 1-p)")
    check_delta_exclusive()
    print("ALL PASS")


if __name__ == "__main__":
    main()
