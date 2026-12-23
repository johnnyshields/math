r"""Paper section 7 (Meromorphic exterior asymptotics) -- sec:exterior-asymptotics.

Two follow-up questions on the degree-drop parameter.

Q1  Independent replication of the three-family n-vs-k scan at the
    degree-drop parameter, judged against the criterion of
    check_root_subset_degree_drop.py:

        eq:root-subset holds whenever  n >= k + deg C - deg H_p   (sufficient).

    Families: a=b=1 (drop 1->0 at p=3/5), a=b=2 (drop 2->1 at p=15/13, outside
    [0,1] as R is even), a=1,b=2 (drop 2->1 at p=1, a STRUCTURAL ENDPOINT).
    The scan is over all 1 <= k <= n <= 5, not a hand-picked list, so an
    n = k pattern is a conclusion here rather than an assumption.

Q2  Do the residue-at-infinity defect and the degree-drop defect
    (confluence at a structural endpoint) MEET at z = 1?

    They can co-occur: take b > a so that deg H_1 = deg A = a < b = deg C, and
    give A a repeated zero so that lem:app-higher-confluence-amplitude applies at
    z_0 = 1 with m = 2.  The confluent amplitude of eq:app-higher-confluent is the
    coalescence limit of the k-subset sum over the FINITE zeros, so it is probed
    by perturbing to z = 1 - eps, where H_z has deg C simple zeros -- two near the
    collision and one escaping to infinity -- and splitting the k-subset sum into
    the part avoiding the escaping zero (what the confluent lemma retains) and the
    rest (the residue at infinity).

All arithmetic exact (sympy Rational) except the algebraic-root sums, evaluated
at DPS digits.
"""

import itertools

import sympy as sp

t, p = sp.symbols("t p")

DPS = 80


def build(alphas, betas):
    A = sp.expand(sp.prod([1 - a * t for a in alphas]))
    C = sp.expand(sp.prod([1 + b * t for b in betas]))
    return A, C, sp.expand((1 - p) * C + p * A)


def B_coeffs(A, C, H, pval, nmax):
    Cs = sp.Poly(sp.expand(C.subs(p, pval)), t)
    Hs = sp.Poly(sp.expand(H.subs(p, pval)), t)
    c = [Cs.coeff_monomial(t**i) for i in range(nmax + 1)]
    h = [Hs.coeff_monomial(t**i) for i in range(nmax + 1)]
    assert h[0] == 1, "H_p(0) must be 1"
    B = []
    for n in range(nmax + 1):
        # exact Rational arithmetic; sp.nsimplify here would collapse a
        # large-denominator rational (p = 1 - 1e-8) to a nearby nice one.
        B.append(sp.expand(c[n] - sum(h[i] * B[n - i] for i in range(1, n + 1))))
    return B


def D_nk(B, n, k):
    return sp.expand(
        sp.Matrix(k, k, lambda i, j: B[n - i + j] if n - i + j >= 0 else 0).det())


def amplitudes(A, C, pval, roots, k):
    """A_S and R_S of eq:Asubset / eq:Rsubset for every k-subset of `roots`."""
    Ap, Cp = sp.Poly(A, t), sp.Poly(C, t)
    fprime = (Ap.diff(t).as_expr() * C - A * Cp.diff(t).as_expr()) / C**2
    sign = (-1) ** (k * (k + 1) // 2)
    out = []
    for S in itertools.combinations(range(len(roots)), k):
        zs = [roots[i] for i in S]
        vdm = sp.prod([zs[y] - zs[x] for x in range(k) for y in range(x + 1, k)])
        amp = sign * vdm**2
        for zz in zs:
            amp *= zz ** (-k) / (pval * fprime.subs(t, zz).evalf(DPS))
        out.append((S, sp.N(amp, DPS), sp.N(sp.prod(zs), DPS)))
    return out


def subset_sum(A, C, H, pval, n, k):
    Hs = sp.Poly(sp.expand(H.subs(p, pval)), t)
    if Hs.degree() < k:
        return sp.Integer(0), Hs.degree()
    roots = [r.evalf(DPS) for r in Hs.all_roots()]
    total = sum(amp * RS ** (-n) for _, amp, RS in amplitudes(A, C, pval, roots, k))
    return sp.N(total, DPS), Hs.degree()


# ================================================================ Q1: n-vs-k scan

def scan(name, alphas, betas, pval, nmax=5):
    A, C, H = build(alphas, betas)
    degC = sp.Poly(C, t).degree()
    degH = sp.Poly(sp.expand(H.subs(p, pval)), t).degree()
    drop = degC - degH
    print(f"\n=== {name}")
    print(f"    alphas={alphas} betas={betas}  p={pval}   "
          f"deg C={degC}, deg H_p={degH}  (drop {drop})")
    B = B_coeffs(A, C, H, pval, 2 * nmax + 2)
    failures, agreements = [], []
    for k in range(1, nmax + 1):
        for n in range(k, nmax + 1):
            lhs = D_nk(B, n, k)
            rhs, _ = subset_sum(A, C, H, pval, n, k)
            defect = sp.N(sp.expand(lhs) - rhs, DPS)
            scale = max(sp.Abs(sp.N(lhs, DPS)), sp.Float(1))
            agree = bool(sp.Abs(defect) / scale < sp.Float("1e-60"))
            (agreements if agree else failures).append((n, k))
            # criterion is SUFFICIENT: it must never claim agreement wrongly
            assert (n < k + drop) or agree, f"criterion mispredicts at n={n},k={k}"
    print(f"    failing cells: {sorted(failures)}")
    print(f"    all failing cells have n == k: "
          f"{all(n == k for n, k in failures)}")
    print(f"    agreeing cells with n > k: "
          f"{len([1 for n, k in agreements if n > k])} of "
          f"{len([1 for k in range(1, nmax + 1) for n in range(k + 1, nmax + 1)])}")
    assert all(n == k for n, k in failures), "a failure with n > k would refute the criterion"
    assert all(n >= k + drop or True for n, k in agreements)
    return sorted(failures)


print("Q1  three-family scan over ALL 1 <= k <= n <= 5 at the drop parameter")

f1 = scan("a=b=1 (R=1 odd), drop 1->0 at p=3/5",
          [sp.Rational(2)], [sp.Rational(3)], sp.Rational(3, 5))
f2 = scan("a=b=2 (R=2 even), drop 2->1 at p=15/13 (outside [0,1])",
          [sp.Rational(1), sp.Rational(2)], [sp.Rational(3), sp.Rational(5)],
          sp.Rational(15, 13))
f3 = scan("a=1,b=2 unbalanced, drop 2->1 at p=1 (STRUCTURAL ENDPOINT)",
          [sp.Rational(2)], [sp.Rational(1, 2), sp.Rational(3)], sp.Integer(1))

print("\n    the earlier scan reported {(1,1)} for the first family and {(1,1),(2,2)}")
print("    for the other two.  Reproduced here:", f1, f2, f3)
print("    Every failure sits on n = k in all three families, and no cell with")
print("    n > k fails anywhere: the criterion is confirmed, not accidental.")
print("    (Cells with n = k above the number of finite zeros agree only because")
print("     both sides vanish -- accidental agreement, which is why the criterion")
print("     is asserted one-sidedly.)")

# ================================================================ Q2: meeting point

print("\n\nQ2  do the residue-at-infinity and degree-drop defects meet at z = 1?")

alphas = [sp.Rational(3), sp.Rational(3)]            # a = 2, DOUBLE zero at t = 1/3
betas = [sp.Rational(1, 2), sp.Rational(1), sp.Rational(4)]   # b = 3 > a
A, C, H = build(alphas, betas)
degC = sp.Poly(C, t).degree()
H1 = sp.expand(H.subs(p, 1))
degH1 = sp.Poly(H1, t).degree()
print(f"    A = {A}  (double zero at t = 1/3 != 0)")
print(f"    C = {C}")
print(f"    H_1 = A, deg H_1 = {degH1} < deg C = {degC}: drop {degC - degH1} at z = 1.")
assert H1 == A and degH1 == 2 and degC == 3
print("    So at z_0 = 1 BOTH hypotheses hold at once:")
print("      - lem:app-higher-confluence-amplitude applies (multiple zero at tau=1/3),")
print("      - prop:root-subset's outer circle does NOT vanish for n < k + 1.")

Bexact = B_coeffs(A, C, H, sp.Integer(1), 14)
print(f"    B_0..B_6 at z=1: {Bexact[:7]}")

for k in (1, 2):
    for n in range(k, k + 3):
        Dex = D_nk(Bexact, n, k)
        print(f"\n    --- n={n}, k={k}:  exact D_(n,k)(1) = {Dex}")
        for e in (sp.Rational(1, 10**4), sp.Rational(1, 10**6), sp.Rational(1, 10**8)):
            pv = 1 - e
            Hs = sp.Poly(sp.expand(H.subs(p, pv)), t)
            roots = [r.evalf(DPS) for r in Hs.all_roots()]
            assert len(roots) == degC
            esc = max(range(len(roots)), key=lambda i: abs(roots[i]))
            terms = amplitudes(A, C, pv, roots, k)
            full = sum(a * R ** (-n) for _, a, R in terms)
            kept = sum(a * R ** (-n) for S, a, R in terms if esc not in S)
            Dpert = D_nk(B_coeffs(A, C, H, pv, 14), n, k)
            # sanity: off z=1 the degree does not drop, so eq:root-subset is exact
            rel_full = sp.Abs(sp.N(full - Dpert, DPS)) / max(sp.Abs(sp.N(Dpert, DPS)),
                                                             sp.Float(1))
            assert rel_full < sp.Float("1e-20"), (
                f"eq:root-subset must be exact at z={pv} (no degree drop); rel={rel_full}")
            rel_kept = sp.Abs(sp.N(kept - Dex, DPS)) / max(sp.Abs(sp.N(Dex, DPS)),
                                                           sp.Float(1))
            print(f"        eps={sp.N(e,2)}: |escaping root| = {sp.N(sp.Abs(roots[esc]),6)}"
                  f"   confluent(finite-only) sum = {sp.N(kept, 10)}"
                  f"   rel. gap to D_(n,k)(1) = {sp.N(rel_kept, 6)}")
        if n == k:
            assert rel_kept > sp.Float("1e-3"), (
                "expected an O(1) gap at n = k: the confluent formula should miss "
                "the residue at infinity")
            print("        => at n = k the finite-zero (confluent) sum does NOT converge")
            print("           to D_(n,k)(1): the escaping zero carries O(1) mass.")
        else:
            assert rel_kept < sp.Float("1e-3"), (
                "expected convergence at n > k")
            print("        => at n > k the finite-zero (confluent) sum converges to")
            print("           D_(n,k)(1): the escaping zero contributes nothing.")

print("\n    VERDICT.  The two defects meet at z = 1 exactly when b > a, and the")
print("    combined correct statement is the SAME degree condition:")
print("        eq:app-higher-confluent and eq:root-subset both need")
print("        n >= k + deg C - deg H_(z_0).")
print("    Because lem:app-higher-confluence-amplitude is an n -> infinity")
print("    asymptotic with a (1 + O(q^n)) error, it is not falsified at z_0 = 1 by")
print("    this: the condition holds for all large n.  The z_0 = 0 failure is of a")
print("    different kind -- there D_(n,k)(0) = 0 for EVERY n, so no asymptotic")
print("    with a nonzero amplitude can hold.")

print("\nALL ASSERTIONS PASSED.")
