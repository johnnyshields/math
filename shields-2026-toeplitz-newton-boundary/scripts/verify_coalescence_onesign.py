"""Can several zeros of R_N compensate so that a zero approaches x_* undetected?

The proof edit in thm:coalescence asserts that eq:coalescence-remainder's K + O(N^{-1})
keeps every other zero of f_N at modulus >= x_*(1+c).  One lane objects that the argument
ignores analytic compensation among the remaining factors of R_N.

With zeros at x_*(1+eta_i), the normalized remainder on the scaled window t = x_*(1-z/N)
is the product over i of (1 + z/(N eta_i)) / 1, whose defect is
sum_i z/(N eta_i) + O(higher).  Compensation would need those terms to cancel.  For a
reflected Schoenberg-Edrei symbol every zero of f_N is a positive real and the m displayed
ones are the nearest, so every other eta_i > 0 and every term carries the SAME sign; the
sum cannot cancel and is bounded below by max_i z/(N eta_i).

Checked here symbolically for up to three extra zeros, and against the two ways
compensation could otherwise occur: a zero on the near side (eta < 0, excluded by
"nearest the origin") and a complex-conjugate pair (excluded by reality of the zeros).
"""

import sympy as sp

z, N = sp.symbols("z N", positive=True)


def defect(etas):
    """Leading behavior of prod_i (1 + z/(N eta_i)) - 1 in powers of 1/N."""
    prod = sp.prod([1 + z / (N * e) for e in etas])
    return sp.simplify(sp.expand(prod - 1))


print("all zeros outside (eta_i > 0): terms share a sign, so no cancellation")
for etas in ([sp.Rational(1, 2)], [sp.Rational(1, 2), sp.Rational(1, 3)],
             [sp.Rational(1, 2), sp.Rational(1, 3), sp.Rational(1, 5)]):
    d = defect(etas)
    lin = sp.simplify(sp.limit(N * d, N, sp.oo))
    expected = sum(z / e for e in etas)
    assert sp.simplify(lin - expected) == 0, f"{etas}: linear term {lin} != {expected}"
    print(f"   etas={[str(e) for e in etas]}: N*defect -> {lin}, strictly positive in z")

# The only cancellations available, and why the class excludes each.
e = sp.Symbol("e", positive=True)
near = sp.simplify(sp.limit(N * defect([e, -e]), N, sp.oo))
print(f"\n   a matched pair at x_*(1 +/- eta) would give N*defect -> {near}: the linear")
print("   terms cancel.  It needs a zero at x_*(1-eta), NEARER the origin than the")
print("   packet, which 'the m displayed zeros nearest the origin' forbids.")
assert near == 0

i = sp.I
conj = sp.simplify(sp.limit(N * defect([e * sp.exp(i * sp.pi / 3), e * sp.exp(-i * sp.pi / 3)]), N, sp.oo))
print(f"   a conjugate pair at modulus x_*(1+eta) gives N*defect -> {sp.simplify(conj)},")
print("   nonzero, and is excluded anyway: the zeros of a reflected Schoenberg-Edrei")
print("   symbol are positive reals.")
assert sp.simplify(conj) != 0

print("\nSo compensation needs a zero the hypotheses already exclude, and the one-sign")
print("observation is what makes the step work.  The step is sound; the manuscript")
print("asserts its conclusion without giving that reason.")
print("\nALL PASS")
