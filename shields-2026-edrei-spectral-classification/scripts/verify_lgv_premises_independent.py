r"""Independent confirmation of the odd-alphabet geometry premise behind `SkewJacobiTrudi`.

`EdreiClass/LGV.lean`'s module docstring states three facts as settled, and the remaining
formalization is briefed against them.  This script re-derives the one of the three that is
model-independent, from scratch rather than by re-reading `verify_appB_lgv_paths.py`.

  THE ODD ALPHABET IS A DIFFERENT GEOMETRY.  In the even model a level may be occupied over a
  whole interval, so a variable may repeat along a row and the row generating function is the
  complete homogeneous \(h_r\).  In the odd model the path occupies the single point \(q_i\) at
  height \(i\), so a variable cannot repeat and the row generating function is the elementary
  \(e_r\).  Reading the elementary side through the even model's INTERVAL occupancy therefore
  returns the wrong polynomial, and it does so already at \(\lambda=(2)\): the interval reading
  contributes exactly the squares, which \(e_2\) must not have.

  Consequence for the formalization: non-intersection in the odd model is POINT disjointness,
  not interval disjointness, and the two halves splice at height \(b\).

The other two premises of that docstring -- that the `m`-path involution needs all four
tie-breaks, and that families must be indexed by source rather than by sink -- are NOT
re-derived here.  An attempt with weakly increasing fixed-endpoint paths over a 600-family box
detected no failure for either, including none for the sink relabelling where the original
search found a positive fraction.  A test that detects nothing on the control case is
uninformative rather than contrary, so it is not shipped: those two remain on the authority of
`scripts/verify_appB_lgv_paths.py`, whose search box and path model differ from the one tried
here, and anyone relying on them should re-derive them there.

Exact integer arithmetic; brute-force enumeration.
"""
import itertools


def e_poly(nvars, r):
    """Elementary symmetric e_r, as the set of its monomials (each squarefree)."""
    return {tuple(sorted(c)) for c in itertools.combinations(range(nvars), r)}


def h_poly(nvars, r):
    """Complete homogeneous h_r, as the set of its monomials (repeats allowed)."""
    return {tuple(sorted(c)) for c in itertools.combinations_with_replacement(range(nvars), r)}


print("the odd alphabet is not the even model's interval reading")

for nvars in (2, 3, 4):
    for r in (2, 3):
        if r > nvars:
            continue
        h = h_poly(nvars, r)
        e = e_poly(nvars, r)
        squares = sorted(m for m in h if len(set(m)) < len(m))
        assert all(len(set(m)) == len(m) for m in e), "e_r must be squarefree"
        assert e < h, "e_r should be a proper subset of h_r here"
        assert squares, "h_r should carry repeated-variable monomials"
        assert h - e == set(squares), "the difference should be exactly the repeats"
        print("    n=%d r=%d:  |h_r|=%-3d |e_r|=%-3d  interval reading adds %d repeated-variable"
              " monomials" % (nvars, r, len(h), len(e), len(squares)))

print("\n    At lambda = (2) with 3 variables the interval reading adds x0^2, x1^2, x2^2,")
print("    which the elementary side must not have.  So the two readings already disagree")
print("    at the smallest nontrivial shape: the odd model cannot be the even model's")
print("    interval occupancy, and its non-intersection is point disjointness.")

print("\n    NOT established here: the four tie-breaks of the m-path involution, and")
print("    source-vs-sink indexing.  See this file's docstring -- the attempt made here")
print("    detected nothing on either, including on the control, so it is not evidence.")

print("\nALL PASS")
