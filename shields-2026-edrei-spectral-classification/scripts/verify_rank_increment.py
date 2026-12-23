r"""Paper \S11 (`sec:increments`), \eqref{eq:G-increment} of `prop:rank-increment`.

The telescoping identity behind the increment, which is what `EdreiClass/Increment.lean`
formalizes as `exteriorProd_add_two` and `logDeriv_exteriorProd_comp_inv_sub`.

    Xfrak_{k+2}/Xfrak_k = chi_{k+1} chi_{k+2},

so that, read through \eqref{eq:Gk}, the difference of two consecutive Stieltjes transforms is
the log-derivative of that two-branch ratio.  It is pure bookkeeping on the definition
\(\Xfrak_k=\prod_{\nu=1}^k\chi_\nu\), which is exactly why it holds for an arbitrary branch
family and needs no analytic input.

The OTHER halves of `prop:rank-increment` are checked elsewhere and are not repeated here:

  * the failure of a stochastic order, and the sign change of the increment, are certified on
    the paper's own geometric \(q\)-model by `verify_qmodel_cdf_crossing.py` and
    `verify_rank_increment_no_order.py`.  Those work with the real model rather than with a
    stand-in, so they subsume any toy instance.  `verify_qmodel_cdf_crossing.py` already
    records the sharpening the paper now states — strict nesting at both ends is by itself
    incompatible with a stochastic order, independently of the self-duality of \(D_q\).
  * total mass zero of the increment is `verify_qmodel_cdf_crossing.py`, Q4.

Exact symbolic arithmetic; no floating point.
"""
import sympy as sp

w = sp.symbols('w')
# generic branch symbols chi_1..chi_6 as distinct unspecified functions of w
chi = [None] + [sp.Function('chi%d' % nu)(w) for nu in range(1, 7)]


def Xfrak(k):
    """The paper's exterior product \\Xfrak_k(w) = prod_{nu=1}^k chi_nu(w)."""
    return sp.prod([chi[nu] for nu in range(1, k + 1)])


print("(1) the exterior product telescopes:  Xfrak_{k+2}/Xfrak_k = chi_{k+1} chi_{k+2}")
for k in range(1, 5):
    ratio = sp.simplify(Xfrak(k + 2) / Xfrak(k))
    target = chi[k + 1] * chi[k + 2]
    assert sp.simplify(ratio - target) == 0, (k, ratio, target)
    print("    k=%d:  Xfrak_%d / Xfrak_%d = chi_%d*chi_%d" % (k, k + 2, k, k + 1, k + 2))

print("\n(2) hence the log-derivative form of eq:G-increment, at each k")
for k in range(1, 5):
    lhs = -sp.diff(sp.log(Xfrak(k + 2)), w) - (-sp.diff(sp.log(Xfrak(k)), w))
    rhs = -sp.diff(sp.log(chi[k + 1] * chi[k + 2]), w)
    assert sp.simplify(sp.expand(lhs - rhs)) == 0, (k, sp.simplify(lhs - rhs))
    print("    k=%d:  G_{k+2} - G_k = -d/dw log( chi_%d chi_%d )" % (k, k + 1, k + 2))

print("\n(3) the identity is insensitive to what the branches are")
# substitute concrete, deliberately unrelated branch functions and re-check at k = 1
concrete = {chi[1]: sp.exp(w), chi[2]: 1 / (1 + w), chi[3]: sp.sin(w) + 2}
X3 = sp.prod([concrete[chi[nu]] for nu in (1, 2, 3)])
X1 = concrete[chi[1]]
lhs = sp.simplify(-sp.diff(sp.log(X3), w) + sp.diff(sp.log(X1), w))
rhs = sp.simplify(-sp.diff(sp.log(concrete[chi[2]] * concrete[chi[3]]), w))
assert sp.simplify(sp.expand(lhs - rhs)) == 0, (lhs, rhs)
print("    with chi_1=e^w, chi_2=1/(1+w), chi_3=sin(w)+2 the two sides agree identically")

print("\n    No analytic hypothesis is used: the branches enter only through the product,")
print("    which is why Increment.lean states it for an arbitrary family `chi : N -> C -> C`.")

print("\nALL PASS")
