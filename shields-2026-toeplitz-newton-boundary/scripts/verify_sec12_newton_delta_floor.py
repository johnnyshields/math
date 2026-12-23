r"""Paper section 3 (Scalar and exterior Newton profiles) -- thm:Newton-face.

The error exponent delta in eq:Newton-scalar.

thm:Newton-face states the scalar expansion with "delta > 0 is the first
weighted gap above the exposed numerator and denominator faces", i.e.
min(delta_D, delta_N) of eq:appNF-delta-D and eq:appNF-delta-N.  The appendix
sets delta := min{1, delta_D, delta_N} in eq:appNF-delta, and eq:appNF-delta-D /
eq:appNF-delta-N explicitly allow either gap to be +infinity when the
corresponding set is empty.  The floor of 1 comes from
t^{-n-1} = tau^{-n-1} e^z (1 + O(n^{-1})) and is not conservative bookkeeping.

Witness (d = 1, mu = 1, tau = 1, r = 1, k = 1), written from
eq:appNF-W / eq:appNF-B / eq:appNF-P / eq:appNF-H only:

    W(x,u) = x + u          -> a_{0,(1)} = 1, the only nonzero coefficient,
                               and 0 + mu*1 = 1 = r, so it lies on the face:
                               the set in eq:appNF-delta-D is empty, delta_D = +inf
    B(x,u) = 1              -> b_{0,(0)} = 1, nu = 0, on the face: delta_N = +inf
    F(t,u) = B/W at x = 1 - t = 1/(1 - t + u)
    P_l(z) = z + l,  H_l(z) = 1,  J_1(l) = e^{-l}

so min(delta_D, delta_N) = +inf while eq:appNF-delta gives delta = 1.  Here
c_n(u) = (1+u)^{-n-1} exactly, and with u_n = l/n,

    c_n(u_n) - J_1(l) = e^{-l} (l^2/2 - l) n^{-1} + O(n^{-2}),

which is Theta(n^{-1}) for l not in {0, 2}.  The statement's reading of delta
therefore fails on an admissible family; the appendix's floor is sharp.
"""
import mpmath as mp

mp.mp.dps = 60

TAU = mp.mpf(1)
R_EXP, NU = 1, 0                     # r and nu for this family


def c_n(n, u):
    """Exact Taylor coefficient of F(t,u) = 1/(1 - t + u) at t = 0."""
    return (1 + u) ** (-n - 1) * TAU ** (-n)


def J1(lam):
    """(1/2pi i) int_Gamma e^z H(z)/P(z) dz with H = 1, P = z + lam."""
    return mp.e ** (-lam)


def residual(n, lam):
    """The bracket of eq:Newton-scalar minus its leading term."""
    n = mp.mpf(n)
    scaled = c_n(n, lam / n) * TAU ** n * n ** (-(R_EXP - NU - 1))
    return scaled - J1(lam)


print("=" * 74)
print("delta_D = delta_N = +inf for this family; eq:appNF-delta gives delta = 1")
print("=" * 74)

# Contour check that J1 is what eq:J1-Newton computes, not just what we assert.
for lam in [mp.mpf("0.7"), mp.mpf(3), mp.mpf("2.5")]:
    quad = mp.quad(
        lambda th: mp.e ** (5 * mp.e ** (1j * th)) / (5 * mp.e ** (1j * th) + lam)
        * 5 * mp.e ** (1j * th) * 1j,
        [0, 2 * mp.pi],
    ) / (2 * mp.pi * 1j)
    assert abs(quad - J1(lam)) < mp.mpf("1e-40"), (lam, quad, J1(lam))
print("eq:J1-Newton contour integral matches e^{-lambda}: OK")

# The measured decay exponent of the residual.
print()
print(f"{'lambda':>8}  {'slope of log|resid| vs log n':>30}  {'n*resid/J1(l)':>22}")
for lam in [mp.mpf("0.7"), mp.mpf(3), mp.mpf("-1.5")]:
    ns = [mp.mpf(2) ** k for k in range(10, 19)]
    rs = [abs(residual(n, lam)) for n in ns]
    slope = (mp.log(rs[-1]) - mp.log(rs[0])) / (mp.log(ns[-1]) - mp.log(ns[0]))
    limit = residual(ns[-1], lam) * ns[-1] / J1(lam)
    predicted = lam ** 2 / 2 - lam
    print(f"{mp.nstr(lam, 4):>8}  {mp.nstr(slope, 10):>30}  {mp.nstr(limit, 10):>22}")
    # Theta(n^{-1}), not o(n^{-1}) and not O(n^{-delta}) for any delta > 1.
    assert abs(slope + 1) < mp.mpf("1e-3"), (lam, slope)
    assert abs(limit - predicted) < mp.mpf("1e-3"), (lam, limit, predicted)
print()
print("residual is Theta(n^{-1}) with constant lambda^2/2 - lambda: OK")

# The statement's reading, delta = min(delta_D, delta_N) = +inf, would force the
# residual to beat every power of n.  It does not beat n^{-2}.
lam = mp.mpf(3)
n = mp.mpf(2) ** 18
assert abs(residual(n, lam)) > n ** -2, "residual would have to be o(n^{-2})"
print("residual does not beat n^{-2}: the 1 in min{1, delta_D, delta_N} is sharp")

print()
print("PASS verify_sec12_newton_delta_floor")
