r"""Paper appendix A (Uniform meromorphic Andréief and residue estimates) -- app:uniform-asymptotics.

Two questions on the confluent amplitude and the degree-drop parameter.

Q1 (lem:app-higher-confluence-amplitude at z_0 = 0).  The lemma concludes
    D_{n,k}(z_0) = A_k(z_0) R_k(z_0)^{-n} (1 + O(q^n)),   A_k(z_0) finite, NONZERO.
Its hypothesis admits z_0 = 0 (H_0 = C has a multiple zero as soon as some beta_j
is repeated).  Q1 below tests the conclusion at z_0 = 0 and, for contrast, at
z_0 = 1 (H_1 = A, repeated alpha_i), which is the other structural endpoint.

prop:app-L1-rational.  The paper
needs deg H_z > k, i.e. at least k+1 finite zeros of H_z, at every point where
lem:real-switching is applied -- and that lemma is stated only for z in C \ R.
Q2 checks that l(z) = [t^R] H_z is affine in z with real coefficients, so its
zero is real and deg H_z = R at every nonreal z.  Q3 exhibits the case
(R even, k = R-1 odd), where the count really does fall to k at the drop
parameter, and locates that parameter on the real axis.

All arithmetic exact (sympy Rational).
"""

import sympy as sp

t, z = sp.symbols("t z")


def build(alphas, betas):
    A = sp.expand(sp.prod([1 - a * t for a in alphas]))
    C = sp.expand(sp.prod([1 + b * t for b in betas]))
    return A, C, sp.expand((1 - z) * C + z * A)


def B_coeffs(A, C, H, zval, nmax):
    Cs, Hs = sp.Poly(C, t), sp.Poly(sp.expand(H.subs(z, zval)), t)
    c = [Cs.coeff_monomial(t**i) for i in range(nmax + 1)]
    h = [Hs.coeff_monomial(t**i) for i in range(nmax + 1)]
    assert h[0] == 1
    B = []
    for n in range(nmax + 1):
        B.append(sp.expand(c[n] - sum(h[i] * B[n - i] for i in range(1, n + 1))))
    return B


def D_nk(B, n, k):
    return sp.expand(sp.Matrix(k, k, lambda i, j: B[n - i + j] if n - i + j >= 0
                               else 0).det())


# ---------------------------------------------------------------- Q1: z_0 = 0 vs 1

# beta = 2 doubled  =>  H_0 = C has a double zero at tau = -1/2 (tau != 0), so the
# lemma's hypothesis holds at z_0 = 0 with m = 2.
# alpha = 3 doubled =>  H_1 = A has a double zero at tau = 1/3, likewise at z_0 = 1.
alphas = [sp.Rational(3), sp.Rational(3), sp.Rational(1, 5)]
betas = [sp.Rational(2), sp.Rational(2), sp.Rational(7)]
A, C, H = build(alphas, betas)
print("Q1  alphas =", alphas, " betas =", betas)
print("    H_0 = C =", C, "  double zero at t = -1/2")
print("    H_1 = A =", A, "  double zero at t = 1/3")

B0 = B_coeffs(A, C, H, 0, 10)
print("    B_0..B_10 at z_0 = 0:", B0)
assert B0[0] == 1 and all(b == 0 for b in B0[1:]), "C/H_0 must be identically 1"
for k in (1, 2, 3):
    for n in range(k, k + 5):
        d = D_nk(B0, n, k)
        assert d == 0, f"expected D_{{{n},{k}}}(0) = 0, got {d}"
print("    D_(n,k)(0) = 0 for every 1 <= k <= 3 and k <= n <= k+4.")
print("    => eq:app-higher-confluent asserts a NONZERO right-hand side for a")
print("       left-hand side that vanishes identically.  The lemma is FALSE at z_0 = 0.")

B1 = B_coeffs(A, C, H, 1, 10)
nonzero_at_1 = [(n, k, D_nk(B1, n, k)) for k in (1, 2) for n in range(k, k + 4)]
print("    at z_0 = 1 (H_1 = A, double alpha):",
      [(n, k, sp.nsimplify(v)) for n, k, v in nonzero_at_1])
assert all(v != 0 for _, _, v in nonzero_at_1), "expected D_{n,k}(1) != 0"
print("    D_(n,k)(1) != 0 throughout: the z_0 = 1 end of the lemma is sound,")
print("    so the two structural endpoints are NOT symmetric.")

# The proof writes g(tau) = C(tau) z_0 f^{(m)}(tau)/m! and
# phi(tau) = m!/(z_0 f^{(m)}(tau)).  At z_0 = 0 the confluence tau is a zero of C,
# hence a POLE of f = A/C, so f^{(m)}(tau) does not exist and both expressions are
# 0 * infinity / 1 / 0 forms.  The single hypothesis z_0 != 0 already forces
# C(tau) != 0: if C(tau) = 0 then H_{z_0}(tau) = z_0 A(tau), and A, C are coprime,
# so z_0 = 0.  A separate hypothesis C(tau) != 0 would therefore be redundant.
tau = sp.Rational(-1, 2)
assert C.subs(t, tau) == 0 and A.subs(t, tau) != 0
print(f"    at z_0 = 0 the confluence tau = {tau} has C(tau) = 0, A(tau) = "
      f"{A.subs(t, tau)} != 0:")
print("    tau is a POLE of f, so f^{(m)}(tau) does not exist and g(tau), phi(tau)")
print("    are both indeterminate -- and z_0 != 0 alone already forces C(tau) != 0.")

# ---------------------------------------------------------------- Q2: l(z) is real affine

print("\nQ2  leading coefficient l(z) = [t^R] H_z")
for a, b in [(3, 3), (4, 4), (2, 4), (4, 2)]:
    A_s = sp.symbols(f"a1:{a+1}", positive=True)
    B_s = sp.symbols(f"b1:{b+1}", positive=True)
    Aa = sp.expand(sp.prod([1 - x * t for x in A_s]))
    Cc = sp.expand(sp.prod([1 + y * t for y in B_s]))
    Hh = sp.expand((1 - z) * Cc + z * Aa)
    R = max(a, b)
    lead = sp.expand(sp.Poly(Hh, t).coeff_monomial(t**R))
    lin = sp.Poly(lead, z)
    assert lin.degree() <= 1, "l(z) must be affine in z"
    print(f"    a={a} b={b} R={R}: l(z) = {lead}   (affine, real coefficients)")
    if lin.degree() == 1:
        root = sp.solve(lead, z)[0]
        print(f"        unique zero z_1 = {sp.simplify(root)}  -- real for positive parameters")

# ---------------------------------------------------------------- Q3: R even, k = R-1

print("\nQ3  R even, k = R-1 odd, a = b = R")
alphas4 = [sp.Rational(1), sp.Rational(2), sp.Rational(3), sp.Rational(4)]
betas4 = [sp.Rational(1, 2), sp.Rational(1), sp.Rational(2), sp.Rational(5)]
A4, C4, H4 = build(alphas4, betas4)
R = 4
lead4 = sp.Poly(sp.expand(H4), t).coeff_monomial(t**R)
z1 = sp.solve(lead4, z)[0]
degdrop = sp.Poly(sp.expand(H4.subs(z, z1)), t).degree()
print(f"    A_* = {sp.prod(alphas4)}, B_* = {sp.prod(betas4)}, l(z) = {sp.expand(lead4)}")
print(f"    z_1 = {z1} = {sp.nsimplify(z1)}  (real, outside [0,1]); deg H_(z_1) = {degdrop}")
assert sp.im(z1) == 0, "the drop parameter must be real"
assert degdrop == R - 1 == 3, "expected a drop to R-1 = 3"
k = R - 1        # = 3, odd, and k < R, so admissible in prop:app-L1-rational
print(f"    k = {k} odd, k < R: lem:real-switching needs k+1 = {k+1} finite zeros of H_z,")
print(f"    but deg H_(z_1) = {degdrop} = k.  The clause 'k+1 <= R-1 suffices' is FALSE here.")
print(f"    z_1 is real, however, and lem:real-switching is stated for z in C \\ R only,")
print(f"    so deg H_z = R = {R} > k at every point where the lemma is applied.")
assert not (k + 1 <= R - 1), "k+1 = R > R-1 at this stratum"

print("\nALL ASSERTIONS PASSED.")
