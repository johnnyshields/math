r"""Paper section 3 (Finite Newton-face classification of local profiles) -- sec:profiles.

Figure fig:newton-face: the exposed Newton face of
one isolated finite pole packet, in the one-parameter slice the figure draws.

Fixes the concrete packet of the figure (d = 1, r = 2, mu = 2):

    eq:Weierstrass-packet   W(x,u) = x^2 + a_{1,1} x u + a_{0,1} u
    numerator               (N/U)(x,u) = b_{1,0} x + b_{0,1} u + b_{1,1} x u
    eq:Newton-P             P_lambda(z) = z^2 + a_{0,1} lambda
    eq:Newton-H             H_lambda(z) = b_{1,0} z            (nu = 1)
    thm:Newton-face         n^r W(z/n, lambda n^{-mu}) -> P_lambda(z)
    eq:J1-Newton            the r = 2 profile integral, by residues
    cor:Newton-strata       its z^2 + kappa lambda row

Checks:

  (1) mu = 2 is the unique positive weight satisfying j + mu kappa >= r for
      every monomial of W with equality at a parameter-dependent term, so the
      line drawn in the figure is the supporting line, not one of a family.
  (2) The figure's mark classes are pinned: on-face support exactly
      {(2,0),(0,1)}, above-face support exactly {(1,1)}, below-face support
      empty for a prepared W.  A below-face point is possible only through a
      u-free term (forbidden by preparation, W(x,0) = x^r) or a fractional
      Puiseux exponent; the drawn hypothetical (1,1/4) has weight 3/2 < r, kills
      admissibility of mu = 2, and moves the unique admissible weight to mu = 4,
      i.e. to the packet scale u_n = lambda n^{-4}.
  (3) eq:Newton-P and eq:Newton-H read off the two drawn faces, and P_lambda is
      the z^2 + kappa lambda row of cor:Newton-strata with kappa = a_{0,1}.
  (4) The rescaling n^r W(z/n, lambda n^{-mu}) = P_lambda(z) + O(n^{-delta})
      and n^nu (N/U)(z/n, lambda n^{-mu}) = H_lambda(z) + O(n^{-delta}), with
      the residuals exhibited exactly, delta_D = delta_N = 1 read off as the
      first weighted gaps above the two faces, and delta = min(1,delta_D,delta_N).
  (5) eq:J1-Newton by residues on this face: H = 1 gives sinc sqrt(a_{0,1}
      lambda) (the cor:Newton-strata row), the drawn H = b_{1,0} z gives
      b_{1,0} cos sqrt(a_{0,1} lambda).  Both are cross-checked against a
      numerical contour integral over a circle enclosing the packet.
"""

import mpmath as mp
import sympy as sp

x, u, z = sp.symbols('x u z')
lam, n = sp.symbols('lam n', positive=True)
kappa_sym = sp.symbols('kappa')

mp.mp.dps = 30

# ---------------------------------------------------------------- the packet

r = 2                       # order of the dominant zero
MU = sp.Integer(2)          # weight drawn in the figure
a11, a01 = sp.Rational(3, 2), sp.Rational(5, 4)
b10, b01, b11 = sp.Rational(7, 3), sp.Rational(1, 2), sp.Rational(4, 5)

W = x**2 + a11 * x * u + a01 * u
NU = b10 * x + b01 * u + b11 * x * u

def support(expr):
    """{(j, kappa): coefficient} of a polynomial in (x, u)."""
    return {tuple(mon): coeff for mon, coeff in sp.Poly(expr, x, u).terms()}

W_supp, N_supp = support(W), support(NU)

# Weierstrass preparation: monic of degree r in x, no u-free term below x^r.
assert W_supp[(r, 0)] == 1
assert sp.expand(W.subs(u, 0) - x**r) == 0
assert all(j < r for (j, k) in W_supp if k != 0)
assert all(k != 0 for (j, k) in W_supp if j < r)

# ------------------------------------------- (1) the supporting line is unique

def weight(jk, mu):
    j, k = jk
    return j + mu * k

def admissible(supp, mu, order):
    """The weight condition of subsec:Newton-Weierstrass."""
    above = all(weight(jk, mu) >= order for jk in supp)
    tight = any(weight(jk, mu) == order for jk in supp if jk[1] != 0)
    return above and tight

assert admissible(W_supp, MU, r)

CANDIDATES = [sp.Rational(p, q) for q in (1, 2, 3, 4) for p in range(1, 25)]
CANDIDATES = sorted(set(CANDIDATES))
adm = {mu for mu in CANDIDATES if admissible(W_supp, mu, r)}
assert adm == {sp.Integer(2)}, adm

# ------------------------------------------------- (2) the three mark classes

DRAWN_ON_FACE = {(2, 0), (0, 1)}
DRAWN_ABOVE_FACE = {(1, 1)}
DRAWN_BELOW_FACE = {(1, sp.Rational(1, 4))}      # hypothetical, off the lattice

on_face = {jk for jk in W_supp if weight(jk, MU) == r}
above_face = {jk for jk in W_supp if weight(jk, MU) > r}
below_face = {jk for jk in W_supp if weight(jk, MU) < r}

assert on_face == DRAWN_ON_FACE, on_face
assert above_face == DRAWN_ABOVE_FACE, above_face
assert below_face == set()

# A u-free term below x^r is what preparation excludes, and it is below the face.
bad_lattice = (1, 0)
assert weight(bad_lattice, MU) < r
W_bad = W + x
assert sp.expand(W_bad.subs(u, 0) - x**r) != 0
assert not admissible(support(W_bad), MU, r)

# The drawn hypothetical point is below the face and rescales the packet.
(bad_puiseux,) = DRAWN_BELOW_FACE
assert weight(bad_puiseux, MU) == sp.Rational(3, 2) < r
puiseux_supp = dict(W_supp)
puiseux_supp[bad_puiseux] = sp.Rational(1, 1)
assert not admissible(puiseux_supp, MU, r)
adm_puiseux = {mu for mu in CANDIDATES if admissible(puiseux_supp, mu, r)}
assert adm_puiseux == {sp.Integer(4)}, adm_puiseux      # u_n = lambda n^{-4}
assert {jk for jk in puiseux_supp if weight(jk, sp.Integer(4)) == r} \
    == {(2, 0), bad_puiseux}

# ------------------------------------------- (3) the two face polynomials

def face_polynomial(supp, mu, level, monic_degree=None):
    """eq:Newton-P (with monic_degree = r) and eq:Newton-H (without)."""
    terms = sp.Integer(0) if monic_degree is None else z**monic_degree
    for (j, k), c in supp.items():
        if weight((j, k), mu) != level:
            continue
        if monic_degree is not None and k == 0:
            continue                     # the monic x^r term, already present
        terms += c * z**j * lam**k
    return sp.expand(terms)

P = face_polynomial(W_supp, MU, r, monic_degree=r)
assert sp.expand(P - (z**2 + a01 * lam)) == 0, P

nu = min(weight(jk, MU) for jk in N_supp)
assert nu == 1
H = face_polynomial(N_supp, MU, nu)
assert sp.expand(H - b10 * z) == 0, H
assert {jk for jk in N_supp if weight(jk, MU) == nu} == {(1, 0)}   # drawn square

# cor:Newton-strata, first row: P_lambda(z) = z^2 + kappa lambda.
strata_row = z**2 + kappa_sym * lam
assert sp.expand(strata_row.subs(kappa_sym, a01) - P) == 0

# ------------------------------------------------- (4) the rescaling of Thm 12.1

sub = {x: z / n, u: lam * n**(-MU)}

W_scaled = sp.expand(n**r * W.subs(sub))
res_D = sp.expand(W_scaled - P)
assert sp.limit(W_scaled, n, sp.oo) == P
assert sp.simplify(res_D - a11 * lam * z / n) == 0

# what the open circle of the figure means: the whole residual is the above-face
# monomial, carrying the factor n^{r - weight} it acquires under the rescaling.
above_term = sum(W_supp[jk] * z**jk[0] * lam**jk[1] * n**(r - weight(jk, MU))
                 for jk in above_face)
assert sp.simplify(res_D - above_term) == 0
assert sp.limit(above_term, n, sp.oo) == 0

NU_scaled = sp.expand(n**nu * NU.subs(sub))
res_N = sp.expand(NU_scaled - H)
assert sp.limit(NU_scaled, n, sp.oo) == H
assert sp.simplify(res_N - (b01 * lam / n + b11 * lam * z / n**2)) == 0

# delta_D, delta_N are the first weighted gaps above the two exposed faces.
delta_D = min(weight(jk, MU) for jk in W_supp if weight(jk, MU) > r) - r
delta_N = min(weight(jk, MU) for jk in N_supp if weight(jk, MU) > nu) - nu
assert (delta_D, delta_N) == (1, 1)
delta = min(sp.Integer(1), delta_D, delta_N)
assert delta == 1

# the residuals really are of order n^{-delta}: n^delta * residual has a finite
# nonzero limit.
lim_D = sp.limit(res_D * n**delta, n, sp.oo)
lim_N = sp.limit(res_N * n**delta, n, sp.oo)
assert sp.expand(lim_D - a11 * lam * z) == 0
assert sp.expand(lim_N - b01 * lam) == 0
assert lim_D != 0 and lim_N != 0

# the scalar exponent of eq:Newton-scalar for this packet
assert r - nu - 1 == 0

# ----------------------------------------- (5) eq:J1-Newton on the drawn face

c = sp.sqrt(a01 * lam)
roots = sp.solve(sp.Eq(P, 0), z)
assert len(roots) == 2
assert all(sp.simplify(rt**2 + a01 * lam) == 0 for rt in roots)
assert {sp.simplify(rt / sp.I - c) == 0 for rt in roots} == {True, False}
Pp = sp.diff(P, z)

def J1_residues(Hz):
    """eq:J1-Newton evaluated by residues at the simple roots of P_lambda."""
    return sp.simplify(sum(sp.exp(rt) * Hz.subs(z, rt) / Pp.subs(z, rt)
                           for rt in roots))

J1_flat = J1_residues(sp.Integer(1)).rewrite(sp.sin)
assert sp.simplify(J1_flat - sp.sin(c) / c) == 0, J1_flat   # sinc sqrt(a01 lam)

J1_drawn = J1_residues(H).rewrite(sp.cos)
assert sp.simplify(J1_drawn - b10 * sp.cos(c)) == 0, J1_drawn

# independent route: the contour integral itself, over |z| = R around the packet
def J1_contour(Hz, lam_val, R=6):
    a = mp.mpf(sp.Rational(a01).p) / mp.mpf(sp.Rational(a01).q)
    lv = mp.mpf(lam_val)
    Hf = sp.lambdify(z, Hz.subs(lam, sp.Rational(lam_val)), 'mpmath')
    def integrand(t):
        w = R * mp.expj(t)
        # dz = i w dt, so the 1/(2 pi i) of eq:J1-Newton leaves w dt / (2 pi)
        return mp.e**w * Hf(w) / (w**2 + a * lv) * w
    return mp.quad(integrand, [0, 2 * mp.pi]) / (2 * mp.pi)

for lam_val in (sp.Rational(1, 2), sp.Integer(2), sp.Integer(5)):
    assert mp.sqrt(mp.mpf(5) / 4 * mp.mpf(lam_val)) < 6      # packet inside |z|=R
    for Hz, closed in ((sp.Integer(1), J1_flat), (H, J1_drawn)):
        got = J1_contour(Hz, lam_val)
        want = mp.mpf(str(sp.N(closed.subs(lam, lam_val), 30)))
        assert abs(got - want) < mp.mpf('1e-20'), (Hz, lam_val, got, want)

print("ALL CHECKS PASSED")
