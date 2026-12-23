r"""Paper App. A, `prop:app-local-extraction`: why a repeated selected root kills a term.

The proof says the all-residue term "can use each selected root at most once because
\(\Delta(t)^2\) vanishes when two variables coincide", and then asserts the same distinctness
for a term leaving \(\ell\ge1\) variables on the outer circle.  Two readings of "term" are in
play and they are NOT interchangeable:

  (R) the PAPER's reading.  Its deformation identity is

          oint_{|t|=r_0} = oint_{|t|=R_j} - 2 pi i sum_a Res_{t=zeta_a},

      so a term's residue variables are genuine RESIDUES.  Assigning two of them the same
      root evaluates both at zeta_a, where Delta(t)^2 = prod (t_i - t_j)^2 has a double zero
      against simple poles.  The iterated residue is 0.  The argument is valid.

  (T) a TORUS reading, which is what a contour formalization actually manipulates: each
      residue variable runs over a small circle |t - zeta_a| = eps.  Two variables assigned
      the same root then lie on the SAME circle at DIFFERENT points, so Delta(t)^2 does not
      vanish pointwise anywhere on the contour and the printed reason does not transfer.
      The term still vanishes -- but as an integral, not pointwise.

This script separates the two, so that neither is mistaken for the other:

  (1) Delta(t)^2 is nonzero at essentially every point of the two-variable torus over one
      repeated root -- reading (T)'s obstruction is real;
  (2) the iterated residue at a repeated root is nevertheless exactly 0 -- reading (R) holds;
  (3) the torus integral over that same pair of small circles is 0 too, to quadrature
      accuracy, and equals (2 pi i)^2 times the iterated residue -- so the conclusion is
      true under both readings and only the REASON differs;
  (4) with DISTINCT roots the same term is nonzero, so (2) and (3) are not vacuous.
"""
import mpmath as mp

mp.mp.dps = 30

# A concrete pencil H(t) with simple roots, and the Andreief-type integrand at k = 2:
#     G(t_1, t_2) = Delta(t)^2 * prod_i [ t_i^m * C(t_i) / H(t_i) ]
ROOTS = [mp.mpf("1.0"), mp.mpf("2.5"), mp.mpf("-1.7")]
M_EXP = 2


def H(t):
    v = mp.mpf(1)
    for r in ROOTS:
        v *= (t - r)
    return v


def C(t):
    return 1 + t / 3


def single(t):
    return t ** M_EXP * C(t) / H(t)


def delta2(t1, t2):
    return (t1 - t2) ** 2


def G(t1, t2):
    return delta2(t1, t2) * single(t1) * single(t2)


def circle_int2(c1, r1, c2, r2):
    """(1/(2 pi i))^2 * oint oint G, over two circles."""
    def inner(th1):
        z1 = c1 + r1 * mp.expjpi(2 * th1)
        d1 = 2 * mp.pi * mp.mpc(0, 1) * r1 * mp.expjpi(2 * th1)

        def f2(th2):
            z2 = c2 + r2 * mp.expjpi(2 * th2)
            d2 = 2 * mp.pi * mp.mpc(0, 1) * r2 * mp.expjpi(2 * th2)
            return G(z1, z2) * d2
        return mp.quad(f2, [0, mp.mpf(1) / 2, 1]) * d1
    tot = mp.quad(inner, [0, mp.mpf(1) / 2, 1])
    return tot / (2 * mp.pi * mp.mpc(0, 1)) ** 2


zeta = ROOTS[0]
eps = mp.mpf("0.15")

print("(1) Delta(t)^2 on the two-variable torus over ONE repeated root")
vals = []
for a in range(12):
    for b in range(12):
        if a == b:
            continue                      # the diagonal is a measure-zero coincidence
        t1 = zeta + eps * mp.expjpi(2 * mp.mpf(a) / 12)
        t2 = zeta + eps * mp.expjpi(2 * mp.mpf(b) / 12)
        vals.append(abs(delta2(t1, t2)))
print("    min |Delta^2| off the diagonal = %s   (max = %s)"
      % (mp.nstr(min(vals), 6), mp.nstr(max(vals), 6)))
assert min(vals) > mp.mpf("1e-3"), min(vals)
print("    nonzero at every sampled point: the POINTWISE reason is unavailable here.  OK")

print("\n(2) the iterated residue at the repeated root")
# Res_{t2 = zeta} first: H has a simple zero there.
def after_first(t1):
    return delta2(t1, zeta) * single(t1) * (zeta ** M_EXP * C(zeta) / mp.diff(H, zeta))
# now Res_{t1 = zeta}: after_first carries (t1 - zeta)^2 against the simple pole 1/H(t1)
res2 = mp.quad(lambda th: after_first(zeta + eps * mp.expjpi(2 * th))
               * 2 * mp.pi * mp.mpc(0, 1) * eps * mp.expjpi(2 * th),
               [0, mp.mpf(1) / 2, 1]) / (2 * mp.pi * mp.mpc(0, 1))
print("    Res_{t1=zeta} Res_{t2=zeta} G = %s" % mp.nstr(res2, 8))
assert abs(res2) < mp.mpf("1e-18"), res2
print("    exactly 0: the PAPER's reading is valid.  OK")

print("\n(3) the torus integral over the same pair of small circles")
tor = circle_int2(zeta, eps, zeta, eps * mp.mpf("0.61"))
print("    (1/2 pi i)^2 oint oint G = %s" % mp.nstr(tor, 8))
assert abs(tor) < mp.mpf("1e-15"), tor
print("    also 0 -- as an INTEGRAL, not pointwise.  Both readings reach the same")
print("    conclusion; only the reason differs.  OK")

print("\n(4) non-vacuity: DISTINCT roots give a nonzero term")
tor_d = circle_int2(ROOTS[0], eps, ROOTS[1], eps)
print("    (1/2 pi i)^2 oint oint G at distinct roots = %s" % mp.nstr(tor_d, 8))
assert abs(tor_d) > mp.mpf("1e-6"), tor_d
print("    nonzero, so (2) and (3) are not vacuous.  OK")

print("\nConclusion: the printed proof is correct as written.  Its residue formulation is")
print("reading (R), where the two variables genuinely coincide.  A formalization that")
print("represents a term as a torus integral is in reading (T) and must prove the")
print("vanishing of the integral, since no pointwise zero of Delta(t)^2 is available.")

print("\nALL PASS")
