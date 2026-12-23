r"""Section 7 and Appendix A -- the amplitude along the root branches, as
EdreiClass/AmplitudeBranch.lean composes it.

thm:app-cluster carries holomorphy of A_k in the parameter as a hypothesis.
EdreiClass/ClusterDerivative.lean produces analytic root branches
(exists_root_branch, the local inverse of the root-locus map
rootParam(t) = C(t)/(C(t)-A(t))) and EdreiClass/Confluence.lean the product step
of lem:app-confluent-amplitude (amplitude_prod_analyticAt); AmplitudeBranch
composes them into analyticAt_amplitude_comp.  Checked here:

  (1) The branch p -> zeta(p) is analytic and is that local inverse: a loop
      integral around a small circle in p vanishes, and the difference quotient
      converges to 1/rootParam'(zeta).
  (2) The composite p -> A_S(p) of eq:Asubset is analytic where the theorem says
      it is: zero loop integral, convergent difference quotient, and Cauchy's
      estimate |A_S'| <= sup|A_S|/r on the same circle -- the estimate
      ClusterDerivative then uses.
  (3) eq:Asubset-closed: the residue form and the residue-FREE form agree.  That
      is what makes continuation through a collision a statement about symmetric
      functions rather than about any one branch.
  (4) The simple-locus hypothesis is NOT removable.  At a collision parameter a
      single branch has a square-root singularity: its increment scales like
      sqrt(dp) rather than dp and its difference quotient diverges, so no
      analytic branch exists there.  The same measurement off the collision gives
      the analytic scaling, which shows the test discriminates.

The pencil is the polynomial one of eq:Hp, H_p = (1-p)C + pA with

    C(t) = (1+t/7)(1+t/5)(1+t/11),  A(t) = (1-t/3)(1-t/2)(1-t/13),

the same pencil the other verify_lean_* scripts use; the packet is all three
roots.  Roots are found with mpmath.polyroots at 40 digits, so the parameter may
be complex; the collision parameters are the roots of the discriminant, taken
exactly from sympy.
"""

import mpmath as mp
import sympy as sp

mp.mp.dps = 40

C_INV = [7, 5, 11]
A_INV = [3, 2, 13]
K_RANK = 3


# ---------------------------------------------------------------------------
# The pencil, numerically
# ---------------------------------------------------------------------------


def _poly_coeffs(inv, sign):
    """Coefficients (highest first) of prod (1 + sign*t/c)."""
    co = [mp.mpf(1)]
    for c in inv:
        nxt = [mp.mpf(0)] * (len(co) + 1)
        for i, a in enumerate(co):
            nxt[i] += a
            nxt[i + 1] += a * sign / c
        co = nxt
    return list(reversed(co))


C_CO = _poly_coeffs(C_INV, 1)
A_CO = _poly_coeffs(A_INV, -1)


def _ev(co, z):
    out = mp.mpc(0)
    for a in co:
        out = out * z + a
    return out


def _dco(co):
    n = len(co) - 1
    return [co[i] * (n - i) for i in range(n)]


dC_CO, dA_CO = _dco(C_CO), _dco(A_CO)


def Cp(z):
    return _ev(C_CO, z)


def Ap(z):
    return _ev(A_CO, z)


def dCp(z):
    return _ev(dC_CO, z)


def dAp(z):
    return _ev(dA_CO, z)


def H_coeffs(pv):
    return [(1 - pv) * c + pv * a for c, a in zip(C_CO, A_CO)]


def roots_at(pv):
    return mp.polyroots(H_coeffs(pv), maxsteps=200, extraprec=200)


def branch(pv, near):
    """The root of H_p closest to `near`: the analytic branch, followed locally."""
    return min(roots_at(pv), key=lambda z: abs(z - near))


def rootParam(z):
    """The root-locus map of ClusterDerivative: p = C(t)/(C(t)-A(t))."""
    return Cp(z) / (Cp(z) - Ap(z))


def d_rootParam(z):
    num = dCp(z) * (Cp(z) - Ap(z)) - Cp(z) * (dCp(z) - dAp(z))
    return num / (Cp(z) - Ap(z)) ** 2


def symbol_deriv(z):
    """f' = (A/C)' at z."""
    return (dAp(z) * Cp(z) - Ap(z) * dCp(z)) / Cp(z) ** 2


P0 = mp.mpf(2) / 5
BASE = roots_at(P0)
assert len(BASE) == K_RANK

# every root simple at P0, and none of them zero or a zero of C
gaps0 = [abs(BASE[i] - BASE[j]) for i in range(3) for j in range(i + 1, 3)]
assert min(gaps0) > mp.mpf(1) / 10, "the base parameter must be well off the collision locus"
assert all(abs(z) > mp.mpf(1) / 100 for z in BASE), "no selected root may be zero"
assert all(abs(Cp(z)) > mp.mpf(1) / 100 for z in BASE), "no selected root may be a zero of C"
assert all(abs(symbol_deriv(z)) > mp.mpf(1) / 1000 for z in BASE), (
    "no residue denominator may vanish at the base parameter"
)

RAD = mp.mpf(1) / 200


def loop_integral(f, centre, radius, n=64):
    total = mp.mpc(0)
    for j in range(n):
        u = mp.expjpi(2 * mp.mpf(j) / n)
        dz = 1j * radius * u * (2 * mp.pi / n)
        total += dz * f(centre + radius * u)
    return total


# ---------------------------------------------------------------------------
# (1) The root branch is analytic, and is the local inverse of rootParam
# ---------------------------------------------------------------------------

for nu, z0 in enumerate(BASE):
    # rootParam sends the root back to the parameter: the graph identity
    assert abs(rootParam(z0) - P0) < mp.mpf(10) ** (-25), (
        f"rootParam(zeta_{nu}) = {rootParam(z0)} != p0"
    )
    # analytic => the loop integral around a small circle in p vanishes
    val = loop_integral(lambda w: branch(w, z0), P0, RAD)
    assert abs(val) < mp.mpf(10) ** (-12), (
        f"branch {nu} is not analytic at p0: loop integral {val}"
    )
    # and its derivative is 1/rootParam'(zeta): exists_root_branch's content
    dp = mp.mpf(10) ** (-10)
    num = (branch(P0 + dp, z0) - z0) / dp
    pred = 1 / d_rootParam(z0)
    assert abs(num - pred) < mp.mpf(10) ** (-6) * max(abs(pred), mp.mpf(1)), (
        f"branch {nu}: dz/dp = {num} does not match 1/rootParam'(zeta) = {pred}"
    )


# ---------------------------------------------------------------------------
# (2) The composite amplitude is analytic where the theorem says it is
# ---------------------------------------------------------------------------


def amplitude_at(pv):
    """eq:Asubset along the branches through BASE, at the parameter pv."""
    zs = [branch(pv, z0) for z0 in BASE]
    out = mp.mpc((-1) ** (K_RANK * (K_RANK + 1) // 2))
    vand = mp.mpc(1)
    for a in range(K_RANK):
        for b in range(a + 1, K_RANK):
            vand *= zs[b] - zs[a]
    out *= vand ** 2
    for z in zs:
        out *= z ** (-K_RANK) / (pv * symbol_deriv(z))
    return out


amp0 = amplitude_at(P0)
assert abs(amp0) > mp.mpf(10) ** (-12), "the amplitude should not vanish on the simple locus"

loop = loop_integral(amplitude_at, P0, RAD)
assert abs(loop) < mp.mpf(10) ** (-10) * abs(amp0), (
    f"the composite amplitude is not analytic at p0: loop integral {loop}"
)

quots = []
for e in (6, 8, 10):
    h = mp.mpf(10) ** (-e)
    quots.append((amplitude_at(P0 + h) - amp0) / h)
for i in range(len(quots) - 1):
    assert abs(quots[i + 1] - quots[i]) < mp.mpf(10) ** (-4) * max(abs(quots[-1]), mp.mpf(1)), (
        "the amplitude difference quotient does not converge"
    )

sup_circ = max(abs(amplitude_at(P0 + RAD * mp.expjpi(2 * mp.mpf(j) / 64))) for j in range(64))
assert abs(quots[-1]) <= sup_circ / RAD * (1 + mp.mpf(10) ** (-6)), (
    "Cauchy's estimate fails for the composite amplitude"
)


# ---------------------------------------------------------------------------
# (3) eq:Asubset-closed: the residue-free form agrees
# ---------------------------------------------------------------------------

# the packet is all three roots, so W_S = H_p / lead and Psi_S is the leading
# coefficient; eq:Asubset-closed reads A_S = (-1)^k R_S^{-k} prod C(zeta)/Psi.
lead = H_coeffs(P0)[0]
Rprod = mp.mpc(1)
for z in BASE:
    Rprod *= z
closed = mp.mpc((-1) ** K_RANK) * Rprod ** (-K_RANK)
for z in BASE:
    closed *= Cp(z) / lead
assert abs(closed - amp0) < mp.mpf(10) ** (-15) * max(abs(amp0), mp.mpf(1)), (
    f"eq:Asubset-closed disagrees with eq:Asubset: {closed} vs {amp0}"
)


# ---------------------------------------------------------------------------
# (4) At a collision a single branch is NOT analytic
# ---------------------------------------------------------------------------

_t, _p = sp.symbols("t p")
_C = sp.expand(sp.prod([(1 + _t / sp.Integer(c)) for c in C_INV]))
_A = sp.expand(sp.prod([(1 - _t / sp.Integer(a)) for a in A_INV]))
_H = sp.expand((1 - _p) * _C + _p * _A)
_disc = sp.Poly(sp.simplify(sp.discriminant(_H, _t)), _p)
_pstars = [complex(sp.N(r, 40)) for r in _disc.all_roots()]
_pstars = [z for z in _pstars if abs(z.imag) < 1e-12 and 0.01 < z.real < 0.99]
assert _pstars, "no real collision parameter in range; pick another pencil"
PSTAR = mp.mpf(str(_pstars[0].real))

rs_star = roots_at(PSTAR)
gaps = sorted(abs(rs_star[i] - rs_star[j]) for i in range(3) for j in range(i + 1, 3))
assert gaps[0] < mp.mpf(10) ** (-6), (
    f"the discriminant root {PSTAR} is not a collision: gaps {gaps}"
)

pair = min(((i, j) for i in range(3) for j in range(i + 1, 3)),
           key=lambda ij: abs(rs_star[ij[0]] - rs_star[ij[1]]))
zc = rs_star[pair[0]]

# the increment of a colliding branch scales like sqrt(dp), not like dp:
# shrinking dp by 10^2 shrinks the increment by about 10, not by 10^2.
incs = [abs(branch(PSTAR + mp.mpf(10) ** (-e), zc) - zc) for e in (4, 6, 8)]
for i in range(len(incs) - 1):
    ratio = incs[i] / incs[i + 1]
    assert 5 < ratio < 20, (
        f"the colliding branch increment scales by {ratio} per two decades of dp; "
        "a square-root singularity gives about 10, an analytic branch about 100"
    )

# so the difference quotient diverges
dq = [incs[i] / mp.mpf(10) ** (-(4 + 2 * i)) for i in range(len(incs))]
assert all(dq[i] < dq[i + 1] for i in range(len(dq) - 1)) and dq[-1] > 100 * dq[0], (
    "the difference quotient of a colliding branch must diverge, so no analytic "
    "branch exists there and the simple-locus hypothesis is not removable"
)

# the same measurement off the collision gives the analytic scaling, so the test
# discriminates rather than always firing
incs_ok = [abs(branch(P0 + mp.mpf(10) ** (-e), BASE[0]) - BASE[0]) for e in (4, 6, 8)]
for i in range(len(incs_ok) - 1):
    ratio = incs_ok[i] / incs_ok[i + 1]
    assert ratio > 50, (
        f"off the collision the increment should scale linearly (ratio ~100), got {ratio}"
    )

print("verify_lean_amplitude_branch.py: PASS")
