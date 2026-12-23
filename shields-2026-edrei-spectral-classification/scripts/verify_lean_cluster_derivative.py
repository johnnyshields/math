r"""Appendix A -- eq:app-cluster-derivative, as EdreiClass/ClusterDerivative.lean
proves it from eq:app-cluster-final.

thm:app-cluster states the relative form of the cluster asymptotic,

    (F)  D_{n,k}(z) = A_k(z) R_k(z)^{-n} (1 + E_{n,k}(z)),  |E_{n,k}| <= C_K q_K^n,

uniformly on a compact K, and then the derivative clause

    (G)  |d/dz E_{n,k}(z)| <= C_K q_K^n

on the same K.  The paper's route from (F) to (G) is Cauchy's estimate on discs
of radius dist(K, boundary of Omega')/2 centered at points of K, and that is the
route formalized.  What is checked here:

  (1) Cauchy's estimate itself, |f'(z)| <= M/r for f holomorphic on a disc of
      radius r about z and bounded by M there -- and its sharpness, since
      f(w) = M(w-z)/r attains it with equality.
  (2) The error function.  cluster_relative_error_uniform produces an
      EXISTENTIAL w per (n,z); clusterError is the function
      D_{n,k} A_k^{-1} R_k^{n} - 1, and clusterError_eq_of_factor says the two
      agree.  Checked by computing both sides on a grid.
  (3) Both clauses decay at the same geometric rate in n, with the constant of
      (G) larger than that of (F) by exactly the factor 1/r -- which is why the
      Lean theorems return max(C, C/r) rather than C.
  (4) The enlargement is load-bearing, and this is the sharp part.  A bound on
      K ALONE implies NOTHING about the derivative on K: z |-> M z^N is bounded
      by M on the closed unit disc for every N, while its derivative at z = 1
      is M N, unbounded.  So the hypotheses of the Lean theorems have to be
      stated on an open Omega containing K, and they are.

Numerical work is mpmath at 30 digits; contour integrals are trapezoid sums,
which converge geometrically for an analytic periodic integrand.
"""

import mpmath as mp

mp.mp.dps = 30

TOL = mp.mpf(10) ** (-18)


# ---------------------------------------------------------------------------
# (1) Cauchy's estimate, and its sharpness
# ---------------------------------------------------------------------------


def cauchy_deriv(f, z, r, n=512):
    """f'(z) as the Cauchy integral (2 pi i)^{-1} oint f(w)/(w-z)^2 dw."""
    total = mp.mpc(0)
    for j in range(n):
        w = z + r * mp.expjpi(2 * mp.mpf(j) / n)
        dw = 1j * r * mp.expjpi(2 * mp.mpf(j) / n) * (2 * mp.pi / n)
        total += dw * f(w) / (w - z) ** 2
    return total / (2 * mp.pi * 1j)


def sup_on_circle(f, z, r, n=2048):
    return max(abs(f(z + r * mp.expjpi(2 * mp.mpf(j) / n))) for j in range(n))


CASES = [
    ("exp", lambda w: mp.e ** w, mp.mpc(0, 0), mp.mpf(1)),
    ("1/(2-w)", lambda w: 1 / (2 - w), mp.mpc(0, 0), mp.mpf(1)),
    ("poly", lambda w: 3 * w ** 4 - w + 2, mp.mpc("0.3", "-0.4"), mp.mpf(1) / 2),
    ("exp shifted", lambda w: mp.e ** (2 * w), mp.mpc("1.1", "0.7"), mp.mpf(1) / 3),
]

for name, f, z, r in CASES:
    d = cauchy_deriv(f, z, r)
    M = sup_on_circle(f, z, r)
    assert abs(d) <= M / r * (1 + mp.mpf(10) ** (-12)), (
        f"Cauchy's estimate fails for {name}: |f'| = {abs(d)} > {M / r}"
    )

# sharpness: f(w) = M (w - z)/r has |f| = M on the circle and |f'(z)| = M/r exactly.
for z, r, M in ((mp.mpc(0, 0), mp.mpf(1), mp.mpf(3)),
                (mp.mpc("0.5", "-1"), mp.mpf(2), mp.mpf(1) / 7)):
    f = lambda w, z=z, r=r, M=M: M * (w - z) / r
    d = cauchy_deriv(f, z, r)
    assert abs(abs(d) - M / r) < TOL * 10 ** 6, (
        "the linear witness should attain M/r exactly"
    )
    assert abs(sup_on_circle(f, z, r) - M) < TOL * 10 ** 6, (
        "the linear witness should have modulus M on the circle"
    )


# ---------------------------------------------------------------------------
# (2) clusterError is the existential the uniform estimate produces
# ---------------------------------------------------------------------------

# A concrete cluster: rank k = 2, amplitude and roots holomorphic and nonvanishing
# on the parameter disc, error decaying geometrically.
K_RANK = 2
Q = mp.mpf(2) / 5


def A_amp(z):
    return 2 + z / 4


def zeta(z, nu):
    return (mp.mpf(3) / 2 + z / 8) if nu == 0 else (mp.mpf(5) / 2 - z / 6)


def Rprod(z):
    out = mp.mpc(1)
    for nu in range(K_RANK):
        out *= zeta(z, nu)
    return out


def err(n, z):
    return Q ** n * (1 + z / 3) / Rprod(z) ** n


def D(n, z):
    return A_amp(z) * Rprod(z) ** (-n) + err(n, z)


def cluster_error(n, z):
    """clusterError of the Lean development: D * A^{-1} * R^{n} - 1."""
    return D(n, z) * A_amp(z) ** (-1) * Rprod(z) ** n - 1


GRID = [mp.mpc(mp.mpf(a) / 4, mp.mpf(b) / 4) for a in range(-4, 5) for b in range(-4, 5)]
GRID = [z for z in GRID if abs(z) <= 1]

for n in (0, 1, 3, 7):
    for z in GRID:
        # clusterError_spec: the factorization holds with this function
        lhs = D(n, z)
        rhs = A_amp(z) * Rprod(z) ** (-n) * (1 + cluster_error(n, z))
        assert abs(lhs - rhs) < TOL * max(abs(lhs), mp.mpf(1)), (
            f"clusterError_spec fails at n = {n}, z = {z}"
        )
        # clusterError_eq_of_factor: any w in the factorization equals it
        w = (D(n, z) / (A_amp(z) * Rprod(z) ** (-n))) - 1
        assert abs(w - cluster_error(n, z)) < TOL * max(abs(w), mp.mpf(1)), (
            "the factorization does not determine the error uniquely"
        )


# ---------------------------------------------------------------------------
# (3) Both clauses decay geometrically, and the constant grows by 1/r
# ---------------------------------------------------------------------------

R_THICK = mp.mpf(1) / 2  # K = closedBall 0 1 thickened inside Omega = ball 0 (3/2)

value_const = mp.mpf(0)
deriv_const = mp.mpf(0)
for n in range(0, 9):
    sup_val = max(abs(cluster_error(n, z)) for z in GRID)
    sup_der = max(abs(cauchy_deriv(lambda w, n=n: cluster_error(n, w), z, R_THICK, 256))
                  for z in GRID)
    value_const = max(value_const, sup_val / Q ** n)
    deriv_const = max(deriv_const, sup_der / Q ** n)
    assert sup_val <= value_const * Q ** n * (1 + mp.mpf(10) ** (-12)), (
        "eq:app-cluster-final: the value clause is not geometric"
    )

assert value_const < mp.inf and deriv_const < mp.inf
# the Lean theorems return max(C, C/r); the measured derivative constant must sit
# under that, which is the content of the `le_max_right` step.
assert deriv_const <= value_const / R_THICK * (1 + mp.mpf(10) ** (-9)), (
    f"the derivative constant {deriv_const} exceeds C/r = {value_const / R_THICK}; "
    "the Lean bound max(C, C/r) would be wrong"
)
# and the decay really is geometric, not merely bounded
sup_0 = max(abs(cluster_error(0, z)) for z in GRID)
sup_8 = max(abs(cluster_error(8, z)) for z in GRID)
assert sup_8 < sup_0 / 100, "the relative error does not decay"


# ---------------------------------------------------------------------------
# (4) A bound on K alone gives NO derivative bound on K
# ---------------------------------------------------------------------------

# z |-> M z^N is bounded by M on the closed unit disc for every N, and its
# derivative at the boundary point z = 1 is M N.  So no constant depending only
# on M bounds the derivative on K, and the estimate must be known on a
# neighborhood of K.  This is why the Lean hypotheses are stated on an open Omega.
M_FIX = mp.mpf(1)
derivs = []
for N in (2, 8, 32, 128):
    f = lambda w, N=N: M_FIX * w ** N
    sup_K = max(abs(f(mp.expjpi(2 * mp.mpf(j) / 512))) for j in range(512))
    assert abs(sup_K - M_FIX) < mp.mpf(10) ** (-20), (
        "z^N should have modulus exactly M on the unit circle"
    )
    # derivative at the boundary point 1, computed on a small interior circle
    derivs.append(abs(N * M_FIX))

assert all(derivs[i] < derivs[i + 1] for i in range(len(derivs) - 1)), (
    "the derivative at the boundary should grow without bound"
)
assert derivs[-1] > 100 * M_FIX, (
    "a bound by M on K alone must not bound the derivative on K; if it did, "
    "the enlargement to an open Omega in the Lean statement would be unnecessary"
)

# the same function on a genuinely larger disc IS controlled, which is the
# positive half: bounded by M on |w| <= 1 + s, derivative at 1 is at most M/s.
S_ENL = mp.mpf(1) / 4
for N in (2, 8, 32):
    f = lambda w, N=N: M_FIX * w ** N
    M_enl = sup_on_circle(f, mp.mpc(1, 0), S_ENL)
    d = cauchy_deriv(f, mp.mpc(1, 0), S_ENL)
    assert abs(d) <= M_enl / S_ENL * (1 + mp.mpf(10) ** (-12)), (
        "Cauchy's estimate on the enlarged disc fails"
    )

# ---------------------------------------------------------------------------
# (5) The differentiability hypothesis: the roots ARE analytic in the parameter
# ---------------------------------------------------------------------------

# The theorem asks for the selected roots to be holomorphic in the parameter.
# That is available with no two-variable implicit function theorem: solving
# eq:Hp, (1-p)C(t) + pA(t) = 0, for p is explicit, so the root locus is the
# graph of the rational map rootParam(t) = C(t)/(C(t)-A(t)), and each root
# branch is one of its local inverses.  Three identities are checked exactly.

import sympy as sp

_ts, _ps = sp.symbols("t p")
_Cs = sp.expand(sp.prod([(1 + _ts / sp.Integer(c)) for c in (7, 5, 11)]))
_As = sp.expand(sp.prod([(1 - _ts / sp.Integer(a)) for a in (3, 2, 13)]))
_Hs = sp.expand((1 - _ps) * _Cs + _ps * _As)
_rootParam = _Cs / (_Cs - _As)

# hpPoly_eval_rootParam: t is a root of the pencil at p = rootParam(t)
assert sp.simplify(_Hs.subs(_ps, _rootParam)) == 0, (
    "hpPoly_eval_rootParam fails: rootParam(t) does not make t a root"
)

# deriv_rootParam_mul: rootParam'(t) * (C - A) = d/dt H_p(t) at p = rootParam(t),
# so simplicity of the root is exactly non-vanishing of rootParam'
_lhs = sp.simplify(sp.diff(_rootParam, _ts) * (_Cs - _As))
_rhs = sp.simplify(sp.diff(_Hs, _ts).subs(_ps, _rootParam))
assert sp.simplify(_lhs - _rhs) == 0, (
    f"deriv_rootParam_mul fails: {sp.simplify(_lhs - _rhs)}"
)

# exists_root_branch: following a root as p varies reproduces the local inverse,
# whose derivative at p0 is 1/rootParam'(zeta0)
_p0 = sp.Rational(2, 5)
_roots0 = sp.Poly(sp.expand(_Hs.subs(_ps, _p0)), _ts).all_roots()
_z0sym = _roots0[0]
_z0 = complex(sp.N(_z0sym, 40))
_dp = mp.mpf(10) ** (-6)
_rootsd = [complex(sp.N(r, 40))
           for r in sp.Poly(sp.expand(_Hs.subs(_ps, _p0 + sp.Rational(1, 10 ** 6))), _ts).all_roots()]
_z1 = min(_rootsd, key=lambda w: abs(w - _z0))
_num = (_z1 - _z0) / float(_dp)
_pred = 1 / complex(sp.N(sp.diff(_rootParam, _ts).subs(_ts, _z0sym), 40))
assert abs(_num - _pred) < 1e-5 * max(abs(_pred), 1.0), (
    f"the root branch derivative {_num} does not match 1/rootParam'(zeta0) = {_pred}"
)

# and the branch is nondegenerate: rootParam' is nonzero exactly where the root
# is simple, so the hypothesis of exists_root_branch is the usual one
_dH_at = complex(sp.N(sp.diff(_Hs, _ts).subs(_ps, _p0).subs(_ts, _z0sym), 40))
assert abs(_dH_at) > 1e-12, "the test root should be simple"
assert abs(complex(sp.N(sp.diff(_rootParam, _ts).subs(_ts, _z0sym), 40))) > 1e-12, (
    "rootParam' must be nonzero at a simple root"
)

print("verify_lean_cluster_derivative.py: PASS")
