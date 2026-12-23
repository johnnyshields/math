r"""Paper section 4.2 (Quantized Pick characterization) -- subsec:scalar-pick.

fig:tau-quantization (parameter-measure
quantization), the stem diagram drawn for thm:spectral-image and cor:tau-duality.

Labels covered: thm:spectral-image, eq:residue-quantization,
eq:parameter-measure, eq:tau-Edrei, cor:tau-duality, fig:tau-quantization.

The figure draws tau_mu on [-1,1] for the normalized Schoenberg-Edrei symbol

    f(u) = e^{-gamma u} prod_i (1 - alpha_i u) / prod_j (1 + beta_j u),
    gamma = 1/4,  alpha = (1/4, 1/8, 1/8),  beta = (1/4),

whose Edrei parameters satisfy gamma + sum alpha_i + sum beta_j = 1.  Checks:

  (1) normalization d_1 = 1, parameters nonnegative;
  (2) -f'/f = gamma + sum_i alpha_i/(1-alpha_i u) + sum_j beta_j/(1+beta_j u),
      symbolically in free parameters and for the drawn values;
  (3) the atoms of eq:tau-Edrei are exactly
        (0, 1/4), (1/4, 1/4), (1/8, 1/4), (-1/4, 1/4),
      that eq:parameter-measure reproduces K_mu = -f'/f from them, that the
      total mass is 1, the support lies in [-1,1], and the quantization
      tau_mu({s})/|s| comes out 1, 2, 1 as the figure labels the stems;
  (4) the residue form eq:residue-quantization agrees on this example:
      -Res_{u=lambda} R_mu(u) / |lambda| in N at each nonzero pole;
  (5) cor:tau-duality: tau_{f^vee} = (-s)_# tau_f for f^vee(t) = 1/f(-t),
      the reflection the figure's double arrow draws, and that tau_f is not
      itself reflection-invariant here (so the arrow is not vacuous);
  (6) the drawn stem coordinates equal the computed atoms;
  (7) negative control: a mass 3/2 * |s| atom is rejected by the quantization
      predicate, in both the mass and the residue formulation.
"""

from collections import defaultdict

import sympy as sp
from sympy import Rational as Rat, Integer, residue, simplify, symbols

u, t = symbols('u t')
Z, ONE = Integer(0), Integer(1)

# Drawn parameters (the caption's gamma = 1/4, numerator 1/4, 1/8, 1/8,
# denominator 1/4).
GAMMA = Rat(1, 4)
ALPHAS = [Rat(1, 4), Rat(1, 8), Rat(1, 8)]
BETAS = [Rat(1, 4)]

# The stems as the tikz picture draws them: (s coordinate, height = mass,
# integer written above the stem tip; None marks the gamma atom, which carries
# no quantization constraint).
FIGURE_STEMS = [
    (Rat(-1, 4), Rat(1, 4), 1),
    (Rat(0), Rat(1, 4), None),
    (Rat(1, 8), Rat(1, 4), 2),
    (Rat(1, 4), Rat(1, 4), 1),
]

FAIL = []


def check(name, cond):
    print(f"  [{'ok' if cond else 'FAIL'}] {name}")
    if not cond:
        FAIL.append(name)
    assert cond, name


def f_expr(gamma, alphas, betas, var=u):
    """The normalized Schoenberg-Edrei symbol of thm:spectral-image(1)."""
    e = sp.exp(-gamma * var)
    for a in alphas:
        e *= (1 - a * var)
    for b in betas:
        e /= (1 + b * var)
    return e


def K_partial_fractions(gamma, alphas, betas, var=u):
    """gamma + sum alpha_i/(1-alpha_i u) + sum beta_j/(1+beta_j u)."""
    K = sp.sympify(gamma)
    for a in alphas:
        K += a / (1 - a * var)
    for b in betas:
        K += b / (1 + b * var)
    return K


def tau_atoms(gamma, alphas, betas):
    """The atoms of eq:tau-Edrei, coincident parameters merged."""
    masses = defaultdict(lambda: Rat(0))
    masses[Rat(0)] += gamma
    for a in alphas:
        masses[a] += a
    for b in betas:
        masses[-b] += b
    return {s: m for s, m in masses.items() if m != 0}


def K_from_atoms(atoms, var=u):
    """eq:parameter-measure: integral of d tau(s) / (1 - s u) against atoms."""
    return sum(m / (1 - s * var) for s, m in atoms.items())


def quantized(atoms):
    """The predicate of eq:parameter-measure: tau({s})/|s| in N for s != 0."""
    for s, m in atoms.items():
        if s == 0:
            continue
        q = sp.nsimplify(m / abs(s))
        if not (q.is_Integer and q >= 1):
            return False
    return True


# ---------------------------------------------------------------------------
# (1) normalization
# ---------------------------------------------------------------------------
def run_normalization():
    print("\n=== (1) normalization gamma + sum alpha + sum beta = 1 ===")
    check("gamma >= 0", GAMMA >= 0)
    check("alpha_i >= 0", all(a >= 0 for a in ALPHAS))
    check("beta_j >= 0", all(b >= 0 for b in BETAS))
    d1 = GAMMA + sum(ALPHAS) + sum(BETAS)
    check("d_1 = gamma + sum alpha + sum beta = 1", d1 == 1)
    check("d_1 splits as 1/4 + 1/2 + 1/4", (GAMMA, sum(ALPHAS), sum(BETAS))
          == (Rat(1, 4), Rat(1, 2), Rat(1, 4)))


# ---------------------------------------------------------------------------
# (2) -f'/f = partial fractions   (proof of thm:spectral-image)
# ---------------------------------------------------------------------------
def run_logderivative():
    print("\n=== (2) -f'/f = gamma + sum a/(1-a u) + sum b/(1+b u) ===")
    g, a1, a2, a3, b1 = symbols('g a1 a2 a3 b1', positive=True)
    f = f_expr(g, [a1, a2, a3], [b1])
    lhs = -sp.diff(f, u) / f
    rhs = K_partial_fractions(g, [a1, a2, a3], [b1])
    check("symbolic in free parameters", simplify(lhs - rhs) == 0)

    fN = f_expr(GAMMA, ALPHAS, BETAS)
    lhsN = -sp.diff(fN, u) / fN
    rhsN = K_partial_fractions(GAMMA, ALPHAS, BETAS)
    check("drawn parameters", simplify(lhsN - rhsN) == 0)
    check("f(0) = 1", simplify(fN.subs(u, 0) - 1) == 0)
    check("K_mu(0) = 1", simplify(rhsN.subs(u, 0) - 1) == 0)


# ---------------------------------------------------------------------------
# (3) the atoms of eq:tau-Edrei are the figure's stems
# ---------------------------------------------------------------------------
def run_atoms():
    print("\n=== (3) eq:tau-Edrei atoms, eq:parameter-measure, quantization ===")
    atoms = tau_atoms(GAMMA, ALPHAS, BETAS)
    expected = {Rat(0): Rat(1, 4), Rat(1, 4): Rat(1, 4),
                Rat(1, 8): Rat(1, 4), Rat(-1, 4): Rat(1, 4)}
    check("atom list is exactly {(0,1/4),(1/4,1/4),(1/8,1/4),(-1/4,1/4)}",
          atoms == expected)
    check("the s=1/8 mass is 2 * 1/8 (coincident alpha_2 = alpha_3)",
          atoms[Rat(1, 8)] == 2 * Rat(1, 8))
    check("tau total mass = 1", sum(atoms.values()) == 1)
    check("supp tau in [-1,1]", all(-1 <= s <= 1 for s in atoms))

    K_atoms = K_from_atoms(atoms)
    K_pf = K_partial_fractions(GAMMA, ALPHAS, BETAS)
    check("eq:parameter-measure reproduces K_mu = -f'/f from the atoms",
          simplify(K_atoms - K_pf) == 0)

    quant = {s: sp.nsimplify(m / abs(s)) for s, m in atoms.items() if s != 0}
    check("quantization integers are 1 at -1/4, 2 at 1/8, 1 at 1/4",
          quant == {Rat(-1, 4): Integer(1), Rat(1, 8): Integer(2),
                    Rat(1, 4): Integer(1)})
    check("quantization predicate accepts tau_mu", quantized(atoms))


# ---------------------------------------------------------------------------
# (4) residue form eq:residue-quantization
# ---------------------------------------------------------------------------
def run_residues():
    print("\n=== (4) eq:residue-quantization: -Res R_mu / |lambda| in N ===")
    atoms = tau_atoms(GAMMA, ALPHAS, BETAS)
    R = u * K_partial_fractions(GAMMA, ALPHAS, BETAS)
    for s, m in sorted(atoms.items()):
        if s == 0:
            continue
        lam = 1 / s
        val = sp.nsimplify(-residue(R, u, lam) / abs(lam))
        check(f"pole lambda = 1/({s}) = {lam}: -Res/|lambda| = {val} in N",
              val.is_Integer and val >= 1)
        check(f"pole lambda = {lam}: -Res/|lambda| = tau({s})/|{s}|",
              simplify(val - m / abs(s)) == 0)
    check("R_mu(0) = 0", simplify(R.subs(u, 0)) == 0)


# ---------------------------------------------------------------------------
# (5) cor:tau-duality: the reflection the figure draws
# ---------------------------------------------------------------------------
def run_duality():
    print("\n=== (5) cor:tau-duality: tau_{f^vee} = (-s)_# tau_f ===")
    f = f_expr(GAMMA, ALPHAS, BETAS, var=t)
    fdual = 1 / f.subs(t, -t)
    # f^vee is again a normalized Schoenberg-Edrei symbol with alpha, beta swapped.
    gamma_d, alphas_d, betas_d = GAMMA, list(BETAS), list(ALPHAS)
    check("f^vee(t) = 1/f(-t) is the symbol with alpha, beta swapped",
          simplify(fdual - f_expr(gamma_d, alphas_d, betas_d, var=t)) == 0)
    check("f^vee is normalized", gamma_d + sum(alphas_d) + sum(betas_d) == 1)

    tau_f = tau_atoms(GAMMA, ALPHAS, BETAS)
    tau_dual = tau_atoms(gamma_d, alphas_d, betas_d)
    pushforward = {-s: m for s, m in tau_f.items()}
    check("tau_{f^vee} = (-s)_# tau_f", tau_dual == pushforward)
    check("tau_{f^vee} atoms are {(0,1/4),(1/4,1/4),(-1/8,1/4),(-1/4,1/4)}",
          tau_dual == {Rat(0): Rat(1, 4), Rat(1, 4): Rat(1, 4),
                       Rat(-1, 8): Rat(1, 4), Rat(-1, 4): Rat(1, 4)})
    check("tau_{f^vee} is quantized", quantized(tau_dual))
    # The drawn tau_f is not reflection-invariant, so the arrow is not vacuous.
    check("tau_f is not symmetric about 0 (reflection is nontrivial here)",
          tau_f != pushforward)
    # Reflection is an involution on the atom data.
    check("(-s)_# applied twice returns tau_f",
          {-s: m for s, m in tau_dual.items()} == tau_f)


# ---------------------------------------------------------------------------
# (6) the drawn stems equal the computed atoms
# ---------------------------------------------------------------------------
def run_figure_coordinates():
    print("\n=== (6) drawn stem coordinates == computed atoms ===")
    atoms = tau_atoms(GAMMA, ALPHAS, BETAS)
    drawn = {s: h for s, h, _ in FIGURE_STEMS}
    check("stem positions and heights match the atoms", drawn == atoms)
    check("stem heights sum to 1 (total mass drawn)",
          sum(h for _, h, _ in FIGURE_STEMS) == 1)
    check("all stems lie in [-1,1] (the drawn axis range)",
          all(-1 <= s <= 1 for s, _, _ in FIGURE_STEMS))
    for s, h, label in FIGURE_STEMS:
        if s == 0:
            check("origin stem carries the gamma mass and no integer label",
                  h == GAMMA and label is None)
        else:
            check(f"stem at s={s} is labeled {label} = tau({s})/|{s}|",
                  sp.nsimplify(h / abs(s)) == label)
    check("exactly one stem is unlabelled (the gamma atom)",
          sum(1 for _, _, lab in FIGURE_STEMS if lab is None) == 1)
    check("the multiplicity-2 stem is the one at s=1/8",
          [s for s, _, lab in FIGURE_STEMS if lab == 2] == [Rat(1, 8)])


# ---------------------------------------------------------------------------
# (7) negative control
# ---------------------------------------------------------------------------
def run_negative_control():
    print("\n=== (7) negative control: non-quantized mass is rejected ===")
    bad = {Rat(0): Rat(1, 4), Rat(1, 2): Rat(3, 4)}   # 3/4 = (3/2) * 1/2
    check("bad measure still has total mass 1", sum(bad.values()) == 1)
    check("bad atom ratio is 3/2, not in N",
          sp.nsimplify(bad[Rat(1, 2)] / abs(Rat(1, 2))) == Rat(3, 2))
    check("quantization predicate rejects the bad measure", not quantized(bad))
    # Same rejection in the residue formulation eq:residue-quantization.
    Rbad = u * K_from_atoms(bad)
    val = sp.nsimplify(-residue(Rbad, u, 2) / abs(2))
    check("residue test also gives 3/2 (not in N)",
          val == Rat(3, 2) and not val.is_Integer)
    # The predicate is not vacuously false: it accepts the drawn measure.
    check("predicate separates the drawn measure from the bad one",
          quantized(tau_atoms(GAMMA, ALPHAS, BETAS)) and not quantized(bad))


if __name__ == '__main__':
    run_normalization()
    run_logderivative()
    run_atoms()
    run_residues()
    run_duality()
    run_figure_coordinates()
    run_negative_control()
    if FAIL:
        print("\n*** FAILURES:", FAIL)
        raise SystemExit(1)
    print("\nALL CHECKS PASSED")
