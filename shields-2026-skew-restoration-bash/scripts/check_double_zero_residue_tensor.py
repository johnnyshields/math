"""Algebraic model of the double-zero step of rs:asymmetric-two-tail (spanning zero board).

Statement tested: in each reading sigma = 1, 2 let F_sigma be the live band (regular at the root
alpha_Z of the zero board) and Z_sigma the zero band, with the rank-one first-row gap
F_sigma - Z_sigma = c_sigma * e_0 (x) rho, the row rho = coframeRow(B) the same in both readings
(common cap product, rho_w = 1).  If the corner of Z_sigma is the zero-board pole, i.e.
Z_sigma[0, w] = -1/chi + (regular), then the residue of Z_sigma at chi = 0 is -e_0 (x) rho(0) in
BOTH readings, so the two residue tensors agree; and the sum of two normalized rank-one residues
(e_0 + d) (x) (rho + e) + (e_0 - d) (x) (rho - e) equals 2 e_0 (x) rho exactly when d (x) e = 0.

Scope: this checks the algebra of the reduction (exact rational arithmetic over sympy, several
random instances including a nonsymmetric row rho and unequal regular parts), not the physical
bands of a skew diagram.  The identity of the physical gap with this form is the content of
`tts_source_gaps` in lean/.

Paper section: E.11, `rs:asymmetric-two-tail` (the double-zero step).
"""
import random
import sys

import sympy as sp

w = 4
chi = sp.symbols("chi")


def rand_poly(deg, rng):
    return sum(sp.Rational(rng.randint(-5, 5), rng.randint(1, 4)) * chi**k for k in range(deg + 1))


def residue_matrix(M):
    """lim_{chi -> 0} chi * M, entrywise."""
    return M.applyfunc(lambda e: sp.limit(sp.simplify(chi * e), chi, 0))


def instance(seed, scale2):
    rng = random.Random(seed)
    e0 = sp.Matrix([[1 if i == 0 else 0 for i in range(w + 1)]])
    rho = sp.Matrix([[rand_poly(2, rng) for _ in range(w + 1)]])
    rho[0, w] = sp.Integer(1)  # rho_w = 1: the corner of the tensor is 1
    F = [sp.Matrix(w + 1, w + 1, lambda i, j: rand_poly(2, rng)) for _ in range(2)]
    a = [rand_poly(1, rng) for _ in range(2)]
    # gap scalar with the corner normalization: Z[0, w] = F[0, w] - c has residue -1
    c = [(scale2[s] + chi * a[s]) / chi for s in range(2)]
    T = e0.T * rho
    Z = [F[s] - c[s] * T for s in range(2)]
    return F, Z, T, c


def main():
    bad = 0
    for seed in range(6):
        F, Z, T, c = instance(seed, (1, 1))
        # corner normalization: residue of the (0, w) entry of Z_sigma is -1 in both readings
        corner = [sp.limit(sp.simplify(chi * Z[s][0, w]), chi, 0) for s in range(2)]
        res = [residue_matrix(Z[s]) for s in range(2)]
        ok_corner = corner == [-1, -1]
        ok_same = sp.simplify(res[0] - res[1]) == sp.zeros(w + 1, w + 1)
        ok_form = sp.simplify(res[0] + T.subs(chi, 0)) == sp.zeros(w + 1, w + 1)
        # first-row support: the residue lives on row 0 only
        ok_row0 = all(res[0][i, j] == 0 for i in range(1, w + 1) for j in range(w + 1))
        print(f"seed {seed}: corner {corner} same={ok_same} form=-e0 rho(0)={ok_form} row0={ok_row0}")
        bad += not (ok_corner and ok_same and ok_form and ok_row0)

    # negative control: unequal pole coefficients violate the corner normalization and the
    # residue tensors then differ, so it is the normalization that forces equality
    F, Z, T, c = instance(0, (1, 2))
    corner = [sp.limit(sp.simplify(chi * Z[s][0, w]), chi, 0) for s in range(2)]
    res = [residue_matrix(Z[s]) for s in range(2)]
    differ = sp.simplify(res[0] - res[1]) != sp.zeros(w + 1, w + 1)
    print(f"control (pole coefficients 1 and 2): corner {corner}, residues differ = {differ}")
    bad += not (differ and corner != [-1, -1])

    # two-board step of rs:terminal-high-blocks: the outer-product sum fixes d (x) e = 0
    d = sp.Matrix(sp.symbols(f"d0:{w + 1}"))
    e = sp.Matrix(sp.symbols(f"e0:{w + 1}"))
    e0v = sp.Matrix([1] + [0] * w)
    rhov = sp.Matrix(sp.symbols(f"r0:{w + 1}"))
    total = (e0v + d) * (rhov + e).T + (e0v - d) * (rhov - e).T - 2 * e0v * rhov.T
    ok_two = sp.simplify(total - 2 * d * e.T) == sp.zeros(w + 1, w + 1)
    print(f"two-board sum minus 2 e0 rho equals 2 d e^T: {ok_two}")
    bad += not ok_two

    print("ALL PASS" if bad == 0 else f"FAIL ({bad})")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
