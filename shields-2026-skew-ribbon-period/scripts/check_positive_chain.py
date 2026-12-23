r"""Paper section `app:aligned` (Aligned reconstruction before minimality).

Chain of the positive coincident section calibration (prop:noncell-realization,
eq:positive-section, eq:phi, eq:exact-corner-transport), ordinary-(a) marks (phases (tau, tau)).
For every probe Row_j o E, j = 1, 2, 3, at exact rational points of the section, with M the
Jacobi-Trudi matrix of the probe at the section labels, i0 the contact row (xi_{i0} = jq + tau),
cof_k the minor deleting row k and the last column, and c = G^dagger / S(z^q) on the zeta list:

  (S1) M c vanishes at every row but i0, and (M c)_{i0} = l_tau Y_j;
  (DET) det M = (-1)^(i0+n) l_tau Y_j cof_{i0};
  (UC) l_tau (-1)^(i0) cof_{i0} c_1 = xi cof_0, with c_1 = (-1)^(r_1-1) Theta C and
       xi = (-1)^(r_2-r_1) A B C, all at the raw low labels;
  (CAL) A^(j-1) (-1)^(i0+n) l_tau cof_{i0} = xi^j, hence Phi_eta(h_j) = A^(j-1) det M = xi^j Y_j;
  (TOP) (-1)^n cof_0 = d s_P / d h_{xi_0}, equal to (-1)^(r_j-1) Theta C^j B^(j-1) at the section.
"""
import random
from fractions import Fraction as Fr
from check_positive_probe_structure import section, det
from check_positive_mu import schur_any
from check_positive_section import schur, window
from check_positive_proper_det import corner_factors
from check_row_probe_caps import legal_marks, probe, is_skew, connected, random_skew, content, betas


def sub_det(M, i0):
    rows = [r[:-1] for k, r in enumerate(M) if k != i0]
    return det(rows) if rows else Fr(1)


def main(marks=8):
    rng = random.Random(2024); seen = set(); tries = 0; n = 0; ntotal = 0; tenplus = 0
    while n < marks and tries < 400000:
        tries += 1
        E = random_skew(rng, rng.randint(2, 5))
        if E in seen or not is_skew(E) or not connected(E) or not 2 <= len(E) <= 11:
            continue
        seen.add(E)
        rows = len({x[0] for x in E})
        for w, v, ph in legal_marks(E):
            if ph is None or ph[0] != ph[1] or not 0 < ph[0] < w or v[0] != 2 - rows:
                continue
            if not all(is_skew(probe(E, v, j)) and connected(probe(E, v, j)) for j in (1, 2, 3)):
                continue
            tau = ph[0]
            Km, Kp, What, Ohat = corner_factors(E, w, v)
            W = window(E, w, v)[0]
            rj = {j: len({x[0] for x in probe(E, v, j)}) for j in (1, 2, 3)}
            done = False
            for trial in range(2):
                Y = [Fr(1)] + [Fr(rng.randint(1, 7), rng.randint(1, 3)) for _ in range(3)]
                S = [Fr(1)] + [Fr(rng.randint(-6, 6), rng.randint(1, 3)) for _ in range(3)]
                out = None
                for seed in range(1, 30):
                    out = section(E, w, v, tau, seed, Y, S)
                    if out:
                        break
                if not out:
                    break
                q, P, H, Gp, nc = out
                hv = {m: H[m] for m in range(1, nc)}
                low = {m: hv[m] for m in range(1, q)}
                # l_tau = coefficient of z^tau in l = [H_0 g]_{<q}: recover from the contact residual
                Th = schur_any(Km, low) * schur_any(Kp, low)
                B = schur_any(What, low); C = schur_any(Ohat, low); A = schur(W, low)
                xi = (-1) ** (rj[2] - rj[1]) * A * B * C
                c1 = (-1) ** (rj[1] - 1) * Th * C
                hf = lambda m: Fr(0) if m < 0 else (Fr(1) if m == 0 else H[m])
                ltau = None
                for j in (1, 2, 3):
                    X, Z = betas(P[j])
                    nn = len(X) - 1
                    M = [[hf(x - z) for z in Z] for x in X]
                    c = [Gp[z] for z in Z]
                    assert c[-1] == 1
                    res = [sum(M[i][k] * c[k] for k in range(len(Z))) for i in range(len(X))]
                    i0 = X.index(j * q + tau)
                    for i, r in enumerate(res):
                        if i != i0:
                            assert r == 0, ('S1 fails off the contact row', sorted(E), w, v, j, i, r)
                    if ltau is None:
                        assert Y[j] != 0
                        ltau = res[i0] / Y[j]
                    assert res[i0] == ltau * Y[j], ('residual not l_tau Y_j', j)
                    d = det(M)
                    ci0 = sub_det(M, i0); c0 = sub_det(M, 0)
                    assert d == (-1) ** (i0 + nn) * res[i0] * ci0
                    assert ltau * (-1) ** i0 * ci0 * c1 == xi * c0 * (-1) ** 0, ('UC', sorted(E), w, v, j)
                    assert A ** (j - 1) * (-1) ** (i0 + nn) * ltau * ci0 == xi ** j, ('CAL', sorted(E), w, v, j)
                    assert A ** (j - 1) * d == xi ** j * Y[j]
                    assert (-1) ** nn * c0 == (-1) ** (rj[j] - 1) * Th * C ** j * B ** (j - 1)
                    ntotal += 1
                done = True
            if done:
                n += 1
                tenplus += len(E) >= 10
    print('marks checked', n, 'probe checks', ntotal, 'marks with >= 10 cells', tenplus)
    assert n >= 6
    print('PASS: S1, DET, UC, CAL, TOP on ordinary-(a) positive marks')


if __name__ == '__main__':
    main()
