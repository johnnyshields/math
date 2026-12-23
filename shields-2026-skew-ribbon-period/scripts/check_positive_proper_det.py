r"""Paper section `app:aligned` (Aligned reconstruction before minimality).

Positive coincident section of prop:noncell-realization (eq:positive-section,
eq:exact-corner-transport, eq:phi).  For h-type marks (v_0 = 2 - r(E)) asserts, at exact rational
points of the section and for j = 1, 2, 3:

  (K) the proper determinant of the probe Row_j o E (delete the top row and the last column of
      the Jacobi-Trudi matrix) equals Theta C^j B^(j-1) evaluated at the section labels, where
      Theta = s_{K_-} s_{K_+}, B = s_{hat W}, C = s_{hat O}  (eq:exact-corner-transport);
  (L) that value agrees with the same product evaluated at the raw low labels h_1..h_{q-1}, so it
      does not depend on (Y, S);
  (X) the fresh pivot coefficient c_j = (-1)^(r_j - 1) A^(j-1) Theta C^j B^(j-1) satisfies
      c_j = c_1 xi^(j-1) with xi = (-1)^(r_2 - r_1) A B C, A = s_W, and the number of rows r_j of
      Row_j o E has constant increment r_{j+1} - r_j = r_2 - r_1.
"""
import random
from fractions import Fraction as Fr
from check_positive_probe_structure import section, det
from check_positive_mu import schur_any, xi_formula
from check_positive_section import schur, window
from check_row_probe_caps import legal_marks, probe, is_skew, connected, random_skew, content, betas


def corner_factors(E, w, v):
    cs = [content(x) for x in E]; lo = min(cs); p = max(cs) - lo + 1 - w
    Em = {x for x in E if (x[0] + 1, x[1] + 1) in E}
    Km = {x for x in Em if lo <= content(x) < lo + w}
    Kp = {x for x in Em if lo + p <= content(x) < lo + p + w}
    What = Km | {(i - v[0], j - v[1]) for i, j in Kp}
    Ohat = Em - Km - Kp
    return Km, Kp, What, Ohat


def main(marks=10):
    rng = random.Random(77); seen = set(); tries = 0; n = 0; dets = 0
    while n < marks and tries < 200000:
        tries += 1
        E = random_skew(rng, rng.randint(2, 4))
        if E in seen or not is_skew(E) or not connected(E) or not 2 <= len(E) <= 9:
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
            rj = {j: len({x[0] for x in probe(E, v, j)}) for j in (1, 2, 3, 4)}
            assert rj[3] - rj[2] == rj[2] - rj[1] == rj[4] - rj[3], (sorted(E), w, v, rj)
            ok = False
            for trial in range(3):
                Y = [Fr(1)] + [Fr(rng.randint(1, 7), rng.randint(1, 3)) for _ in range(3)]
                S = [Fr(1)] + [Fr(rng.randint(-6, 6), rng.randint(1, 3)) for _ in range(3)]
                out = None
                for seed in range(1, 30):
                    out = section(E, w, v, tau, seed, Y, S)
                    if out:
                        break
                if not out:
                    break
                ok = True
                q, P, H, Gp, nc = out
                hv = {m: H[m] for m in range(1, nc)}
                low = {m: hv[m] for m in range(1, q)}
                # H agrees with the raw low labels by construction of the section; (L) below
                # re-evaluates every factor on the low labels only.
                Th = schur_any(Km, hv) * schur_any(Kp, hv)
                B = schur_any(What, hv); C = schur_any(Ohat, hv); A = schur(W, hv)
                Thl = schur_any(Km, low) * schur_any(Kp, low)
                Bl = schur_any(What, low); Cl = schur_any(Ohat, low); Al = schur(W, low)
                assert (Th, B, C, A) == (Thl, Bl, Cl, Al), (sorted(E), w, v)
                hf = lambda m: Fr(0) if m < 0 else (Fr(1) if m == 0 else H[m])
                for j in (1, 2, 3):
                    X, Z = betas(P[j])
                    M = [[hf(x - z) for z in Z[:-1]] for x in X[1:]]
                    d = det(M) if M else Fr(1)
                    assert d == Th * C ** j * B ** (j - 1), (sorted(E), w, v, j, d)
                    assert len(X) == rj[j]
                    cj = (-1) ** (rj[j] - 1) * A ** (j - 1) * Th * C ** j * B ** (j - 1)
                    c1 = (-1) ** (rj[1] - 1) * Th * C
                    xi = (-1) ** (rj[2] - rj[1]) * A * B * C
                    assert cj == c1 * xi ** (j - 1)
                    assert xi == xi_formula(E, w, v, W, hv)
                    dets += 1
            if ok:
                n += 1
    print('h-type marks checked', n, 'corner checks', dets)
    assert n >= 3
    print('PASS: proper determinant = Theta C^j B^(j-1) on the low labels; c_j = c_1 xi^(j-1)')


if __name__ == '__main__':
    main()
