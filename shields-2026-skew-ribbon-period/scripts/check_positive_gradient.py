r"""Paper section `app:aligned` (Aligned reconstruction before minimality).

Native gradient of the row probes at the positive section (prop:noncell-realization,
eq:positive-section, eq:gradient-product).  For ordinary-(a) marks with phases (tau, tau), probe
Row_j o E, M the evaluated Jacobi-Trudi matrix at the section, i0 the contact row
(xi_{i0} = jq+tau), x_0 = jq+u the top row, G = G^dagger/S(z^q) = sum_k c_k z^{zeta_k}, and
g_+ = sum_i ((-1)^i cof_i / cof_0) z^{x_0 - x_i} the left kernel of M' (M without its last column)
reflected and normalized at the top row:

  (A) d_{h_{jq+u-a}} det M = c [z^a](G g_+) for 0 <= a <= u - tau (band gradient), c = d_{h_{jq+u}} det M;
  (B) [z^{u-tau}] g_+ = (-1)^{i0} cof_{i0}/cof_0 is independent of (Y, S) at fixed raw labels;
  (C) d_{Y_j} Phi(h_j) = c_j l_tau [z^{u-tau}] g_+, exactly (exact rational difference quotient of
      the affine function Y_j -> Phi(h_j) = A^{j-1} det M), with c_j = A^{j-1} c;
  (D) Phi(h_j) = K_j Y_j with K_j = d_{Y_j} Phi(h_j) (vanishing at Y_j = 0);
  (E) l_tau (-1)^{i0} cof_{i0} P_1^2 = P_2 cof_0, P_j = (-1)^(r_j-1) A^(j-1) Theta C^j B^(j-1)
      (the upper contact ratio identity, PositiveUpperRatio).
"""
import random
from fractions import Fraction as Fr
from check_positive_probe_structure import section, det
from check_positive_mu import schur_any
from check_positive_section import schur, window
from check_positive_proper_det import corner_factors
from check_row_probe_caps import legal_marks, probe, is_skew, connected, random_skew, content, betas


def minor(M, i, k):
    rows = [[x for kk, x in enumerate(r) if kk != k] for ii, r in enumerate(M) if ii != i]
    return det(rows) if rows else Fr(1)


def pmul(a, b, n):
    out = [Fr(0)] * n
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if i + j < n:
                    out[i + j] += x * y
    return out


def main(marks=8):
    rng = random.Random(77); seen = set(); tries = 0; n = 0; tot = 0; ten = 0
    while n < marks and tries < 600000:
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
            Wc = window(E, w, v)[0]
            seed0 = None
            for seed in range(1, 30):
                if section(E, w, v, tau, seed, [Fr(1)] * 4, [Fr(1)] * 4):
                    seed0 = seed; break
            if seed0 is None:
                continue
            ratios = {}; K = {}
            for trial in range(3):
                Y = [Fr(1)] + [Fr(rng.randint(1, 7), rng.randint(1, 3)) for _ in range(3)]
                S = [Fr(1)] + [Fr(rng.randint(-6, 6), rng.randint(1, 3)) for _ in range(3)]
                q, P, H, Gp, nc = section(E, w, v, tau, seed0, Y, S)
                low = {m: H[m] for m in range(1, q)}
                A = schur(Wc, low)
                Th = schur_any(Km, low) * schur_any(Kp, low)
                Bv = schur_any(What, low); Cv = schur_any(Ohat, low)
                rj = {jj: len({x[0] for x in probe(E, v, jj)}) for jj in (1, 2, 3)}
                Pj = {jj: (-1) ** (rj[jj] - 1) * A ** (jj - 1) * Th * Cv ** jj * Bv ** (jj - 1)
                      for jj in (1, 2, 3)}
                hf = lambda m: Fr(0) if m < 0 else (Fr(1) if m == 0 else H[m])
                # l_tau from j = 1 residual
                X1, Z1 = betas(P[1])
                M1 = [[hf(x - z) for z in Z1] for x in X1]
                res1 = [sum(M1[i][k] * Gp[Z1[k]] for k in range(len(Z1))) for i in range(len(X1))]
                ltau = res1[X1.index(q + tau)] / Y[1]
                for j in (1, 2, 3):
                    X, Z = betas(P[j])
                    nn = len(X) - 1
                    M = [[hf(x - z) for z in Z] for x in X]
                    i0 = X.index(j * q + tau)
                    x0 = X[0]; u = x0 - j * q
                    cof = [minor(M, i, len(Z) - 1) for i in range(len(X))]
                    assert cof[0] != 0
                    # (B)
                    r = (-1) ** i0 * cof[i0] / cof[0]
                    ratios.setdefault(j, set()).add(r)
                    gplus = [Fr(0)] * (x0 - X[-1] + 1)
                    for i in range(len(X)):
                        gplus[x0 - X[i]] += (-1) ** i * cof[i] / cof[0]
                    # g = G as a series in z
                    gmax = max(Z) + 1
                    g = [Fr(0)] * gmax
                    for k, z in enumerate(Z):
                        g[z] += Gp[z]
                    prod = pmul(g, gplus, u + 1)
                    # (A): d det / d h_m = sum over entries with x_i - z_k = m of cofactor_ik
                    def grad(m):
                        s = Fr(0)
                        for i in range(len(X)):
                            for k in range(len(Z)):
                                if X[i] - Z[k] == m:
                                    s += (-1) ** (i + k) * minor(M, i, k)
                        return s
                    c = grad(x0)
                    assert c == (-1) ** nn * cof[0], ('top', sorted(E), j)
                    for a in range(0, u - tau + 1):
                        assert grad(x0 - a) == c * prod[a], ('band', sorted(E), w, v, j, a)
                    # (C), (D): Phi = A^{j-1} det M affine in Y_j
                    d = det(M); Phi = A ** (j - 1) * d
                    assert Phi == A ** (j - 1) * (-1) ** (i0 + nn) * ltau * Y[j] * cof[i0] * 1
                    Kj = A ** (j - 1) * c * ltau * r
                    assert Phi == Kj * Y[j], ('affine', sorted(E), w, v, j)
                    K.setdefault(j, set()).add(Kj)
                    assert ltau * (-1) ** i0 * cof[i0] * Pj[1] ** 2 == Pj[2] * cof[0], ('UC', j)
                    assert (-1) ** nn * A ** (j - 1) * cof[0] == Pj[j], ('TOP', j)
                    tot += 1
            for j in ratios:
                assert len(ratios[j]) == 1, ('ratio depends on (Y,S)', sorted(E), w, v, j)
            n += 1; ten += len(E) >= 10
            break
    print('marks', n, 'probe checks', tot, 'with >= 10 cells', ten)
    assert n >= 6
    print('PASS: band gradient, ratio independence, upper-ratio identity, d_Y Phi = c_j l_tau [z^{u-tau}] g_+')


if __name__ == '__main__':
    main()
