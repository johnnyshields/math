r"""The first nonzero cutoff of the four non-half pairs with J_2 = 0 (ph:all-J, ph:ordinary-gradient).

For each of the four pairs, at random letters modulo 2^61 - 1 (R_0 = 1) on the hypersurface e = 0
of the common skew Schur function (the returned coordinates of a landing; solved for the top letter
R_M), the script computes for a = 2, ..., M - 1

  allJ_a = -sum_{k=a..M} sum_{j=0..M} dA(j,k) R_{j-k+a-1}                        (Endpoints/AllJ.lean),
  jac_a  =  sum_{j=1..M, k<M} dA(j,k) ([k<a] - [j>M-a]) R_{j-k+a-1}, R_l = 0 for l <= 0
            (Lean `jacobiForm` with the returned letters `fun l => if 1 <= l then R l else 0`),
  K_a    = -sum_{j-k=1-a} dA(j,k),
  H_a    =  allJ_a with the letters R replaced by the coefficients U_n of 1/R,

dA = A_V - A_V' the difference of the adjugate entries at the flags.  Asserted: allJ_2 = 0 and jac_2 != 0
on e = 0 for all four pairs (the family allJ and the Lean cutoff-two current differ at cutoff two:
jac_2 omits the letter R_0 against the diagonal j - k = -1), and some allJ_a, 3 <= a < M, is nonzero on e = 0
(`ph:all-J`).  Reported: the nonzero pattern of allJ_a, jac_a, K_a, H_a on e = 0 and the first a
with allJ_a != 0 and with jac_a != 0.
"""
import random

from check_nonhalf_splice_counterexample import PAIRS, P, absadj, beta, cmat, det, inv

random.seed(77)


def point_on_e0(xi, zeta, M):
    R = [random.randrange(1, P) for _ in range(M)] + [0]
    R += [random.randrange(1, P) for _ in range(2 * M + 2)]
    R[0] = 1
    e0 = det(cmat(xi, zeta, R))
    R1 = R[:]
    R1[M] = 1
    kappa = (det(cmat(xi, zeta, R1)) - e0) % P
    assert kappa
    R[M] = (-e0) * inv(kappa) % P
    assert det(cmat(xi, zeta, R)) == 0
    return R


def main():
    for a, b in PAIRS:
        xa, za = beta(list(a[0]), list(a[1]))
        xb, zb = beta(list(b[0]), list(b[1]))
        M = xa[0]
        pat = {}
        for _ in range(3):
            R = point_on_e0(xa, za, M)
            assert det(cmat(xb, zb, R)) == 0
            ma, mb = cmat(xa, za, R), cmat(xb, zb, R)
            U = [inv(R[0])]
            for n in range(1, 3 * M):
                U.append(-inv(R[0]) * sum(R[i] * U[n - i] for i in range(1, n + 1)) % P)
            dA = {(j, k): (absadj(xa, za, ma, j, k) - absadj(xb, zb, mb, j, k)) % P
                  for j in range(0, M + 1) for k in range(0, M + 1)}
            for aa in range(2, M):
                allj = -sum(dA[j, k] * R[j - k + aa - 1] for k in range(aa, M + 1)
                            for j in range(0, M + 1) if j - k + aa - 1 >= 0) % P
                jac = sum(dA[j, k] * (((k < aa) - (j > M - aa)) % P) * R[j - k + aa - 1]
                          for j in range(1, M + 1) for k in range(0, M) if j - k + aa - 1 >= 1) % P
                kk = -sum(dA[j, k] for j in range(1, M + 1) for k in range(0, M)
                          if j - k == 1 - aa) % P
                hh = -sum(dA[j, k] * U[j - k + aa - 1] for k in range(aa, M + 1)
                          for j in range(0, M + 1) if j - k + aa - 1 >= 0) % P
                cur = pat.setdefault(aa, [0, 0, 0, 0])
                for t, val in enumerate((allj, jac, kk, hh)):
                    cur[t] |= bool(val)
        assert not pat[2][0], ('allJ_2 is nonzero on e = 0', a)
        assert pat[2][1], ('the Lean cutoff-two current vanishes on e = 0', a)
        assert any(pat[aa][0] for aa in range(3, M)), ('no nonzero allJ_a', a)
        first_allj = min(aa for aa in pat if pat[aa][0])
        first_jac = min((aa for aa in pat if pat[aa][1]), default=None)
        print(a, 'M =', M, '| first allJ_a != 0:', first_allj, '| first jac_a != 0:', first_jac)
        for aa in sorted(pat):
            print('   a =', aa, dict(zip(('allJ', 'jac', 'K', 'H'), map(bool, pat[aa]))))


if __name__ == '__main__':
    main()
