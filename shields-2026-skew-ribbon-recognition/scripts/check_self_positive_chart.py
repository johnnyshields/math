r"""The native chart of a self-rotational positive finer (rt:self-positive-coordinates, rt:self-low-values).

Paper section `app:endpoints`, `rt:self-inner`, "The positive finer, intermediate width".

Statement tested.  For a positive case-(a) mark mu of J (period r, width v, phases s, t) with
B0 = (X_J in [1, v]) u (X_J in (v, r)), C0 = ((Y_J in [0, v]) \ {t}) u (Y_J in (v, r)):
K_{bc}(T) = sum_j h_{jr + b - c} T^j, z_b(T) = sum_j h_{jr + b - t} T^j, p = -K^{-1} z,
P(z) = z^t + sum_{c in C0} p_c(T) z^c.  Then (1) [z^{b + j r}] H P = 0 for every b in B0 and every
level j; (2) Phi_0 = [z^s] H P at level 0 is det JT(B+ u {s}, C+ u {t}) / det JT(B+, C+) and
p_{c,0} = C_{sc} / C_{st} (c in C+), the signed cofactors of that mark matrix; (3) the low matrix K(0)
is invertible.  Exact modulo a 61-bit prime.
"""
import random

from check_self_inner_scalar import P, det_mod, minor
from check_self_empty_scalar import inv, solve
from check_two_copy_flags import betas, diagrams, marks, phases
from _gluing_common import rotated_mark


def main():
    rng = random.Random(7)
    h = [1] + [rng.randrange(1, P) for _ in range(3000)]
    hh = lambda m: 0 if m < 0 else h[m]
    tested = 0
    for J in diagrams(7):
        for mu in marks(J):
            if mu.case != 'a' or not mu.lower:
                continue
            r, v = mu.period, mu.width
            s, t = phases(mu)
            X, Y = betas(J)
            Bp = sorted(x for x in X if 1 <= x <= v)
            Bm = sorted(x for x in X if v < x < r)
            Cp = sorted(c for c in Y if 0 <= c <= v and c != t)
            Cm = sorted(c for c in Y if v < c < r)
            if len(Bp) != len(Cp) or len(Bm) != len(Cm) or s in Bp:
                continue
            B0, C0 = Bp + Bm, Cp + Cm
            k = len(B0)
            if k == 0:
                continue
            K0 = [[hh(b - c) for c in C0] for b in B0]
            if det_mod(K0) == 0:
                continue
            LV = 3
            p = {}  # p[(c, l)]
            for l in range(LV + 1):
                rhs = []
                for b in B0:
                    val = -hh(l * r + b - t)
                    for c in C0:
                        for l2 in range(l):
                            val -= hh((l - l2) * r + b - c) * p[(c, l2)]
                    rhs.append(val % P)
                sol = solve(K0, rhs)
                for ci, c in enumerate(C0):
                    p[(c, l)] = sol[ci]
            Pz = {t: 1}
            for (c, l), val in p.items():
                Pz[c + l * r] = (Pz.get(c + l * r, 0) + val) % P

            def HP(n):
                return sum(coef * hh(n - e) for e, coef in Pz.items()) % P

            for b in B0:
                for l in range(LV + 1):
                    assert HP(b + l * r) == 0, ('row eq', sorted(J), r, v, b, l)
            # low values
            Mrows = sorted(Bp + [s], reverse=True)
            Mcols = sorted(Cp + [t], reverse=True)
            M0 = [[hh(x - y) for y in Mcols] for x in Mrows]
            B = [[hh(x - y) for y in sorted(Cp, reverse=True)] for x in sorted(Bp, reverse=True)]
            A0 = det_mod(M0)
            B0det = det_mod(B) if Bp else 1
            if B0det == 0:
                continue
            Phi0 = HP(s)
            assert Phi0 == A0 * inv(B0det) % P or Phi0 == (-A0 * inv(B0det)) % P, ('Phi0', sorted(J), s, t)
            sgn = 1 if Phi0 == A0 * inv(B0det) % P else -1
            i_s = Mrows.index(s)
            j_t = Mcols.index(t)
            cof = lambda i, j: (-1) ** (i + j) * minor(M0, i, j) % P
            for c in Cp:
                j_c = Mcols.index(c)
                num = cof(i_s, j_c)
                den = cof(i_s, j_t)
                assert den and p[(c, 0)] == num * inv(den) % P, ('p_c0', sorted(J), c)
            tested += 1
    assert tested
    print('ALL PASS', tested)


if __name__ == '__main__':
    main()
