r"""Paper section `app:aligned` (prop:noncell-realization, eq:positive-section): the contact cofactors.

"Let g be its actual lower native q-cap coframe ... Both g_tau and l_tau are nonzero actual
contact-cofactor ratios."  On every connected outer J (up to 6 cells) glued through every legal
ordinary-(a) coincident mark (s = t = tau, 0 < tau < v) of every inner U (up to 10 cells), with
E = J o_eta U of period q, X' = {x in X_E : 0 < x < q}, Y' = {y in Y_E : y < q} (0 included):

  * the native system is square: |Y'| = |X'| + 1;
  * tau is in Y' and not in X';
  * the three Jacobi-Trudi minors of h_1, ..., h_{q-1} that make g_tau and l_tau Cramer quotients,
        A  = [h_{x-y}]  rows X', columns Y' minus {0}           (the determinant of the system),
        N_g = [h_{x-y}] rows X', columns Y' minus {tau}          (numerator of g_tau),
        N_l = [h_{x-y}] rows X' + {tau}, columns Y'              (numerator of l_tau),
    have their sorted rows weakly above their sorted columns entry by entry, so each is a nonzero
    polynomial (its diagonal monomial prod h_{x_i - y_i} has coefficient one and is the unique term
    of least square weight); and
  * each of the three is nonzero at one random rational specialization of the labels.
"""
import random
import sys
from fractions import Fraction as Fr

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from _gluing_common import compose, span  # noqa: E402
from _mark_builders import betas, diagrams, marks, phases  # noqa: E402
from check_empty_source_lists import is_skew_connected  # noqa: E402
from check_positive_residue_lists import det  # noqa: E402


def paired(rows, cols):
    r = sorted(rows, reverse=True)
    c = sorted(cols, reverse=True)
    return len(r) == len(c) and len(set(r)) == len(r) and len(set(c)) == len(c) and \
        all(a >= b for a, b in zip(r, c))


def minor(h, rows, cols):
    f = lambda m: Fr(0) if m < 0 else (h[m] if m < len(h) else Fr(0))
    return det([[f(x - y) for y in cols] for x in rows])


def main():
    n = 0
    for U in diagrams(10, 2):
        for mk in marks(U):
            if not mk.lower:
                continue
            s, t = phases(mk)
            q, v = mk.period, mk.width
            if not (s == t and mk.case == 'a'):
                continue
            tau = s
            for J in diagrams(6, 2):
                try:
                    E = compose(J, mk)
                except AssertionError:
                    continue
                if not is_skew_connected(E):
                    continue
                XE, YE = betas(E)
                Xp = sorted(x for x in XE if 0 < x < q)
                Yp = sorted(y for y in YE if y < q)
                assert len(Yp) == len(Xp) + 1 and Yp[0] == 0, (sorted(E), q, tau)
                assert tau in Yp and tau not in Xp
                cA = [y for y in Yp if y != 0]
                cG = [y for y in Yp if y != tau]
                rL = Xp + [tau]
                assert paired(Xp, cA) and paired(Xp, cG) and paired(rL, Yp), (sorted(E), q, tau)
                rng = random.Random(n)
                h = [Fr(1)] + [Fr(rng.randint(1, 10**6), rng.randint(1, 10**3)) for _ in range(q - 1)]
                assert minor(h, Xp, cA) != 0 and minor(h, Xp, cG) != 0 and minor(h, rL, Yp) != 0
                n += 1
    assert n > 20, n
    print(f"ok: {n} coincident (a) compositions")


if __name__ == "__main__":
    main()
