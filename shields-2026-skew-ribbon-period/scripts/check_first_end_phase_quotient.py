r"""Paper section `app:aligned` (`prop:noncell-realization`): variant of check_core_literal_route.py with only the first end window required.
Reports, over the Schur class of E0 = J o_eta U, whether the upper-list half of the first end window
(X_E below q inside X_nu) alone forces a residue quotient at the phase of nu, or the lower-list half
(Y_nu inside Y_E) is also needed.  Result: the upper half alone does not; with both halves, the
residue phases of E are exactly {phase(nu)}.

E0 = J o_eta U is a literal composite through a positive coincident ordinary-(a) mark eta (phases
(tau, tau), 0 < tau < v < q).  E ranges over the whole Schur class of E0 (equal Schur function, span,
row count), so E may carry common betas.  The transports are nu in {eta, rot eta}.  For every E and
every nu whose two end windows against nu.inner hold, the script asserts

  (P) the residue phases tau' in (0, v) of E (feasible_class: the class tau' mod q of the lists of E is
      a connected diagram of span R) are exactly {phase(nu)}  -- the statement PositivePhaseMatch;

and reports (A) how many such E are literal composites through nu (E = J2 o nu up to translation)
against (B) E not literal (differs from the composite only by common betas).
"""
import sys

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from _gluing_common import compose, rotated_mark, span as gspan  # noqa: E402
from _mark_builders import betas, diagrams, marks, phases  # noqa: E402
from check_common_betas_original import nrows, shapes_c  # noqa: E402
from check_empty_source_lists import is_skew_connected  # noqa: E402
from check_positive_residue_lists import feasible_class, windows  # noqa: E402

P = (1 << 61) - 1
H = [1, 3, 1000003, 987654321, 5, 77777, 123456789, 31, 9, 4242] + [(k * k * 7919 + 13) % P for k in range(80)]


def det_mod(M):
    n = len(M)
    M = [r[:] for r in M]
    d = 1
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] % P), None)
        if p is None:
            return 0
        if p != c:
            M[c], M[p] = M[p], M[c]
            d = -d
        d = d * M[c][c] % P
        inv = pow(M[c][c], P - 2, P)
        for r in range(c + 1, n):
            f = M[r][c] * inv % P
            for k in range(c, n):
                M[r][k] = (M[r][k] - f * M[c][k]) % P
    return d % P


def hv(k):
    return 0 if k < 0 else H[k]


def key(D):
    X, Y = betas(D)
    return det_mod([[hv(x - y) for y in Y] for x in X])


def main():
    amax = int(sys.argv[1]) if len(sys.argv) > 1 else 13
    outers = list(diagrams(3, 2))
    inners = list(diagrams(int(sys.argv[2]) if len(sys.argv) > 2 else 8, 2))
    seen = set()
    n = nw = nlit = nonlit = 0
    bad = []
    noquot = []
    amb = []
    stats = {True: 0, False: 0}
    multi = 0
    for U in inners:
        for mk in marks(U):
            if not mk.lower:
                continue
            s, t = phases(mk)
            q, v = mk.period, mk.width
            if not (s == t and mk.case == 'a' and 0 < s < v < q):
                continue
            mr = rotated_mark(mk)
            for J in outers:
                try:
                    E0 = compose(J, mk)
                except AssertionError:
                    continue
                if not is_skew_connected(E0) or len(E0) > amax:
                    continue
                R = gspan(J)
                if R < 2:
                    continue
                bk = tuple(map(tuple, betas(E0)))
                if (bk, q, s, v) in seen:
                    continue
                seen.add((bk, q, s, v))
                k0 = key(E0)
                sp0 = gspan(E0)
                for E in shapes_c(len(E0), nrows(E0)):
                    if betas(E)[0][0] != sp0 or key(E) != k0:
                        continue
                    XE, YE = betas(E)
                    F = [r for r in range(1, v) if feasible_class(XE, YE, q, r, R)]
                    literals = {tuple(map(tuple, betas(compose(J2, m2))))
                                for m2 in (mk, mr) for J2 in outers
                                if gspan(J2) == R and _ok(J2, m2)}
                    islit = tuple(map(tuple, betas(E))) in literals
                    for nu, ph in ((mk, s), (mr, v - s)):
                        n += 1
                        w1, w2 = windows(E, nu.inner, q)
                        if not w1:
                            continue
                        both = bool(w2)
                        stats[both] += 1
                        nw += 1
                        if islit:
                            nlit += 1
                        else:
                            nonlit += 1
                        multi += len(F) > 1
                        if ph not in F:
                            noquot.append((both, sorted(E), q, v, ph, F))
                        elif F != [ph]:
                            amb.append((both, sorted(E), q, v, ph, F))
    print(f"E0 classes {len(seen)}, (E,nu) pairs {n}; upper half holds: with lower half {stats[True]}, upper half only {stats[False]}")
    print("no quotient at phase(nu):", "with lower half", sum(1 for x in noquot if x[0]), "upper half only", sum(1 for x in noquot if not x[0]))
    print("quotient at phase(nu) plus another phase:", "with lower half", sum(1 for x in amb if x[0]), "upper half only", sum(1 for x in amb if not x[0]))
    for x in (noquot + amb)[:4]:
        print(x)
    assert stats[True] > 20
    assert not any(x[0] for x in noquot + amb), "window statement (both halves) fails"


def _ok(J, m):
    try:
        E = compose(J, m)
    except AssertionError:
        return False
    return is_skew_connected(E)


if __name__ == "__main__":
    main()
