r"""Is the active PG entry A_{pg} of the first matrix equal to -sigma, where
cofaceG(J*)(g + eps) = sigma cofaceG(J)(g) is the pair relation of ph:ordinary-pair?

(ph:ordinary-two-copy: F_{2,P_i} = -sigma alpha_{G_j}, F_{2,G_j} = sigma alpha_{P_i}; the chain rule
gives F_2 = A alpha, so the Lean pair-weight step needs A_{pg} = -sigma.)  For every legal ordinary
case-(a) mark of a finer J (at most J_CELLS cells) and every admissible active private pair (positions
as in check_pair_shape_diag, private ranges imposed), the sampled entry A_{pg} of check_first_matrix
is compared with -sigma, sigma = G_{J*}(g + eps) / G_J(g) at random rational letters, among the
instances where sigma = +-1.  Reports counts and the first counterexamples."""
import random
import sys
from fractions import Fraction as Fr

import check_first_matrix as cf
from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases
from check_two_copy_pair import coface_G, rot

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 7
rng = random.Random(33)
lrng = random.Random(5)


def letters(n):
    base = [Fr(1)] + [Fr(lrng.randint(1, 9), lrng.randint(1, 5)) for _ in range(n)]
    return base


def main():
    tally = {}
    bad = []
    for J in diagrams(J_CELLS):
        X, Y = betas(J)
        N = X[0]
        Xs, Ys = set(X), set(Y)
        for cell in J:
            try:
                mk = intersection_mark(J, cell)
            except AssertionError:
                continue
            if mk.case != 'a' or not legal(mk) or mk.width == 0:
                continue
            r, v = mk.period, mk.width
            s, t = phases(mk)
            eps = v - s - t
            for w in range(1, r):
                if w == v:
                    continue
                d = v - w
                if d > 0 and not (w < s and t < d):
                    continue
                adm = [(p, g) for p in range(v + 1, N) if p not in Xs for g in Y
                       if v < g < N and g > 0 and p + g == s + r + d + t
                       and p - d in Xs and (g - d) not in Ys
                       and v < p - d < r and v < g - d < r and p < r and g < r
                       and (N - p - eps) not in Ys and p + eps < N and v < p + eps and v < g + eps
                       and g + eps > 0 and (N - g - eps) in Xs]
                if not adm:
                    continue
                Pc = [i for i in range(1, N) if i not in X]
                base = {('P', i): Fr(rng.randint(1, 9), rng.randint(1, 5)) for i in Pc}
                base.update({('G', j): Fr(rng.randint(1, 9), rng.randint(1, 5)) for j in Y})
                base['R0'] = Fr(rng.randint(1, 9), rng.randint(1, 5))
                res = cf._jacobian(J, mk, w, base)
                if res is None:
                    continue
                F, A = res
                labels = list(F)
                h = cf._moments(J, mk, base, 3 * N + 6)
                hv = lambda k: Fr(1) if k == 0 else (Fr(0) if k < 0 else h[k])
                import check_two_copy_pair as tp
                tp_h = h
                G1 = tp.coface_G(X, Y, tp_h)
                Xr, Yr = rot(X, Y)
                G2 = tp.coface_G(Xr, Yr, tp_h)
                for (p, g) in adm:
                    if ('P', p) not in labels or ('G', g) not in labels:
                        continue
                    a = A[labels.index(('P', p))][labels.index(('G', g))]
                    if G1 is None or G2 is None or g not in G1 or (g + eps) not in G2:
                        continue
                    if G1[g] == 0:
                        continue
                    sig = G2[g + eps] / G1[g]
                    if sig not in (1, -1):
                        tally['pair-not-pm1'] = tally.get('pair-not-pm1', 0) + 1
                        continue
                    Xd = sorted(X, reverse=True); Yd = sorted(Y, reverse=True)
                    ip = Xd.index(p - d); jg = Yd.index(g)
                    par = (-1) ** (ip + jg)
                    pt = Yd.index(t); ps = Xd.index(s) if s in Xd else 0
                    hh = lambda k: Fr(1) if k == 0 else (Fr(0) if k < 0 else h[k])
                    P1 = hh(p) + sum(G1[c] * hh(p - c) for c in G1)
                    P2 = hh(p + eps) + sum(G2[c] * hh(p + eps - c) for c in G2)
                    full = (P1 != 0 and P2 == sig * P1)
                    tally['fullpair' if full else 'Gonly'] = tally.get('fullpair' if full else 'Gonly', 0) + 1
                    if not full:
                        continue
                    cfx = G2.get(N - (p - d)); cfrs = Fr(1) if r + s == N else G2.get(N - (r + s))
                    kk = 'cf(p-d)=sig*G_g' if cfx == sig * G1[g] else 'cf(p-d)!=sig*G_g'
                    tally[kk] = tally.get(kk, 0) + 1
                    kk = 'cf(r+s)=1' if cfrs == 1 else ('cf(r+s)=-1' if cfrs == -1 else 'cf(r+s) other')
                    tally[kk] = tally.get(kk, 0) + 1
                    if len(bad) < 3 and cfrs != 1: bad.append(('cfrs', cfrs, N, r, s, t, v, p, d, g, sorted(X), sorted(Y), a, sig))
                    gt = Fr(1) if t == 0 else G1.get(t)
                    kk = 'cf(r+s)=G_t' if cfrs == gt else 'cf(r+s)!=G_t'
                    tally[kk] = tally.get(kk, 0) + 1
                    ck = 'G_g=c_g' if G1[g] == base['G', g] else 'G_g!=c_g'
                    tally[ck] = tally.get(ck, 0) + 1
                    if a == 0:
                        tally['A=0 fullpair'] = tally.get('A=0 fullpair', 0) + 1
                        continue
                    key = 'A=-sigma' if a == -sig else ('A=sigma' if a == sig else 'other')
                    kk = ('A=-sig*par(ip+jg)' if a == -sig * par else 'x')
                    tally[kk] = tally.get(kk, 0) + 1
                    kk = ('|A|=1' if abs(a) == 1 else 'A!=pm1')
                    tally[kk] = tally.get(kk, 0) + 1
                    tally[key] = tally.get(key, 0) + 1
                    if key != 'A=-sigma' and len(bad) < 5:
                        bad.append((sorted(J), (r, v), (s, t), w, (p, g), a, sig, ip, jg))
    print(tally)
    for b in bad:
        print('counterexample', b)
    assert tally.get('A=-sigma', 0) > 0 and not bad, 'A_pg != -sigma on an admissible pair'
    assert not tally.get('A=sigma') and not tally.get('other'), tally


if __name__ == '__main__':
    main()
