"""The mixed compression entry through the column record (ph:stationary-packet, ph:ordinary-baseline).

Paper sections `sec:comparison` (Finite comparisons on actual composition charts) and
`app:first-responses`; labels ph:stationary-packet, ph:ordinary-gradient, ph:source-chart.

At a mixed finer the returned monomials sit in the denominator, G_full = G' - sum_l R_l z^{s+l r}.
For the actual baseline fixed block D (blocks j <= M, retained when j < M or the phase is <= v),
its raised block D_Q and the coarse columns k r + t, the keyed compression entry

    mixedCompress = D^-1 (T_Q - D_Q D^-1 T)

at the row (j, sigma) and the coarse column k is

    sum_{l=1}^{M} R_l [l + k > M] [u^{j + M + tau - k - l}] Theta_beta,
    Theta_beta = ell H_{B0 - beta},  ell = e_sigma^T D(u)^-1,

with Q + beta = (M + tau) r + s.  Exact rational arithmetic, several (delta, tau) cases, random
neutral charts whose numerator is supported at the zero row and whose denominator is supported on
the source columns, as the hypotheses of the Lean theorem require.  A formal wave beyond the source
(`run_wave`) adds the term eps [u^{J + M + tau' - k - l_w}] Theta_beta', asserted at tau' = 0 and
tau' = 1, including the borderline k = M - l_w.
"""
import random

import sympy as sp

r, v, s, t = 4, 1, 1, 0
B0, C0, sigma = [1, 2], [1, 2], 0
M = 3
kk = len(B0)
NMAX = 80


def rnd():
    return sp.Rational(random.randint(1, 9), random.randint(1, 4))


def run(delta):
    tau = 1 if s < delta else 0
    beta = s - delta + tau * r
    Q = M * r + delta
    assert Q + beta == (M + tau) * r + s and 0 <= beta < r and beta != s
    P = {0: rnd()}
    Gp = {0: sp.Integer(1), 1: rnd(), 2: rnd()}
    R = {l: rnd() for l in range(1, M + 1)}
    G = dict(Gp)
    for l in range(1, M + 1):
        G[s + l * r] = G.get(s + l * r, 0) - R[l]
    h = []
    for n in range(NMAX):
        h.append(P.get(n, 0) - sum(c * h[n - j] for j, c in G.items() if 0 < j <= n))

    def H(n):
        return h[n] if n >= 0 else sp.Integer(0)

    def he(x, y):
        return H(x - y) if y <= x else sp.Integer(0)

    fix = [(jb, b) for jb in range(M + 1) for b in range(kk) if jb < M or B0[b] <= v]
    xs = [jb * r + B0[b] for jb, b in fix]
    ys = [jb * r + C0[b] for jb, b in fix]
    n = len(fix)
    D = sp.Matrix(n, n, lambda p, q: he(xs[p], ys[q]))
    DQ = sp.Matrix(n, n, lambda p, q: he(Q + xs[p], ys[q]))
    Dinv = D.inv()
    Dn = [sp.Matrix(kk, kk, lambda b, c: H(nn * r + B0[b] - C0[c])) for nn in range(M + 3)]
    E = [Dn[0].inv()]
    for nn in range(1, M + 3):
        S = sp.zeros(kk, kk)
        for m in range(1, nn + 1):
            S += Dn[m] * E[nn - m]
        E.append(-E[0] * S)

    def theta(N):
        if N < 0:
            return sp.Integer(0)
        return sum(E[m][sigma, b] * H((N - m) * r + B0[b] - beta)
                   for b in range(kk) for m in range(N + 1))

    checked = 0
    for ky in range(M):
        T = sp.Matrix(n, 1, lambda p, _: he(xs[p], ky * r + t))
        TQ = sp.Matrix(n, 1, lambda p, _: he(Q + xs[p], ky * r + t))
        comp = Dinv * (TQ - DQ * Dinv * T)
        for jx in range(M + 1):
            a = fix.index((jx, sigma))
            pred = sum(R[l] * (theta(jx + M + tau - ky - l) if l + ky > M else 0)
                       for l in range(1, M + 1))
            assert comp[a, 0] == pred, (delta, tau, jx, ky, comp[a, 0], pred)
            checked += 1
    return tau, checked


def run_wave(delta, a, g):
    """One extra wave eps z^{(M-a) r + g} beyond the source: the entry gains eps [u^{J+M+tau'-k-(M-a)}] Theta_beta'."""
    Q = M * r + delta
    # beta', tau' for the wave: Q+beta'=(M+tau')r+g
    tau2=None
    for t2 in (0,1):
        b2=(M+t2)*r+g-Q
        if 0<=b2<r: tau2,beta2=t2,b2
    assert tau2 is not None
    e=(M-a)*r+g
    P={0:rnd()}
    Gp={0:sp.Integer(1),1:rnd(),2:rnd()}
    R={l:rnd() for l in range(1,M+1)}
    eps=rnd()
    G=dict(Gp)
    for l in range(1,M+1): G[s+l*r]=G.get(s+l*r,0)-R[l]
    G[e]=G.get(e,0)+eps
    h=[]
    for n in range(NMAX):
        h.append(P.get(n,0)-sum(c*h[n-j] for j,c in G.items() if 0<j<=n))
    H=lambda n: h[n] if n>=0 else sp.Integer(0)
    he=lambda x,y: H(x-y) if y<=x else sp.Integer(0)
    fix=[(jb,b) for jb in range(M+1) for b in range(kk) if jb<M or B0[b]<=v]
    xs=[jb*r+B0[b] for jb,b in fix]; ys=[jb*r+C0[b] for jb,b in fix]
    n=len(fix)
    D=sp.Matrix(n,n,lambda p,q: he(xs[p],ys[q])); Dinv=D.inv()
    Dn=[sp.Matrix(kk,kk,lambda b,c: H(nn*r+B0[b]-C0[c])) for nn in range(M+4)]
    E=[Dn[0].inv()]
    for nn in range(1,M+4):
        S=sp.zeros(kk,kk)
        for m in range(1,nn+1): S+=Dn[m]*E[nn-m]
        E.append(-E[0]*S)
    def theta(N,beta):
        if N<0: return sp.Integer(0)
        return sum(E[m][sigma,b]*H((N-m)*r+B0[b]-beta) for b in range(kk) for m in range(N+1))
    hits = []
    for k0 in range(M):
        if k0<a: continue
        for J in range(0,M+1):
            ai=fix.index((J,sigma))
            X=sum(Dinv[ai,p]*he(Q+xs[p]-k0*r,e) for p in range(n))
            N=a-k0+tau2
            pred=theta(J+N,beta2) if J+N>=0 else 0
            assert X == pred, ('wave', delta, a, g, k0, J, X, pred, tau2)
            hits.append((tau2, k0 == a))
    return hits


def main():
    random.seed(11)
    for delta in (-1, 0, 2, 3):
        if delta == 0:
            continue
        for _ in range(3):
            tau, checked = run(delta)
        print(f"delta={delta} tau={tau}: {checked} entries per trial agree")
    hits = []
    for delta in (-1, 2, 3):
        for a in (1, 2):
            hits += run_wave(delta, a, 2)
    assert (1, True) in hits and (0, True) in hits and (1, False) in hits, set(hits)
    print(f"wave term: {len(hits)} entries agree, including tau'=1 at k0=a")
    print("ALL PASS")


main()
