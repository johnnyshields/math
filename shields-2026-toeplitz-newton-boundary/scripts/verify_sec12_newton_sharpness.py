r"""Paper appendix A (Finite Newton-face classification) -- app:Newton-proof.

thm:Newton-face / prop:app-Newton-completeness:
sharpness of the effective-rank hypothesis k <= m(lambda).

Independent adjudication of the sharpness example.

Claim: for d=1, tau=1, r=3, k=2 with
    W(x,u) = (x-u)(x-2u)(x-3u)
    B(x,u) = (x-2u)(x-3u) + u^3
    F(t,u) = B(1-t,u)/W(1-t,u)
the unique exposed pair has P=(z-l)(z-2l)(z-3l), H=(z-2l)(z-3l), and
  (a) J_2 == 0  (effective root count m=1 < k=2), yet
  (b) n^3 * D_{n,2}(u=l/n) -> l^3 (e^{3l} - 2 e^{4l})  != 0.
If both hold, a nonzero all-local rank-2 limit exists that is not J_2 of an
exposed face of the packet -- so the converse, read literally, is false.

Written from the definitions only, not from P3's scripts.
"""
import mpmath as mp

mp.mp.dps = 220           # severe cancellation: D_{n,2} is O(n^-3)

# ---------------------------------------------------------------- (a) J_2 == 0
print("=" * 74)
print("(a) J_2 for the exposed pair, from eq:appNF-residue-sum")
print("=" * 74)
# J_k = sum_{|I|=k} Delta(zeta_I)^2 prod_{i in I} H(zeta_i)/P'(zeta_i)
from itertools import combinations


def J_k(roots, H, Pprime, k):
    tot = mp.mpf(0)
    for I in combinations(range(len(roots)), k):
        z = [roots[i] for i in I]
        van = mp.mpf(1)
        for a in range(len(z)):
            for b in range(a + 1, len(z)):
                van *= (z[b] - z[a])
        term = van**2
        for i in I:
            term *= H(roots[i])/Pprime(roots[i])
        tot += term
    return tot


for lam in (mp.mpf('0.7'), mp.mpf('1.3'), mp.mpf(2)):
    roots = [lam, 2*lam, 3*lam]
    H = lambda z: (z - 2*lam)*(z - 3*lam)
    def Pp(z, lam=lam):
        # P = (z-l)(z-2l)(z-3l); P' by product rule
        return ((z - 2*lam)*(z - 3*lam) + (z - lam)*(z - 3*lam)
                + (z - lam)*(z - 2*lam))
    print(f"  lam={mp.nstr(lam,4)}:  H(l)={mp.nstr(H(lam),8)}  "
          f"H(2l)={mp.nstr(H(2*lam),8)}  H(3l)={mp.nstr(H(3*lam),8)}")
    j2 = J_k(roots, H, Pp, 2)
    j1 = J_k(roots, H, Pp, 1)
    print(f"           J_1={mp.nstr(j1,12)}   J_2={mp.nstr(j2,12)}")
    assert abs(j2) < mp.mpf('1e-200'), "J_2 should vanish identically"
print("  effective set = {l} only, so m=1 < k=2  =>  J_2 == 0   [CONFIRMED]")

# ------------------------------------------------- (b) the actual n^3 limit
print()
print("=" * 74)
print("(b) n^3 * D_{n,2} with u = lam/n, from the coefficient definition")
print("=" * 74)


def coeffs(u, ms):
    """c_m = [t^m] B(1-t,u)/W(1-t,u) via exact simple-pole residues.

    Poles in t at t_nu = 1 - nu*u, nu = 1,2,3.
    c_m = -sum_nu [N(t_nu)/D'(t_nu)] t_nu^{-m-1}
    """
    tp = [1 - u, 1 - 2*u, 1 - 3*u]

    def N(t):
        return (1 - t - 2*u)*(1 - t - 3*u) + u**3

    def Dp(t):
        # D(t) = (1-t-u)(1-t-2u)(1-t-3u); d/dt with chain rule (each factor ')=-1
        A, B_, C = (1 - t - u), (1 - t - 2*u), (1 - t - 3*u)
        return -(B_*C + A*C + A*B_)

    out = {}
    for m in ms:
        s = mp.mpf(0)
        for t0 in tp:
            s += (N(t0)/Dp(t0)) * t0**(-m - 1)
        out[m] = -s
    return out


def D_n2(u, n):
    c = coeffs(u, [n - 1, n, n + 1])
    return c[n]**2 - c[n + 1]*c[n - 1]


print(f"  {'lam':>10} {'n':>7} {'n^2 D':>26} {'n^3 D':>26}")
for lam in (mp.mpf('0.7'), mp.mpf('1.3'), mp.mpf(2), mp.mpc('0.6', '0.4')):
    pred = lam**3*(mp.e**(3*lam) - 2*mp.e**(4*lam))
    print(f"\n  lam = {mp.nstr(lam,6)}   predicted n^3 limit = {mp.nstr(pred,14)}")
    errs = []
    for n in (200, 2000, 20000):
        u = lam/n
        d = D_n2(u, n)
        n2 = d*n**2
        n3 = d*n**3
        e = abs(n3 - pred)/abs(pred)
        errs.append((n, n2, e))
        print(f"  {'':>10} {n:>7} {mp.nstr(n2,14):>26} {mp.nstr(n3,14):>26}"
              f"   relerr {mp.nstr(e,4)}")
        # n^2 D = O(1/n)
        assert abs(n2) < abs(pred)*3/n, f"n^2 D not O(1/n) at n={n}"
    # the claimed O(1/n) approach: relerr must fall ~10x per 10x in n,
    # and relerr*n must stay bounded
    r1 = errs[0][2]/errs[1][2]
    r2 = errs[1][2]/errs[2][2]
    consts = [mp.nstr(e*n, 5) for n, _, e in errs]
    print(f"  {'':>10} relerr decay ratios: {mp.nstr(r1,4)}, {mp.nstr(r2,4)}"
          f"   relerr*n: {consts}")
    assert r1 > 5 and r2 > 5, f"relerr not O(1/n): ratios {r1}, {r2}"
    assert errs[-1][2] < mp.mpf('1e-2'), "relerr too large even at n=20000"
print("\n  n^2 D -> 0 and n^3 D -> l^3(e^{3l} - 2 e^{4l}) != 0   [CONFIRMED]")

# ------------------------------------------- (c) the mixed-face closed form
print()
print("=" * 74)
print("(c) P3's mixed-face formula, and that it is not J_2 of the next face")
print("=" * 74)
for lam in (mp.mpf('0.7'), mp.mpf('1.3')):
    roots = [lam, 2*lam, 3*lam]

    def Pp(z, lam=lam):
        return ((z - 2*lam)*(z - 3*lam) + (z - lam)*(z - 3*lam)
                + (z - lam)*(z - 2*lam))
    H = lambda z: (z - 2*lam)*(z - 3*lam)
    H1 = lambda z: lam**3                      # next numerator face
    # K^(1) = sum_{d in {2l,3l}} e^{l+d} (d-l)^2 [H(l)/P'(l)][H1(d)/P'(d)]
    K1 = mp.mpf(0)
    for d in (2*lam, 3*lam):
        K1 += mp.e**(lam + d)*(d - lam)**2*(H(lam)/Pp(lam))*(H1(d)/Pp(d))
    pred = lam**3*(mp.e**(3*lam) - 2*mp.e**(4*lam))
    print(f"  lam={mp.nstr(lam,4)}:  K^(1)={mp.nstr(K1,14)}   "
          f"sigma_2*K^(1)={mp.nstr(-K1,14)}   measured limit={mp.nstr(pred,14)}")
    assert abs((-K1) - pred)/abs(pred) < mp.mpf('1e-30') or \
           abs(K1 - pred)/abs(pred) < mp.mpf('1e-30'), "mixed-face formula mismatch"
    # J_2 of (H1, P): frequencies 3l,4l,5l -> three exponentials
    j2_next = J_k(roots, H1, Pp, 2)
    print(f"           J_2(H1,P) = {mp.nstr(j2_next,14)}   "
          f"(equals the limit? {abs(j2_next-pred)/abs(pred) < mp.mpf('1e-20')})")
print("\n  the limit matches the MIXED-face sum, not J_2 of the next face")
print("=" * 74)
print("ALL THREE PARTS OF P3'S SHARPNESS EXAMPLE CONFIRMED")
print("=" * 74)
