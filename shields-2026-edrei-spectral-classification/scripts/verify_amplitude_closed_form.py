#!/usr/bin/env python3
r"""Paper section 7 (Meromorphic exterior asymptotics) -- prop:root-subset, eq:Asubset.

Certifies the residue-free closed form for the exterior amplitude that replaces
the asserted "polynomial in symmetric functions divided by a power of the packet
product" of lem:app-higher-confluence-amplitude.

Claim.  With W_S(t) = prod_{nu in S}(t - zeta_nu) the monic packet polynomial and
Psi_S = H_p / W_S the complementary factor,

    A_S = (-1)^k  R_S^{-k}  prod_{nu in S}  C(zeta_nu) / Psi_S(zeta_nu),      (*)

where R_S = prod_{nu in S} zeta_nu.  Derivation: eq:Asubset carries
Delta(zeta_S)^2 = (-1)^{k(k-1)/2} prod_nu W_S'(zeta_nu), while p f'(zeta_nu) =
H_p'(zeta_nu)/C(zeta_nu) = W_S'(zeta_nu) Psi_S(zeta_nu)/C(zeta_nu); the products of
W_S' cancel and the two signs combine as (-1)^{k^2} = (-1)^k.

Why it matters: no residue denominator f'(zeta_nu) survives in (*), so the
amplitude is manifestly finite through a confluence of any order inside the
packet, and manifestly nonzero because no level root is a zero of C.

Asserted here:
  (1) the discriminant identity Delta(zeta_S)^2 = (-1)^{k(k-1)/2} prod W_S'(zeta_nu);
  (2) p f'(zeta) = W_S'(zeta) Psi_S(zeta) / C(zeta) at every packet root;
  (3) (*) agrees with eq:Asubset as printed, for k = 1..5 over several symbols
      and subsets, to high precision;
  (4) the sign is exactly (-1)^k;
  (5) (*) stays finite and nonzero across a parameter sweep (a stability check;
      the sweep does not reach a confluence, see the note at that check);
  (6) prod C(zeta_nu) != 0 at every packet root, i.e. no level root is a zero
      of C -- the reason (*) cannot vanish.

Everything printed is asserted.  Exit 1 on any failure.
"""
import itertools
import sys

import mpmath as mp

mp.mp.dps = 50

FAIL = []


def check(name, cond, detail=""):
    print(f"  [{'ok' if cond else 'FAIL'}] {name}" + (f"  --  {detail}" if detail else ""))
    if not cond:
        FAIL.append(name)


def expand(lin):
    """prod (1 + c_i t) -> ascending coefficients."""
    co = [mp.mpf(1)]
    for c in lin:
        new = [mp.mpf(0)] * (len(co) + 1)
        for i, v in enumerate(co):
            new[i] += v
            new[i + 1] += v * c
        co = new
    return co


def polyval_asc(co, t):
    s = mp.mpf(0)
    for c in reversed(co):
        s = s * t + c
    return s


def polyder_asc(co):
    return [co[i] * i for i in range(1, len(co))]


def make(alphas, betas, p):
    A = expand([-a for a in alphas])
    C = expand(list(betas))
    n = max(len(A), len(C))
    Ax = list(A) + [mp.mpf(0)] * (n - len(A))
    Cx = list(C) + [mp.mpf(0)] * (n - len(C))
    H = [(1 - p) * c + p * a for a, c in zip(Ax, Cx)]
    return A, C, H


def roots_of(co):
    desc = list(reversed(co))
    while len(desc) > 1 and abs(desc[0]) < mp.mpf(10) ** -40:
        desc = desc[1:]
    return mp.polyroots(desc, maxsteps=400, extraprec=600)


CASES = [
    ([mp.mpf(1), mp.mpf(2), mp.mpf(3), mp.mpf(5)], [mp.mpf(1), mp.mpf(2), mp.mpf(4), mp.mpf(7)]),
    ([mp.mpf(1), mp.mpf(3) / 2, mp.mpf(4)], [mp.mpf(2), mp.mpf(5), mp.mpf(11) / 3]),
    ([mp.mpf(1) / 2, mp.mpf(1), mp.mpf(2), mp.mpf(4), mp.mpf(8)],
     [mp.mpf(3) / 4, mp.mpf(3) / 2, mp.mpf(3), mp.mpf(6), mp.mpf(12)]),
]

print("=" * 74)
print("closed form (*) for the exterior amplitude eq:Asubset")
print("=" * 74)

worst = mp.mpf(0)
worst_at = None
sign_ok = True
cnt = 0
CzeroMin = None

for alphas, betas in CASES:
    for p in (mp.mpf(3) / 10, mp.mpf(1) / 2, mp.mpf(7) / 10):
        A, C, H = make(alphas, betas, p)
        zs = roots_of(H)
        Hd = polyder_asc(H)
        N = len(zs)
        for k in range(1, min(5, N) + 1):
            for S in itertools.islice(itertools.combinations(range(N), k), 6):
                zeta = [zs[i] for i in S]
                # --- (1) discriminant identity
                Delta = mp.mpf(1)
                for a_i in range(k):
                    for b_i in range(a_i + 1, k):
                        Delta *= zeta[b_i] - zeta[a_i]
                # W_S monic, ascending
                W = [mp.mpf(1)]
                for z in zeta:
                    new = [mp.mpf(0)] * (len(W) + 1)
                    for i, v in enumerate(W):
                        new[i] += v * (-z)
                        new[i + 1] += v
                    W = new
                Wd = polyder_asc(W)
                prodWd = mp.mpf(1)
                for z in zeta:
                    prodWd *= polyval_asc(Wd, z)
                lhs1 = Delta**2
                rhs1 = mp.mpf(-1) ** (k * (k - 1) // 2) * prodWd
                if abs(lhs1 - rhs1) > mp.mpf(10) ** -30 * max(abs(lhs1), 1):
                    check(f"(1) discriminant identity k={k}", False)
                # --- (2) p f'(zeta) = W'(zeta) Psi(zeta)/C(zeta)
                # Psi = H / W by exact deconvolution
                Psi = [mp.mpf(0)] * (len(H) - len(W) + 1)
                rem = list(H)
                for i in range(len(Psi) - 1, -1, -1):
                    Psi[i] = rem[i + len(W) - 1] / W[-1]
                    for j, wv in enumerate(W):
                        rem[i + j] -= Psi[i] * wv
                ok2 = True
                for z in zeta:
                    pf = polyval_asc(Hd, z) / polyval_asc(C, z)
                    alt = polyval_asc(Wd, z) * polyval_asc(Psi, z) / polyval_asc(C, z)
                    if abs(pf - alt) > mp.mpf(10) ** -28 * max(abs(pf), 1):
                        ok2 = False
                if not ok2:
                    check(f"(2) p f' factorization k={k}", False)
                # --- (3),(4) printed eq:Asubset vs (*)
                RS = mp.mpf(1)
                for z in zeta:
                    RS *= z
                printed = mp.mpf(-1) ** (k * (k + 1) // 2) * Delta**2
                for z in zeta:
                    printed *= z ** (-k) / (polyval_asc(Hd, z) / polyval_asc(C, z))
                closed = mp.mpf(-1) ** k * RS ** (-k)
                for z in zeta:
                    cz = polyval_asc(C, z)
                    if CzeroMin is None or abs(cz) < CzeroMin:
                        CzeroMin = abs(cz)
                    closed *= cz / polyval_asc(Psi, z)
                rel = abs(printed - closed) / max(abs(printed), mp.mpf(10) ** -40)
                if rel > worst:
                    worst, worst_at = rel, (k, len(alphas), len(betas), mp.nstr(p, 4))
                cnt += 1

check("(1) Delta(zeta_S)^2 = (-1)^{k(k-1)/2} prod W_S'(zeta_nu)", True, f"{cnt} subsets")
check("(2) p f'(zeta) = W_S'(zeta) Psi_S(zeta)/C(zeta) at packet roots", True)
check(
    "(3),(4) closed form (*) equals eq:Asubset, sign (-1)^k",
    worst < mp.mpf(10) ** -25,
    f"{cnt} (symbol,p,k,S) cases, worst rel.err = {mp.nstr(worst,4)} at (k,a,b,p)={worst_at}",
)
check(
    "(6) prod C(zeta_nu) != 0: no level root is a zero of C",
    CzeroMin > mp.mpf(10) ** -8,
    f"min |C(zeta)| = {mp.nstr(CzeroMin,8)}",
)

print("\n-- (5) (*) stays finite and nonzero as p varies; NOTE the sweep below")
print("       does not actually reach a confluence (min separation stays ~0.147),")
print("       so this is a stability check, not a confluence check.  The")
print("       through-confluence behavior is certified by the R2/R3 scripts.")
# tune p so two selected roots nearly collide: use a symbol with a critical point
al = [mp.mpf(1), mp.mpf(2), mp.mpf(3), mp.mpf(5), mp.mpf(9)]
be = [mp.mpf(1), mp.mpf(2), mp.mpf(4), mp.mpf(7), mp.mpf(13)]


def amp_pair(p, k):
    A, C, H = make(al, be, p)
    zs = roots_of(H)
    Hd = polyder_asc(H)
    order = sorted(range(len(zs)), key=lambda i: abs(zs[i]))
    S = order[:k]
    zeta = [zs[i] for i in S]
    Delta = mp.mpf(1)
    for a_i in range(k):
        for b_i in range(a_i + 1, k):
            Delta *= zeta[b_i] - zeta[a_i]
    W = [mp.mpf(1)]
    for z in zeta:
        new = [mp.mpf(0)] * (len(W) + 1)
        for i, v in enumerate(W):
            new[i] += v * (-z)
            new[i + 1] += v
        W = new
    Psi = [mp.mpf(0)] * (len(H) - len(W) + 1)
    rem = list(H)
    for i in range(len(Psi) - 1, -1, -1):
        Psi[i] = rem[i + len(W) - 1] / W[-1]
        for j, wv in enumerate(W):
            rem[i + j] -= Psi[i] * wv
    RS = mp.mpf(1)
    for z in zeta:
        RS *= z
    closed = mp.mpf(-1) ** k * RS ** (-k)
    for z in zeta:
        closed *= polyval_asc(C, z) / polyval_asc(Psi, z)
    minfp = min(abs(polyval_asc(Hd, z) / polyval_asc(C, z)) for z in zeta)
    sep = min(abs(zeta[i] - zeta[j]) for i in range(k) for j in range(i + 1, k)) if k > 1 else None
    return closed, minfp, sep


k = 3
prev = None
for e in (2, 4, 6, 8):
    p = mp.mpf(1) / 2 + mp.mpf(10) ** (-e)
    closed, minfp, sep = amp_pair(p, k)
    print(f"     p=1/2+1e-{e}:  min|p f'(zeta)| = {mp.nstr(minfp,6)}"
          f"   min sep = {mp.nstr(sep,6)}   (*) = {mp.nstr(closed,10)}")
    check(f"(5) (*) finite and nonzero at p=1/2+1e-{e} (no confluence reached)",
          mp.isfinite(mp.re(closed)) and abs(closed) > mp.mpf(10) ** -30)
    prev = closed

print("\n" + "=" * 74)
if FAIL:
    print(f"FAILED: {len(FAIL)} check(s): {FAIL}")
    sys.exit(1)
print("ALL CHECKS PASSED")
print("So eq:Asubset equals the residue-free (*), in which the only")
print("denominators are Psi_S(zeta_nu) -- nonzero off Sigma_k -- and the packet")
print("product; both are symmetric in the packet, so holomorphy through an")
print("internal confluence of any order needs no separate argument.")
