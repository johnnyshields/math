#!/usr/bin/env python3
r"""Paper section 11 (Cross-rank increments and ordered subclasses) -- sec:increments.

Referee objection to prop:rank-increment.  Its last sentence asserts

    "No universal sign or stochastic order exists"

but its proof cites only prop:app-cross-rank, an exact FINITE-n statement at
q = 1/2, n = 10.  Failure of finite-n cross-rank interlacing is a different
assertion from failure of a sign or a stochastic order between the LIMITING
measures, so the printed proof does not establish the claim.  (The paper is
aware of the distinction elsewhere: the paragraph closing thm:q-rank-order says
stochastic ordering fails "by the crossing exhibited in the proof of
prop:rank-increment", and q:rank-order asks whether the q-model measures are
ordered.)

A limiting counterexample is already available from the paper's own objects, and
this script certifies it.  Two facts about the geometric q-model D_q of
thm:q-rank-order:

  (i)  D_q is SELF-DUAL, D_q^vee = D_q, so by cor:self-dual and
       eq:measure-duality every mu_{q,k} is symmetric about 1/2;
  (ii) thm:q-rank-order proves strict OUTWARD nesting I_1 ( I_3 ( I_5 ( ...

Symmetry forces F_{q,k}(1/2) = 1/2 for every k.  Strict outward nesting puts
mass of mu_{q,k+2} strictly to the left of I_k, so F_{q,k+2} > F_{q,k} = 0 just
inside the left edge of I_{k+2}; and strictly to the right, so
F_{q,k+2} < F_{q,k} = 1 just inside the right edge.  The distribution functions
therefore CROSS: no stochastic order holds.  Equal total mass with
supp mu_{k+2} ) supp mu_k likewise forces the signed density increment of
eq:measure-increment to change sign.

Distribution functions come from the phase law eq:phase-law,
mu_{f,k}([p, p_{k,+}]) = vartheta_k(p)/pi, i.e. F_k(p) = 1 - vartheta_k(p)/pi,
with vartheta_k(p) = arg zeta_k(p) the upper-half-plane member of the active
rank-(k,k+1) pair.  Densities come from the implicit-differentiation form
mu_{f,k}'(p) = -vartheta_k'(p)/pi = -Im(-(q'/q)/R(zeta_k))/pi.

Asserted here:
  (1) band endpoints satisfy p_{k,-} = 1 - p_{k,+} (self-duality) and
      I_1 ( I_3 ( I_5 strictly (thm:q-rank-order);
  (2) F_{q,k}(1/2) = 1/2 for k = 1,3,5 (symmetry about 1/2);
  (3) F_{q,3} > F_{q,1} strictly just inside the left edge of I_3;
  (4) F_{q,3} < F_{q,1} strictly just inside the right edge of I_3;
  (5) hence the CDFs cross: neither F_3 <= F_1 nor F_1 <= F_3 holds on [0,1],
      so mu_{q,1} and mu_{q,3} are NOT stochastically ordered;
  (6) the signed density increment mu_3' - mu_1' changes sign: positive on
      I_3 \ I_1, negative at p = 1/2;
  (7) the same for the pair (3,5), so the phenomenon is not an artifact of
      rank one.

Everything printed is asserted.  Exit 1 on any failure.
"""
import sys

import mpmath as mp

mp.mp.dps = 40

FAIL = []


def check(name, cond, detail=""):
    print(f"  [{'ok' if cond else 'FAIL'}] {name}" + (f"  --  {detail}" if detail else ""))
    if not cond:
        FAIL.append(name)


QQ = mp.mpf(1) / 2
M = 16  # q^15 ~ 3e-5; truncation keeps f a rational Schoenberg-Edrei symbol


def alphas():
    return [QQ**m for m in range(M)]


def betas():
    return [QQ**m for m in range(M)]


def f(t):
    num = den = mp.mpf(1)
    for a in alphas():
        num *= 1 - a * t
    for b in betas():
        den *= 1 + b * t
    return num / den


def fprime(t):
    s = mp.mpf(0)
    for a in alphas():
        s -= a / (1 - a * t)
    for b in betas():
        s -= b / (1 + b * t)
    return f(t) * s


def Rpick(z):
    s = mp.mpf(0)
    for a in alphas():
        s -= a / (1 - a * z)
    for b in betas():
        s -= b / (1 + b * z)
    return -z * s


def expand(lin):
    co = [mp.mpf(1)]
    for c in lin:
        new = [mp.mpf(0)] * (len(co) + 1)
        for i, v in enumerate(co):
            new[i] += v
            new[i + 1] += v * c
        co = new
    return list(reversed(co))


A_COEFFS = expand([-a for a in alphas()])
C_COEFFS = expand([b for b in betas()])


def level_roots(p):
    n = max(len(A_COEFFS), len(C_COEFFS))
    A = [mp.mpf(0)] * (n - len(A_COEFFS)) + list(A_COEFFS)
    C = [mp.mpf(0)] * (n - len(C_COEFFS)) + list(C_COEFFS)
    co = [(1 - p) * c + p * a for a, c in zip(A, C)]
    rts = mp.polyroots(co, maxsteps=400, extraprec=600)
    return sorted(rts, key=lambda r: abs(r))


def upper_member(p, k):
    r = level_roots(p)
    t1, t2 = r[k - 1], r[k]
    conj = abs(abs(t1) - abs(t2)) < mp.mpf(10) ** -12 * abs(t1) and abs(mp.im(t1)) > mp.mpf(10) ** -14
    z = t1 if mp.im(t1) > 0 else t2
    return z, conj


def theta(p, k):
    """vartheta_k(p) = arg zeta_k(p), extended by 0 / pi off the band."""
    z, conj = upper_member(p, k)
    if not conj:
        # off the band the pair is real: the phase law has already saturated
        return mp.mpf(0) if mp.re(z) > 0 else mp.pi
    return mp.arg(z)


def F(p, k):
    """F_k(p) = mu_{f,k}([0,p]) = 1 - vartheta_k(p)/pi   (eq:phase-law)."""
    return 1 - theta(p, k) / mp.pi


def density(p, k):
    z, conj = upper_member(p, k)
    if not conj:
        return mp.mpf(0)
    qq = (1 - p) / p
    qprime = -1 / p**2
    return -mp.im(-(qprime / qq) / Rpick(z)) / mp.pi


def _bisect_fprime(lo, hi):
    flo = fprime(lo)
    assert flo * fprime(hi) < 0, f"no sign change of f' on ({lo},{hi})"
    for _ in range(220):
        mid = (lo + hi) / 2
        if fprime(mid) * flo <= 0:
            hi = mid
        else:
            lo = mid
            flo = fprime(lo)
    return (lo + hi) / 2


def band(k):
    xs = sorted([1 / a for a in alphas()])
    ys = sorted([1 / b for b in betas()])
    e = mp.mpf(10) ** -20
    tau_p = _bisect_fprime(xs[k - 1] + e, xs[k] - e)
    tau_m = _bisect_fprime(-ys[k] + e, -ys[k - 1] - e)
    return 1 / (1 - f(tau_m)), 1 / (1 - f(tau_p))


print("=" * 74)
print(f"self-dual geometric q-model of thm:q-rank-order, q={mp.nstr(QQ,4)}, M={M}")
print("=" * 74)

RANKS = (1, 3, 5)
B = {}
print("\n-- (1) bands: self-duality and strict outward nesting (thm:q-rank-order) --")
for k in RANKS:
    lo, hi = band(k)
    B[k] = (lo, hi)
    print(f"     I_{k} = [{mp.nstr(lo,12)}, {mp.nstr(hi,12)}]")
    check(f"k={k}: p_- = 1 - p_+ (self-dual band, cor:self-dual)", abs(lo - (1 - hi)) < mp.mpf(10) ** -25)
for k in (1, 3):
    lo, hi = B[k]
    lo2, hi2 = B[k + 2]
    check(
        f"I_{k} ( I_{k+2} strictly",
        lo2 < lo and hi2 > hi,
        f"left {mp.nstr(lo2,8)}<{mp.nstr(lo,8)}, right {mp.nstr(hi2,8)}>{mp.nstr(hi,8)}",
    )

print("\n-- (2) symmetry about 1/2:  F_k(1/2) = 1/2 --")
for k in RANKS:
    v = F(mp.mpf(1) / 2, k)
    check(f"k={k}: F_k(1/2) = 1/2", abs(v - mp.mpf(1) / 2) < mp.mpf(1) / 200, f"={mp.nstr(v,10)}")

print("\n-- (3),(4),(5) the distribution functions cross: no stochastic order --")
for k in (1, 3):
    lo, hi = B[k]
    lo2, hi2 = B[k + 2]
    # a point strictly inside I_{k+2} and strictly left of I_k
    pL = (lo2 + lo) / 2
    pR = (hi + hi2) / 2
    FkL, Fk2L = F(pL, k), F(pL, k + 2)
    FkR, Fk2R = F(pR, k), F(pR, k + 2)
    print(f"\n     pair ({k},{k+2}):")
    print(f"       p={mp.nstr(pL,10)} (in I_{k+2}, left of I_{k}):"
          f"  F_{k}={mp.nstr(FkL,10)}  F_{k+2}={mp.nstr(Fk2L,10)}")
    print(f"       p={mp.nstr(pR,10)} (in I_{k+2}, right of I_{k}):"
          f"  F_{k}={mp.nstr(FkR,10)}  F_{k+2}={mp.nstr(Fk2R,10)}")
    check(f"({k},{k+2}): F_{k} = 0 left of its band", abs(FkL) < mp.mpf(10) ** -12)
    check(f"({k},{k+2}): F_{k+2} > F_{k} strictly on the left", Fk2L > FkL + mp.mpf(10) ** -6,
          f"gap={mp.nstr(Fk2L-FkL,6)}")
    check(f"({k},{k+2}): F_{k} = 1 right of its band", abs(FkR - 1) < mp.mpf(10) ** -12)
    check(f"({k},{k+2}): F_{k+2} < F_{k} strictly on the right", Fk2R < FkR - mp.mpf(10) ** -6,
          f"gap={mp.nstr(FkR-Fk2R,6)}")
    check(
        f"({k},{k+2}): CDFs CROSS -> mu_{k} and mu_{k+2} are NOT stochastically ordered",
        (Fk2L > FkL) and (Fk2R < FkR),
    )

print("\n-- (6),(7) the signed density increment of eq:measure-increment changes sign --")
for k in (1, 3):
    lo, hi = B[k]
    lo2, _ = B[k + 2]
    pL = (lo2 + lo) / 2
    half = mp.mpf(1) / 2
    dL = density(pL, k + 2) - density(pL, k)
    dH = density(half, k + 2) - density(half, k)
    print(f"\n     pair ({k},{k+2}):")
    print(f"       p={mp.nstr(pL,10)}:  mu_{k+2}'={mp.nstr(density(pL,k+2),8)}"
          f"  mu_{k}'={mp.nstr(density(pL,k),8)}  increment={mp.nstr(dL,8)}")
    print(f"       p=0.5       :  mu_{k+2}'={mp.nstr(density(half,k+2),8)}"
          f"  mu_{k}'={mp.nstr(density(half,k),8)}  increment={mp.nstr(dH,8)}")
    check(f"({k},{k+2}): increment > 0 on I_{k+2} \\ I_{k}", dL > mp.mpf(10) ** -6, f"={mp.nstr(dL,6)}")
    check(f"({k},{k+2}): increment < 0 at p=1/2", dH < -mp.mpf(10) ** -6, f"={mp.nstr(dH,6)}")
    check(f"({k},{k+2}): increment has NO universal sign", dL > 0 > dH)

print("\n" + "=" * 74)
if FAIL:
    print(f"FAILED: {len(FAIL)} check(s): {FAIL}")
    sys.exit(1)
print("ALL CHECKS PASSED")
print("Conclusion: prop:rank-increment's assertion is TRUE, and a limiting")
print("counterexample is available from thm:q-rank-order plus cor:self-dual")
print("alone -- strict outward nesting of symmetric bands forces the")
print("distribution functions to cross.  The printed proof, which cites only")
print("the finite-n prop:app-cross-rank, does not establish it.")
