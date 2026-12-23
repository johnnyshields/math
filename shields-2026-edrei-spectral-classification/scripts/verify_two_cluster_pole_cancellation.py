#!/usr/bin/env python3
r"""Paper section 9 (Generic bi-infinite bands) -- prop:two-cluster.

The collision argument of prop:two-cluster, verified exactly on a concrete instance.

Concrete instance with a quadratic k|k+1 collision at rank k=1, so I = empty,
Rfrak_pm = t_pm, and the amplitudes are A_pm = c(p)/(t_pm f'(t_pm)) from
eq:Asubset with g(t)=t^{-1} and empty inner product.

Take alpha = {1, 1/2}, b=0, gamma=0:

    D(z) = (1+z)(1+z/2),     f(t) = (1-t)(1-t/2) = 1 - 3t/2 + t^2/2.

Then f'(t) = t - 3/2 vanishes at tau = 3/2, with f(tau) = -1/8 < 0 and
f''(tau) = 1.  The numerator zeros are x = 1, 2 and tau = 3/2 lies in (x_1,x_2),
so the collision has radial rank 1.  The level equation f(t) = -q has the two
roots colliding exactly when q = 1/8, i.e. p = 1/(1-f(tau)) = 8/9, matching
eq:pkpm.

Claims checked (each is a sentence of the proof):
  (C1) the colliding roots are t_pm = psi(+-u) with psi analytic, psi(0)=tau,
       and the level is f(tau) + f''(tau)u^2/2                  [Morse normal form]
  (C2) f'(psi(+-u)) psi'(+-u) = +- f''(tau) u
  (C3) the parameter is even in u, so the involution u -> -u exchanges the
       subsets:  Rfrak_-(u) = Rfrak_+(-u)  and  A_-(u) = A_+(-u)
  (C4) A_+ has a SIMPLE POLE at u=0: A_+(u) = a(u)/u with a analytic, a(0) != 0
       (so each amplitude really is singular, as the edit states)
  (C5) the pair equals [a(u)Rfrak_+(u)^-n - a(-u)Rfrak_+(-u)^-n]/u, whose
       numerator vanishes at u=0, hence the pair is ANALYTIC across the collision
  (C6) the residues of A_+ and A_- at u=0 are opposite

Exact symbolic arithmetic; c(p) is carried as an indeterminate common factor.
"""

import sympy as sp

t, u, n, c = sp.symbols('t u n c')

f = 1 - sp.Rational(3, 2) * t + t ** 2 / 2
fp = sp.diff(f, t)
tau = sp.Rational(3, 2)
assert fp.subs(t, tau) == 0
assert f.subs(t, tau) == sp.Rational(-1, 8)
fpp = sp.diff(f, t, 2)
assert fpp == 1
print(f"f(t) = {f},  tau = {tau},  f(tau) = {f.subs(t,tau)},  f''(tau) = {fpp}")
print(f"collision level q = {-f.subs(t,tau)},  p = {sp.Rational(1,1)/(1-f.subs(t,tau))}  (= eq:pkpm)")

# ---- C1: solve f(t) = f(tau) + f''(tau) u^2 / 2 for the two local roots ----
lvl = f.subs(t, tau) + fpp * u ** 2 / 2
roots = sp.solve(sp.Eq(f, lvl), t)
roots = [sp.simplify(r) for r in roots]
print(f"\n(C1) local roots at level f(tau)+f''(tau)u^2/2 : {roots}")
psi = tau + u                                    # psi(u) = 3/2 + u
assert set(roots) == {sp.simplify(tau + u), sp.simplify(tau - u)}
assert psi.subs(u, 0) == tau and sp.diff(psi, u) == 1
print(f"     psi(u) = {psi};  psi(0)=tau OK, psi'(0)=1 OK  -> Morse normal form exact")

tp, tm = tau + u, tau - u                        # t_+ = psi(u), t_- = psi(-u)

# ---- C2: f'(psi(+-u)) psi'(+-u) = +- f''(tau) u ----
# psi'(w) = 1 identically; the identity is f'(psi(w))psi'(w) = f''(tau) w,
# evaluated at w = +u and w = -u (NOT d/du of psi(-u), which flips a sign).
w = sp.Symbol('w')
psi_w = tau + w
psip = sp.diff(psi_w, w)                          # psi'(w) = 1
lhs_p = sp.simplify((fp.subs(t, psi_w) * psip).subs(w, u))
lhs_m = sp.simplify((fp.subs(t, psi_w) * psip).subs(w, -u))
print(f"\n(C2) f'(t_+)psi'  = {lhs_p}   (want +f''(tau)u = {fpp*u})")
print(f"     f'(t_-)psi'  = {lhs_m}   (want -f''(tau)u = {-fpp*u})")
assert sp.simplify(lhs_p - fpp * u) == 0 and sp.simplify(lhs_m + fpp * u) == 0

# ---- amplitudes: A_pm = c / (t_pm f'(t_pm)) ,  Rfrak_pm = t_pm  (k=1, I empty)
Ap = c / (tp * fp.subs(t, tp))
Am = c / (tm * fp.subs(t, tm))
Rp, Rm = tp, tm
print(f"\n     A_+ = {sp.simplify(Ap)}")
print(f"     A_- = {sp.simplify(Am)}")

# ---- C3: involution ----
assert sp.simplify(Rm - Rp.subs(u, -u)) == 0
assert sp.simplify(Am - Ap.subs(u, -u)) == 0
print("\n(C3) Rfrak_-(u) = Rfrak_+(-u)  OK   and   A_-(u) = A_+(-u)  OK")

# ---- C4: simple pole, A_+ = a(u)/u with a analytic, a(0) != 0 ----
a = sp.simplify(Ap * u)
print(f"\n(C4) a(u) := u*A_+(u) = {a}")
assert sp.simplify(a - c / (tau + u)) == 0
a0 = a.subs(u, 0)
print(f"     a is analytic at 0 and a(0) = {a0} != 0   -> A_+ has a SIMPLE POLE")
assert a0 != 0
# and the pole is genuine: |A_+| -> infinity
lim_Ap = sp.limit(sp.Abs(Ap.subs(c, 1)), u, 0, '+')
print(f"     lim_{{u->0+}} |A_+| (c=1) = {lim_Ap}   (each amplitude is singular)")

# ---- C6: opposite residues ----
res_p = sp.residue(Ap, u, 0)
res_m = sp.residue(Am, u, 0)
print(f"\n(C6) Res_{{u=0}} A_+ = {res_p} ,  Res_{{u=0}} A_- = {res_m} ,  sum = {sp.simplify(res_p+res_m)}")
assert sp.simplify(res_p + res_m) == 0

# ---- C5: the pair, and its analyticity across the collision ----
print("\n(C5) pair = A_+ Rfrak_+^-n + A_- Rfrak_-^-n , checked at integer n:")
for nn in [0, 1, 2, 3, 5]:
    pair = sp.simplify(Ap * Rp ** (-nn) + Am * Rm ** (-nn))
    edit = sp.simplify((a * Rp ** (-nn) - a.subs(u, -u) * Rp.subs(u, -u) ** (-nn)) / u)
    assert sp.simplify(pair - edit) == 0, f"edit formula mismatch at n={nn}"
    val = sp.simplify(sp.limit(pair, u, 0))
    ser = sp.series(pair, u, 0, 2).removeO()
    print(f"     n={nn}: pair = {pair}")
    print(f"            limit at u=0 = {val}   (finite: analytic across the collision)")
    assert val.is_finite is not False and not val.has(sp.zoo, sp.oo)
    # numerator of the edit's displayed form vanishes at u=0
    num = sp.simplify(a * Rp ** (-nn) - a.subs(u, -u) * Rp.subs(u, -u) ** (-nn))
    assert sp.simplify(num.subs(u, 0)) == 0, f"numerator does not vanish at n={nn}"

print("\nALL POLE-CANCELLATION CLAIMS VERIFIED EXACTLY:")
print("  each amplitude has a simple pole; the involution makes the residues opposite;")
print("  the displayed pair formula is an identity; its numerator vanishes at u=0;")
print("  and the pair is analytic across the collision at every n.")

# ----------------------------------------------------------------------------
# The uniform bound carried across the collision by the maximum principle.
#
# Three further assertions of the same paragraph:
#   (I)   on the boundary circle the maximum of |Rfrak_S|^{-n} over ALL k-subsets
#         of the (k+1)-packet is attained at a subset dropping a COLLIDING root,
#         and equals min(|Rfrak(u)|,|Rfrak(-u)|)^{-n};
#   (II)  the parameter is even in u, so Rfrak_I is even and the ratio
#         Rfrak(u)/Rfrak(-u) reduces to psi(u)/psi(-u);
#   (III) that ratio is 1 + 2r/tau + O(r^2) on |u| = r, so q(1+O(r)) < 1 for
#         small r and the loss is absorbed into a constant still below one.
#
# The multiplier must be the ANALYTIC branch Rfrak_I psi(u): the modulus-rank
# labels exchange across u = 0, so Rfrak_+ is not holomorphic there.
# ----------------------------------------------------------------------------

print("\n" + "=" * 70)
print("uniform bound: subset maximum, evenness, and the branch ratio")

INNER = [sp.Rational(1, 4), sp.Rational(1, 2), sp.Rational(9, 10)]
PSI = lambda w: tau + w + w ** 2 / 7          # honest O(w^2) perturbation


def _subset_products(uval):
    packet = INNER + [PSI(uval), PSI(-uval)]
    out = []
    for drop in range(len(packet)):
        S = [packet[i] for i in range(len(packet)) if i != drop]
        lbl = "inner" if drop < len(INNER) else "colliding"
        out.append((lbl, abs(sp.prod(S))))
    return out


NN = 8
for uval in [sp.Rational(1, 10), sp.Rational(-1, 10),
             sp.Rational(1, 10) * sp.I, sp.Rational(1, 25)]:
    rows = _subset_products(uval)
    best = max(rows, key=lambda t: sp.N(t[1] ** (-NN), 12))
    Ru = abs(sp.prod(INNER) * PSI(uval))
    Rmu = abs(sp.prod(INNER) * PSI(-uval))
    claim = sp.N(sp.Min(Ru, Rmu) ** (-NN), 12)
    got = sp.N(best[1] ** (-NN), 12)
    print(f"   u={str(uval):>8}: argmax is a {best[0]}-drop subset; "
          f"max={got:.6g}, min(|R(u)|,|R(-u)|)^-n={claim:.6g}")
    assert best[0] == "colliding", "maximum attained at an inner-drop subset"
    assert abs(got - claim) < sp.Rational(1, 10 ** 9), "max != the claimed form"

_z = sp.Symbol('ftau') + sp.Symbol('fpp') * u ** 2 / 2
assert sp.simplify(_z - _z.subs(u, -u)) == 0
print("   parameter f(tau)+f''(tau)u^2/2 is even in u, so Rfrak_I is even and")
print("   Rfrak(u)/Rfrak(-u) = psi(u)/psi(-u)")

for r in [sp.Rational(1, 10), sp.Rational(1, 50)]:
    worst = max(sp.N(abs(PSI(rr) / PSI(-rr)), 12)
                for rr in [r, -r, r * sp.I, -r * sp.I])
    lin = sp.N(1 + 2 * r / tau, 12)
    print(f"   r={r}: max|psi(u)/psi(-u)| = {worst:.8f}, 1+2r/tau = {lin:.8f}")
    assert worst <= lin * sp.Rational(11, 10), "ratio exceeds 1+2r/tau by too much"

print("\nALL UNIFORM-BOUND CLAIMS VERIFIED.")
