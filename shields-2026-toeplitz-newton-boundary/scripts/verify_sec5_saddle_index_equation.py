#!/usr/bin/env python3
r"""Paper section 5 (Boundaries of the finite-packet theorem) -- sec:beyond-finite-packets.

The critical equation for the escaping pole and the existence of its solution.

The section defines the logarithmic growth eq:ar-growth

    a(r) = r d/dr log f_0(-r)

for f_eps(t) = f_0(t)/(1 + eps t), f_0 an entire type-I Laguerre-Polya symbol,
and states: "On the negative axis the critical equation reads
a(r)(1 - eps^{-1}/r) = 1, whose left side increases strictly from 0 at
r = eps^{-1}, so its solution exceeds eps^{-1} and runs to infinity with the
pole."

CHECK 1 (exact, sympy).  d/dr log f_eps(-r) = 0 is equivalent to
a(r)(1 - eps^{-1}/r) = 1, for symbols with a Weierstrass factor, with finitely
many zeros, and linear.

CHECK 2 (numeric, mpmath).  The left side L(r) = a(r)(1 - eps^{-1}/r) vanishes
at r = eps^{-1} and increases strictly on r > eps^{-1}, and the equation L(r)=1
has a solution there.  Existence is NOT automatic: L is bounded above by
sup_r a(r), so a root requires sup_r a(r) > 1.  With

    f_0(t) = e^{-gamma t} prod_i (1 - alpha_i t),
    a(r)  = gamma r + sum_i alpha_i r / (1 + alpha_i r),

sup_r a(r) is +inf when gamma > 0 or when f_0 has infinitely many zeros, and is
the number of zeros counted with multiplicity otherwise.  So a root exists for
every f_0 with two or more zeros, and fails exactly when f_0 has one zero and
gamma = 0 -- that is, exactly when f_0 is linear, the single case the section
excludes two sentences earlier on the unrelated ground that f_eps is then itself
Moebius.  In the linear case L(r) increases to the value 1 and never attains it.

CHECK 3.  The root r_*(eps) exceeds eps^{-1} and runs to infinity as eps -> 0.
"""

import sys

import mpmath as mp
import sympy as sp

mp.mp.dps = 40
failures = []


def check(name, ok, detail=""):
    if ok:
        print(f"PASS  {name}")
    else:
        print(f"FAIL  {name}   {detail}")
        failures.append(name)


# ---------------------------------------------------------------------------
# CHECK 1.  The critical equation, exactly.
# ---------------------------------------------------------------------------
print("CHECK 1  d/dr log f_eps(-r) = 0  <=>  a(r)(1 - eps^{-1}/r) = 1   (eq:ar-growth)\n")

r, eps, g, a1, a2 = sp.symbols("r eps gamma alpha1 alpha2", positive=True)

SYMBOLS = {
    "gamma > 0, no zeros:  f_0(t) = e^{-gamma t}": sp.exp(-g * sp.Symbol("t")),
    "two zeros:  f_0(t) = (1-a1 t)(1-a2 t)":
        (1 - a1 * sp.Symbol("t")) * (1 - a2 * sp.Symbol("t")),
    "linear:  f_0(t) = 1 - a1 t": 1 - a1 * sp.Symbol("t"),
    "mixed:  f_0(t) = e^{-gamma t}(1-a1 t)":
        sp.exp(-g * sp.Symbol("t")) * (1 - a1 * sp.Symbol("t")),
}

t = sp.Symbol("t")
for name, f0 in SYMBOLS.items():
    f0_neg = f0.subs(t, -r)
    a_of_r = sp.simplify(r * sp.diff(sp.log(f0_neg), r))
    # f_eps(-r) = f_0(-r)/(1 - eps r)
    crit = sp.simplify(sp.diff(sp.log(f0_neg) - sp.log(1 - eps * r), r))
    paper = sp.simplify(a_of_r * (1 - 1 / (eps * r)) - 1)
    # crit = a(r)/r - eps/(eps r - 1) = [a(r)(eps r - 1) - eps r] / [r(eps r - 1)], and
    # paper = a(r)(eps r - 1)/(eps r) - 1 = [a(r)(eps r - 1) - eps r]/(eps r),
    # so the two differ by the nonvanishing factor r(eps r - 1)/(eps r) on r > eps^{-1}.
    reconciled = sp.simplify(sp.together(paper - crit * (eps * r - 1) * r / (eps * r)))
    check(f"{name}", sp.simplify(reconciled) == 0,
          f"a={a_of_r}  crit={crit}  paper-form={paper}")
print()


# ---------------------------------------------------------------------------
# CHECK 2.  Monotonicity from 0 at r = eps^{-1}, and when a root exists.
# ---------------------------------------------------------------------------
print("CHECK 2  L(r) = a(r)(1 - eps^{-1}/r):  L(eps^{-1}) = 0, strictly increasing,")
print("         and L(r) = 1 solvable iff sup_r a(r) > 1\n")


def a_num(rv, gamma, alphas):
    """a(r) = gamma r + sum alpha_i r/(1 + alpha_i r) for f_0 = e^{-gamma t} prod (1-alpha_i t)."""
    rv = mp.mpf(rv)
    return gamma * rv + mp.fsum([al * rv / (1 + al * rv) for al in alphas])


def L(rv, gamma, alphas, e):
    return a_num(rv, gamma, alphas) * (1 - (1 / e) / mp.mpf(rv))


CASES = [
    ("gamma=1/2, no zeros", mp.mpf("0.5"), []),
    ("gamma=0, three zeros", mp.mpf(0), [mp.mpf(1), mp.mpf(2), mp.mpf("0.3")]),
    ("gamma=0, twelve zeros", mp.mpf(0), [mp.mpf(1) / (k + 1) for k in range(12)]),
    ("gamma=0, ONE zero (f_0 linear -- excluded by the section)", mp.mpf(0), [mp.mpf(1)]),
]
E = mp.mpf("0.01")          # eps, so eps^{-1} = 100

for name, gamma, alphas in CASES:
    r0 = 1 / E
    check(f"  L(eps^{{-1}}) = 0  [{name}]",
          abs(L(r0 * (1 + mp.mpf("1e-30")), gamma, alphas, E)) < mp.mpf("1e-25"),
          f"L={mp.nstr(L(r0, gamma, alphas, E), 8)}")

    grid = [r0 * mp.mpf(f) for f in ["1.0001", "1.01", "1.5", "3", "10", "300", "1e5"]]
    vals = [L(x, gamma, alphas, E) for x in grid]
    check(f"  L strictly increasing on r > eps^{{-1}}  [{name}]",
          all(vals[i] < vals[i + 1] for i in range(len(vals) - 1)),
          f"vals={[mp.nstr(v, 6) for v in vals]}")

    sup_a = mp.inf if gamma > 0 else mp.fsum([mp.mpf(1) for _ in alphas])
    solvable = sup_a > 1
    has_root = vals[-1] > 1
    check(f"  root of L(r)=1 exists iff sup a > 1  [{name}]",
          has_root == solvable,
          f"sup_a={sup_a} L(1e5/eps)={mp.nstr(vals[-1], 10)}")

    if not solvable:
        # the excluded linear symbol: L increases TO 1 and never attains it
        far = [L(r0 * mp.mpf(10) ** k, gamma, alphas, E) for k in (6, 9, 12)]
        check(f"  linear f_0: L -> 1 from below, never attained  [{name}]",
              all(v < 1 for v in far) and far[-1] > mp.mpf("0.999999"),
              f"L={[mp.nstr(v, 12) for v in far]}")
print()


# ---------------------------------------------------------------------------
# CHECK 3.  The root exceeds eps^{-1} and runs to infinity with the pole.
# ---------------------------------------------------------------------------
print("CHECK 3  the solution exceeds eps^{-1} and runs to infinity as eps -> 0\n")

gamma, alphas = mp.mpf(0), [mp.mpf(1), mp.mpf(2), mp.mpf("0.3")]
roots = []
for e in [mp.mpf("0.1"), mp.mpf("0.01"), mp.mpf("0.001"), mp.mpf("0.0001")]:
    root = mp.findroot(lambda x: L(x, gamma, alphas, e) - 1, 2 / e)
    roots.append((e, root))
    check(f"  root {mp.nstr(root, 10)} exceeds eps^{{-1}} = {mp.nstr(1 / e, 6)}",
          root > 1 / e, f"root={mp.nstr(root, 12)}")
check("  the root runs to infinity as eps -> 0",
      all(roots[i][1] < roots[i + 1][1] for i in range(len(roots) - 1))
      and roots[-1][1] > mp.mpf("1e4"),
      f"roots={[mp.nstr(x, 8) for _, x in roots]}")

if failures:
    print(f"\n{len(failures)} FAILURE(S): {failures}")
    sys.exit(1)
print("\nALL CHECKS PASS")
