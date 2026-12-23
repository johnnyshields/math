"""The k=1 reduction of eq:staircase-beta, and what a shift of exactly 1 would require.

At k = 1 the inner-cluster sum of eq:staircase-beta is empty, so the shift collapses to

    beta_1 = 1 + tauhat_1 f'''(tauhat_1) / (3 f''(tauhat_1)).

Two things follow, and this script asserts both.

(i)  The paper's own two models are checked against their closed forms: the neutral cosine
     symbol gives 1/2 and the Bessel a=1 symbol gives 1/3, matching eq:neutral-staircase-beta
     and the section-11 table.  This is an independent route to those numbers -- by the general
     k=1 formula rather than by the model-specific closed form.

(ii) beta_1 = 1 holds if and only if f'''(tauhat_1) = 0.  That is a real constraint, not a
     normalization: for the class of eq:product-intro the third derivative at the first
     negative critical point does not vanish in either model.  Recorded because a folklore
     "+1" appears in exactly-solvable Chebyshev-type families -- Flajolet-Sedgewick's
     Fibonacci-Chebyshev roots (4 cos^2(j pi/(h+1)))^{-1} give j^2 C/(n+1)^2 exactly -- and it
     is tempting to read that as a special case of eq:staircase-beta.  It is not: those roots
     come from a trigonometric identity for a finite continuant, the shift there carries no
     symbol dependence, and the general formula returns 1/2 and 1/3 rather than 1 on the two
     symbols the paper actually treats.

Run from the paper directory.
"""

from mpmath import besselj, cos, diff, findroot, mp, mpf, pi, sqrt

mp.dps = 40

FAIL = []


def cosine(t):
    """Neutral symbol f(t) = cos(2 sqrt t), the a = 1/2 member of the 0F1 family."""
    return cos(2 * sqrt(t))


def bessel_a1(t):
    """Bessel symbol f(t) = J_0(2 sqrt t), the a = 1 member."""
    return besselj(0, 2 * sqrt(t))


def first_negative_critical_point(f, lo, hi):
    """The r = 1 critical point: f' = 0 with f < 0, bracketed in (lo, hi)."""
    tau = findroot(lambda t: diff(f, t), (lo + hi) / 2)
    assert f(tau) < 0, ("critical value is not negative", tau, f(tau))
    return tau


def beta_rank_one(f, tau):
    """eq:staircase-beta at k = 1: the inner sum is empty, so only k and the jet term remain."""
    f2 = diff(f, tau, 2)
    f3 = diff(f, tau, 3)
    return 1 + tau * f3 / (3 * f2), f2, f3


print("eq:staircase-beta at k = 1 (empty inner-cluster sum)\n")

# --- (i) the two models, against their closed forms ------------------------------------
CASES = [
    ("cosine  f = cos(2 sqrt t)", cosine, pi ** 2 / 4, mpf(1) / 2),
    ("Bessel  f = J_0(2 sqrt t)", bessel_a1, None, mpf(1) / 3),
]
for name, f, tau_exact, want in CASES:
    if tau_exact is not None:
        tau = tau_exact
        assert abs(diff(f, tau)) < mpf(10) ** (-25), (name, "tau not critical")
    else:
        # J_0(2 sqrt t) has f' = 0 where J_1(2 sqrt t) = 0; first positive such point
        tau = first_negative_critical_point(f, mpf("3.0"), mpf("4.5"))
    beta, f2, f3 = beta_rank_one(f, tau)
    print(f"  {name}")
    print(f"    tauhat_1 = {mp.nstr(tau, 12)}   f'' = {mp.nstr(f2, 8)}   f''' = {mp.nstr(f3, 8)}")
    print(f"    beta_1   = {mp.nstr(beta, 12)}   closed form {mp.nstr(want, 8)}")
    if abs(beta - want) > mpf(10) ** (-20):
        FAIL.append(f"{name}: beta_1 = {beta} != {want}")
    # (ii) the shift is 1 only if the cubic jet vanishes
    if abs(f3) < mpf(10) ** (-20):
        FAIL.append(f"{name}: f''' vanishes, contradicting the recorded non-degeneracy")
    if abs(beta - 1) < mpf(10) ** (-6):
        FAIL.append(f"{name}: beta_1 came out 1, which the Chebyshev reading predicts "
                    f"and the paper's closed forms do not")

# --- (ii) stated as an identity: beta_1 = 1 <=> f''' = 0 ------------------------------
print("\n  beta_1 = 1 requires f'''(tauhat_1) = 0; neither model satisfies it, so the")
print("  folklore Chebyshev '+1' is not eq:staircase-beta specialized.")

print()
if FAIL:
    for f_ in FAIL:
        print("FAIL:", f_)
    raise SystemExit(1)
print("ALL PASS")
