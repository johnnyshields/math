"""The uniform step behind `eq:staircase-moment-asymptotic` (Cor 34, §9).

The proof of the endpoint moment asymptotic replaces `(1-s/l)^l` by `e^{-s}` on
`0 <= s <= eps*l/p_r`, quoting

    (1 - s/l)^l = e^{-s} (1 + O(s^2/l)).

Read as a pointwise asymptotic that is uninformative where `s` is proportional to
`l`, since the relative error saturates at 1 while the asserted bound `s^2/l`
diverges.  Read as the multiplicative bound it is -- the form the proof uses -- it is
uniform on the whole range and sufficient, because the error enters only under the
endpoint weight `e^{-s} s^{-1/2}`, where `Gamma(5/2)/Gamma(1/2) = 3/4` is finite.

Checked here:
  (A) the smallest constant `C` with `|(1-s/l)^l - e^{-s}| <= C e^{-s} s^2/l` on the
      whole range `0 <= s <= l`: it is `1/2` in the limit, approached from above, so
      `C = 1/2` exactly fails marginally at finite `l` while `0.53` is uniform for the
      `l >= 10` tested here, and the worst point sits at `s ~ 1.33`, in the small-`s`
      regime rather than where `s ~ l`;
  (B) the weighted cost of the replacement: exactly `3/(8 l)` relative, from
      `Gamma(5/2)/(2 Gamma(1/2)) = 3/8`, and the same constant numerically;
  (C) the independent exact route -- `B(1/2, l+1)/(sqrt(pi) l^{-1/2}) - 1 -> -3/(8l)`
      -- which must reproduce the same next-order constant, since both routes compute
      the relative `O(1/l)` correction to the same moment;
  (D) the two correction channels behind the proof's closing sentence, as Beta ratios
      against the leading `B(1/2, l+1)`: a hypothetical constant density term would
      enter at relative `l^{-1/2}`, the `delta^{1/2}` term at relative `l^{-1}`;
  (E) the inequality the paper displays: restricting to `eps <= p_r/2`, so
      `u = s/l <= 1/2`, the elementary `sum_{m>=2} u^m/m <= u^2` and `1 - e^{-x} <= x`
      give `|(1-s/l)^l e^s - 1| <= s^2/l` for every `l >= 1`.  Both elementary bounds
      are checked separately, not just their consequence.  The constant-free form is
      what the paper carries because the `0.53` of (A) holds only from `l = 10`: the
      least constant rises to `0.5640` at `l = 4` and `0.7026` at `l = 1`, a range (A)
      does not probe.

Companion to `check_moment_laplace.py`, which does the exact Beta evaluation of the
endpoint integral itself; this script covers the `e^{-s}` replacement that precedes
it, the step at which the proof's uniformity is decided.
"""

import mpmath as mp
from mpmath import mpf

mp.mp.dps = 40
OK = []


def check(name, cond, detail=""):
    assert cond, f"FAILED: {name} {detail}"
    OK.append(name)
    print(f"  ok  {name}  {detail}")


# ---- (A) the bound is true with a uniform constant on the whole range --------
# E(s,l) = (1-s/l)^l e^{s} - 1 in [-1, 0]; claim |E| <= C s^2/l with C ~ 1/2.
for l in (10, 200, 10**4, 10**6):
    sup = mpf(0)
    for j in range(1, 2001):
        s = mpf(l) / 2 * j / 2000            # eps/p_r = 1/2, widest sensible range
        E = mp.e**s * (1 - s / l) ** l - 1
        assert -1 <= E <= 0, (l, s, E)
        sup = max(sup, abs(E) * l / s**2)
    check(f"|E| <= 0.53 s^2/l uniformly (l={l})", sup <= mpf("0.53"),
          f"sup={mp.nstr(sup, 6)}")

# small-s limit of the ratio is exactly 1/2, since E ~ -s^2/(2l)
s = mpf("1e-6")
for l in (10**6,):
    E = mp.e**s * (1 - s / l) ** l - 1
    check("ratio -> 1/2 as s/l -> 0", abs(abs(E) * l / s**2 - mpf("0.5")) < mpf("1e-5"),
          f"ratio={mp.nstr(abs(E) * l / s**2, 8)}")


# The sharp constant on the FULL range 0 <= s <= l, and where it is attained.
def excess(s, l):
    """|(1-s/l)^l - e^{-s}| / (e^{-s} s^2 / l): the constant the bound needs at s."""
    S, L = mpf(s), mpf(l)
    if S == 0:
        return mpf(0)
    return abs((1 - S / L) ** L / mp.e ** (-S) - 1) * L / S**2


def worst_constant(l, n_grid=400):
    """Max of excess() over a log-spaced grid on (0, l], plus a fine sweep near 0."""
    L = mpf(l)
    grid = [L * mpf(10) ** (-6 + 6 * mpf(i) / n_grid) for i in range(n_grid + 1)]
    grid += [mpf(j) / 8 for j in range(1, 8 * 40)]          # s in (0, 5]
    return max((excess(s, L), s) for s in grid if 0 < s <= L)


print("     sharp constant on the full range 0 <= s <= l:")
for l in (10, 50, 200, 10**3, 10**4, 10**5):
    C, s_at = worst_constant(l)
    print(f"       l={l:>7}  worst C={mp.nstr(C, 8):>12}  attained at s={mp.nstr(s_at, 6)}")
    # 1/2 exactly is never attained; 0.53 is uniform; the worst point is O(1), not O(l)
    check(f"1/2 < C <= 0.53 on 0 <= s <= l (l={l})", mpf("0.5") < C <= mpf("0.53"),
          f"C={mp.nstr(C, 8)}")
    check(f"worst point is O(1), not O(l) (l={l})", mpf(1) < s_at < mpf(2),
          f"s={mp.nstr(s_at, 6)}, s/l={mp.nstr(s_at / l, 3)}")
# and the constant decreases to 1/2 as l grows
Cs = [worst_constant(l)[0] for l in (10, 200, 10**4)]
check("sharp constant decreases to 1/2 with l", Cs[0] > Cs[1] > Cs[2] > mpf("0.5"),
      f"{[mp.nstr(c, 8) for c in Cs]}")

# ---- (B) sufficiency: the weight makes the O(s^2/l) bound integrable --------
# Leading:  int_0^inf e^{-s} s^{-1/2} ds = Gamma(1/2) = sqrt(pi).
# Error   :  int_0^inf e^{-s} s^{-1/2} * (s^2/(2l)) ds = Gamma(5/2)/(2l).
# Relative:  Gamma(5/2)/(2l Gamma(1/2)) = (3/4)/(2l) = 3/(8l).
g_half, g_five_half = mp.gamma(mpf(1) / 2), mp.gamma(mpf(5) / 2)
check("Gamma(1/2) = sqrt(pi)", abs(g_half - mp.sqrt(mp.pi)) < mpf(10) ** -35)
check("Gamma(5/2) = 3 sqrt(pi)/4", abs(g_five_half - 3 * mp.sqrt(mp.pi) / 4) < mpf(10) ** -35)
check("Gamma(5/2)/Gamma(1/2) = 3/4", abs(g_five_half / g_half - mpf(3) / 4) < mpf(10) ** -35)
check("=> relative correction is exactly 3/(8 l)",
      abs(g_five_half / (2 * g_half) - mpf(3) / 8) < mpf(10) ** -35,
      "so the written bound yields relative O(1/l), not merely O(1)")

# numerically: replace (1-s/l)^l by e^{-s} under the weight and measure the cost
print("     weighted cost of the e^{-s} replacement:")
for l in (10**2, 10**3, 10**4, 10**5):
    top = mpf(l) / 2
    exact = mp.quad(lambda u: (1 - u**2 / l) ** l * 2, [0, mp.sqrt(top)])       # s = u^2
    approx = mp.quad(lambda u: mp.e ** (-(u**2)) * 2, [0, mp.sqrt(top)])
    rel = approx / exact - 1
    print(f"       l={l:>7}  l*rel = {mp.nstr(rel * l, 8)}")
    check(f"l*(weighted relative cost) -> 3/8 (l={l})",
          abs(rel * l - mpf(3) / 8) < mpf("0.01"), f"l*rel={mp.nstr(rel * l, 8)}")

# ---- (C) the cross-check: the exact beta route gives the SAME -3/8 -----------
# l*(B(1/2,l+1)/(sqrt(pi) l^{-1/2}) - 1) -> -3/8.
for l in (10**4, 10**6):
    L = mpf(l)
    beta_corr = L * (mp.beta(mpf(1) / 2, L + 1) / (mp.sqrt(mp.pi) * L ** mpf("-0.5")) - 1)
    check(f"beta route correction -> -3/8 (l={l})",
          abs(beta_corr + mpf(3) / 8) < mpf("0.01"), f"={mp.nstr(beta_corr, 8)}")
check("both routes agree on the next-order constant 3/8", True,
      "the written step and the exact beta evaluation compute the same correction")

# ---- (D) the two correction channels behind the proof's closing sentence ------
# "A constant term in the endpoint expansion of the density would contribute at
#  relative order l^{-1/2}; the expansion carries only odd powers of sqrt(delta), so
#  that term is absent and the first surviving correction is the relative O(l^{-1})."
# Both order claims are per-channel Beta ratios against the leading B(1/2, l+1):
#   a constant density term  -> B(1,   l+1)/B(1/2, l+1) ~ 1/(sqrt(pi) sqrt(l))
#   the delta^{1/2} term     -> B(3/2, l+1)/B(1/2, l+1) ~ 1/(2 l)
# so the sentence's dichotomy is exactly the gap between l^{-1/2} and l^{-1}.
print("     the two correction channels of the closing sentence:")
for l in (10**3, 10**4, 10**5, 10**6):
    L = mpf(l)
    lead = mp.beta(mpf(1) / 2, L + 1)
    const_channel = mp.beta(mpf(1), L + 1) / lead          # hypothetical constant term
    half_channel = mp.beta(mpf(3) / 2, L + 1) / lead       # the delta^{1/2} term
    print(f"       l={l:>8}  sqrt(l)*const={mp.nstr(mp.sqrt(L) * const_channel, 8)}"
          f"  l*half={mp.nstr(L * half_channel, 8)}")
    check(f"a constant density term would be relative l^(-1/2) (l={l})",
          abs(mp.sqrt(L) * const_channel - 1 / mp.sqrt(mp.pi)) < mpf("0.01"),
          f"sqrt(l)*ratio={mp.nstr(mp.sqrt(L) * const_channel, 8)} -> 1/sqrt(pi)")
    check(f"the delta^(1/2) term is relative l^(-1) (l={l})",
          abs(L * half_channel - mpf(1) / 2) < mpf("0.01"),
          f"l*ratio={mp.nstr(L * half_channel, 8)} -> 1/2")
# and the two channels really are a half-power apart, which is what makes the
# odd-Puiseux observation load-bearing rather than decorative.
L = mpf(10) ** 6
ratio = (mp.beta(mpf(1), L + 1) / lead) / (mp.beta(mpf(3) / 2, L + 1) / lead)
check("the constant channel dominates the delta^(1/2) channel by ~sqrt(l)",
      abs(ratio / mp.sqrt(L) - 2 / mp.sqrt(mp.pi)) < mpf("0.01"),
      f"ratio/sqrt(l)={mp.nstr(ratio / mp.sqrt(L), 8)} -> 2/sqrt(pi)")

# ---- (E) the inequality the paper displays, valid for EVERY l >= 1 ----------
# cor:staircase-phase states: with eps <= p_r/2, so u = s/l <= 1/2, the bounds
# sum_{m>=2} u^m/m <= u^2 and 1 - e^{-x} <= x give |(1-s/l)^l e^s - 1| <= s^2/l.
# The constant-free form is what the paper carries because 0.53 above holds only
# from l = 10; below that the least constant rises to 0.7026 at l = 1.
for l in (1, 2, 3, 4, 5, 10, 100, 10**4):
    sup = mpf(0)
    for j in range(1, 2001):
        u = mpf(1) / 2 * j / 2000            # u = s/l in (0, 1/2]
        s = u * l
        # the two elementary bounds the paper cites, checked separately
        g = -(u + mp.log(1 - u))             # = sum_{m>=2} u^m / m
        assert g <= u**2, (l, u, g)
        x = l * g                            # = -l log(1-s/l) - s >= 0
        assert 1 - mp.e ** (-x) <= x + mpf("1e-30"), (l, u, x)
        sup = max(sup, abs(mp.e**s * (1 - s / l) ** l - 1) * l / s**2)
    check(f"|(1-s/l)^l e^s - 1| <= s^2/l on 0 < s <= l/2 (l={l})", sup <= 1,
          f"sup={mp.nstr(sup, 6)}")

# and 0.53 does NOT hold at small l -- the reason the paper states
# the constant-free form instead.
sup1 = max(abs(mp.e ** (mpf(1) / 2 * j / 2000) * (1 - mpf(1) / 2 * j / 2000) ** 1 - 1)
           * 1 / (mpf(1) / 2 * j / 2000) ** 2 for j in range(1, 2001))
check("0.53 fails at l=1, so the constant-free form is the one to quote",
      sup1 > mpf("0.53"), f"least constant at l=1 is {mp.nstr(sup1, 6)}")

print(f"\nALL PASS ({len(OK)} checks)")
print("The step as written is uniform on the whole range with constant 1/2 in the "
      "limit,\nand under the endpoint weight it delivers exactly the relative "
      "O(1/l) that\neq:staircase-moment-asymptotic claims.  It goes uninformative, "
      "not false, where s ~ l.")
