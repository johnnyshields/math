"""Absolute-radius constants for the topological-stability corollaries.

Checks the numeric chain behind `eq:absolute-radius`, `eq:inverse-comparison`
and `eq:W1-stability` at the radius r = 1/6:

    |L_nu|      <= -log(1-r)      = log(6/5)
    |L_nu'|     <= 1/(1-r)        = 6/5
    |Xi' - 1|   <= r/(1-r) + r/(1-r)^2 = 11/25 < 1/2
    |Xi(w) - w| <= (11/25) r      = 11/150   (the paper states the weaker 1/12)
    Re Xi'      >= 1 - 11/25      = 14/25 > 1/2
    lower Lipschitz constant of Xi on |w| <= r is 14/25, so the inverse
    comparison constant is 25/14 <= 2
    sup |Xi_mu - Xi_nu| <= r * (6/5) * (1/5) W1 = (1/25) W1
    sup |f_mu - f_nu|   <= (25/14) * (1/25) W1 = (1/14) W1 <= (2/25) W1

Also checks the two sharp scalar inequalities the Lean development proves by
comparing a complex path derivative against a real one:

    |exp z - 1|      <= exp|z| - 1
    |log (1 - zeta)| <= -log(1 - |zeta|)

and confirms that the crude alternatives available directly in Mathlib
(|exp z - 1| <= 2|z|, and the modulus/argument bound on |log|) are NOT strong
enough to keep |Xi' - 1| below 1/2.
"""

import mpmath as mp

mp.mp.dps = 40

FAIL = []


def check(name, cond, detail=""):
    if cond:
        print(f"PASS  {name}  {detail}")
    else:
        FAIL.append(name)
        print(f"FAIL  {name}  {detail}")


r = mp.mpf(1) / 6
one_minus_r = 1 - r

# --- eq:absolute-radius -------------------------------------------------
logbound = -mp.log(one_minus_r)
check("|L| bound equals log(6/5)", mp.almosteq(logbound, mp.log(mp.mpf(6) / 5)),
      f"-log(1-r) = {logbound}")

dlogbound = 1 / one_minus_r
check("|L'| bound equals 6/5", mp.almosteq(dlogbound, mp.mpf(6) / 5),
      f"1/(1-r) = {dlogbound}")

term1 = r / one_minus_r                 # bound on |exp L - 1|
term2 = r / one_minus_r ** 2            # bound on |w L' exp L|
check("r/(1-r) = 1/5", mp.almosteq(term1, mp.mpf(1) / 5), f"= {term1}")
check("r/(1-r)^2 = 6/25", mp.almosteq(term2, mp.mpf(6) / 25), f"= {term2}")
C = term1 + term2
check("r/(1-r) + r/(1-r)^2 = 11/25", mp.almosteq(C, mp.mpf(11) / 25), f"= {C}")
check("11/25 < 1/2", C < mp.mpf(1) / 2, f"{C} < 0.5")

# The two constituent bounds, at the sharp form the Lean proof establishes.
check("exp(log(6/5)) - 1 = 1/5",
      mp.almosteq(mp.e ** logbound - 1, mp.mpf(1) / 5),
      f"= {mp.e ** logbound - 1}")
check("r * (6/5) * (6/5) = 6/25",
      mp.almosteq(r * dlogbound * dlogbound, mp.mpf(6) / 25),
      f"= {r * dlogbound * dlogbound}")

# --- |Xi(w) - w|: the paper's 1/12 vs the sharper 11/150 ----------------
sharp = C * r
check("(11/25) * (1/6) = 11/150", mp.almosteq(sharp, mp.mpf(11) / 150), f"= {sharp}")
check("11/150 <= 1/12 (paper's constant is not sharp)",
      sharp <= mp.mpf(1) / 12, f"{sharp} <= {mp.mpf(1)/12}")

# --- self-map of the closed disk for the contraction --------------------
check("1/12 + 1/12 <= 1/6", mp.mpf(1) / 12 + mp.mpf(1) / 12 <= r, "u-radius + drift")
check("1/12 + 11/150 <= 1/6 (sharp version)", mp.mpf(1) / 12 + sharp <= r, "")

# --- lower Lipschitz bound and eq:inverse-comparison --------------------
low = 1 - C
check("1 - 11/25 = 14/25", mp.almosteq(low, mp.mpf(14) / 25), f"= {low}")
check("Re Xi' >= 14/25 > 1/2", low > mp.mpf(1) / 2, f"{low} > 0.5")
check("inverse-comparison constant 1/(14/25) = 25/14 <= 2",
      mp.almosteq(1 / low, mp.mpf(25) / 14) and 1 / low <= 2, f"= {1/low}")

# --- eq:W1-stability ----------------------------------------------------
lip_p = r / one_minus_r
check("|w/(1-wp)| <= (1/6)/(5/6) = 1/5", mp.almosteq(lip_p, mp.mpf(1) / 5), f"= {lip_p}")
chain = r * dlogbound * (mp.mpf(1) / 5)
check("(1/6)(6/5)(1/5) = 1/25", mp.almosteq(chain, mp.mpf(1) / 25), f"= {chain}")
check("2 * (1/25) = 2/25", mp.almosteq(2 * chain, mp.mpf(2) / 25), f"= {2*chain}")
sharp_W1 = (1 / low) * chain
check("(25/14)(1/25) = 1/14", mp.almosteq(sharp_W1, mp.mpf(1) / 14), f"= {sharp_W1}")
check("1/14 <= 2/25 (paper's constant is not sharp)",
      sharp_W1 <= mp.mpf(2) / 25, f"{sharp_W1} <= {mp.mpf(2)/25}")

# --- the two sharp scalar inequalities, sampled -------------------------
worst_exp = mp.mpf(0)
worst_log = mp.mpf(0)
N = 240
for i in range(N):
    th = 2 * mp.pi * i / N
    # |exp z - 1| <= exp|z| - 1 at |z| = log(6/5)
    z = logbound * mp.exp(1j * th)
    lhs = abs(mp.e ** z - 1)
    rhs = mp.e ** abs(z) - 1
    worst_exp = max(worst_exp, lhs - rhs)
    # |log(1-zeta)| <= -log(1-|zeta|) at |zeta| = 1/6
    zeta = r * mp.exp(1j * th)
    lhs2 = abs(mp.log(1 - zeta))
    rhs2 = -mp.log(1 - abs(zeta))
    worst_log = max(worst_log, lhs2 - rhs2)
check("|exp z - 1| <= exp|z| - 1 on |z| = log(6/5)", worst_exp <= 0,
      f"max slack {worst_exp}")
check("|log(1-zeta)| <= -log(1-|zeta|) on |zeta| = 1/6", worst_log <= 0,
      f"max slack {worst_log}")

# --- the crude Mathlib-only alternatives are insufficient ---------------
crude_exp = 2 * logbound                       # Complex.norm_exp_sub_one_le
check("Mathlib's |exp z - 1| <= 2|z| is too weak: 2log(6/5) + 6/25 >= 1/2",
      crude_exp + term2 >= mp.mpf(1) / 2, f"= {crude_exp + term2}")
mvt_exp = logbound * dlogbound                 # |z| sup|exp| on the segment
check("segment-sup |exp z - 1| <= |z|e^{|z|} still clears 1/2 but is not 11/25",
      mvt_exp + term2 < mp.mpf(1) / 2 and mvt_exp > mp.mpf(1) / 5,
      f"= {mvt_exp + term2}")
crude_log = mp.sqrt(logbound ** 2 + mp.asin(r) ** 2)   # modulus/argument bound
check("modulus/argument bound on |log| is too weak for the chain",
      crude_log > logbound, f"{crude_log} > {logbound}")
crude_chain = crude_log * mp.e ** crude_log + r * dlogbound * mp.e ** crude_log
check("chain with the modulus/argument |L| bound exceeds 1/2",
      crude_chain > mp.mpf(1) / 2, f"= {crude_chain}")

# --- the exponential Lipschitz constant on the convex disk --------------
check("sup |exp z| on |z| <= log(6/5) is 6/5",
      mp.almosteq(mp.e ** logbound, mp.mpf(6) / 5), f"= {mp.e ** logbound}")

print()
if FAIL:
    raise AssertionError("failed: " + ", ".join(FAIL))
print("ALL PASS")
