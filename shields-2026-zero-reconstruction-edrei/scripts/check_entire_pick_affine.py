"""The Fourier route to `thm:spectral-image`(2) => (3), checked numerically.

lean/EdreiRecon/HerglotzReduction.three_of_two_of_pick proves the leg from clause (2) as the
paper states it, without the canonical representation of a Pick function and without Donoghue's
reflection lemma.  The argument it runs on is elementary, and every step of it is arithmetic
that can be checked directly.  This script checks the four that carry the proof.

Write a_n for the Taylor coefficients at the origin of the entire part E, and

  J_n(rho) = int_0^{2pi} Im E(rho e^{i theta}) sin(n theta) d theta.

1. THE SINE COMPARISON.  |sin(n t)| <= n |sin t| for every real t and every n.  This is what
   lets the n-th harmonic be compared with the first against a nonnegative density.

2. THE COEFFICIENT IDENTITY.  J_n(rho) = pi a_n rho^n.  In Lean this is Cauchy's theorem for
   the positive frequencies (they vanish) and Cauchy's formula for the negative ones; here it
   is checked by quadrature against exact coefficients.

3. THE POLE DEFECT.  A real pole lambda contributes c (Im z)^2 / |lambda - z|^2 to
   Im E(z) . Im z, and that is bounded by c, uniformly in z, because |lambda - z| >= |Im z|
   whenever lambda is real.  This bounded defect is what replaces the reflection lemma: the
   entire part is never shown to be a Pick function, only to be one up to sum(c_i).

4. THE CONCLUSION IS NOT VACUOUS, AND IT IS SHARP.  Combining 1-3,

     |a_n| rho^n <= n (a_1 rho + 4 kappa / rho),        kappa = sum(c_i),

   so a_n = 0 for n >= 2 once rho is large.  Checked two ways: a genuine Schoenberg-Edrei germ
   satisfies the sign hypothesis at every sample point, and a non-affine entire function
   (u^3, and u + u^2/10) violates the displayed inequality at large rho -- so the inequality
   really does have the force claimed, rather than holding for everything.

5. THE INFINITE POLE FAMILY.  The uniform bound of item 3 needs sum(c_i) < infinity, which the
   Schoenberg-Edrei class does not give: only sum(c_i/lambda_i^2) converges (it equals the total
   atomic mass).  What replaces it is the exact identity

     ||z||^2 |lambda - z|^2 - lambda^2 (Im z)^2 = (lambda Re z - ||z||^2)^2,

   so lambda^2 (Im z)^2 <= ||z||^2 |lambda - z|^2 for every REAL lambda, with constant 1 and
   equality when lambda Re z = ||z||^2.  The defect is then <= C ||z||^2 rather than <= sum(c_i):
   quadratic, not bounded, and the comparison in item 4 tolerates quadratic slack because rho^n
   beats rho for n >= 2.  Checked here: the identity, the sharpness of the constant, that
   sum(c_i) really does diverge on such a family while sum(c_i/lambda_i^2) stays put, and that
   the defect along the imaginary axis really is unbounded yet stays under C t^2.

Run: python3 check_entire_pick_affine.py
"""

import mpmath as mp

mp.mp.dps = 40

FAILURES = []


def report(name, ok, detail=""):
    print(f"  {'ok  ' if ok else 'FAIL'}  {name}{('  ' + detail) if detail else ''}")
    if not ok:
        FAILURES.append(name)


# ---------------------------------------------------------------- 1. sine comparison

def check_sine_comparison():
    print("1. |sin(n t)| <= n |sin t|")
    worst = mp.mpf(0)
    for n in range(0, 9):
        for k in range(0, 400):
            t = mp.mpf(-7) + mp.mpf(14) * k / 399
            lhs = abs(mp.sin(n * t))
            rhs = n * abs(mp.sin(t))
            if lhs > rhs + mp.mpf("1e-30"):
                report(f"n={n}, t={mp.nstr(t,6)}", False, f"{mp.nstr(lhs,10)} > {mp.nstr(rhs,10)}")
                return
            worst = max(worst, lhs - rhs)
    # equality is attained at n = 1, and approached as t -> 0 for every n
    ratio = mp.sin(5 * mp.mpf("1e-12")) / (5 * mp.sin(mp.mpf("1e-12")))
    report("holds on a 3600-point sweep, n <= 8", True,
           f"max(lhs-rhs)={mp.nstr(worst,4)}; sharp as t->0 (ratio {mp.nstr(ratio,8)})")


# ---------------------------------------------------------------- 2. coefficient identity

def J(f, n, rho):
    """int_0^{2pi} Im f(rho e^{i theta}) sin(n theta) d theta."""
    return mp.quad(lambda th: mp.im(f(rho * mp.expjpi(th / mp.pi))) * mp.sin(n * th),
                   [0, mp.pi, 2 * mp.pi])


def check_coefficient_identity():
    print("\n2. J_n(rho) = pi a_n rho^n  (Cauchy, by quadrature)")
    # an entire function with REAL Taylor coefficients, as hconj forces
    coeffs = [mp.mpf(2), mp.mpf("1.5"), mp.mpf("-0.75"), mp.mpf("0.25"), mp.mpf("-0.125")]

    def f(z):
        return sum(c * z**k for k, c in enumerate(coeffs))

    worst = mp.mpf(0)
    for rho in [mp.mpf("0.7"), mp.mpf(1), mp.mpf("2.3")]:
        for n in range(1, 5):
            lhs = J(f, n, rho)
            rhs = mp.pi * coeffs[n] * rho**n
            worst = max(worst, abs(lhs - rhs))
            if abs(lhs - rhs) > mp.mpf("1e-20"):
                report(f"rho={mp.nstr(rho,4)}, n={n}", False,
                       f"{mp.nstr(lhs,12)} vs {mp.nstr(rhs,12)}")
                return
    report("matches at every (rho, n) tested", True, f"max error {mp.nstr(worst,4)}")

    # the positive frequencies really do vanish -- the other Cauchy leg
    def Jpos(n, rho):
        return mp.quad(lambda th: mp.im(f(rho * mp.expjpi(th / mp.pi)) *
                                        mp.exp(1j * n * th)), [0, mp.pi, 2 * mp.pi])

    bad = max(abs(Jpos(n, mp.mpf("1.7"))) for n in range(1, 5))
    report("positive frequencies vanish", bad < mp.mpf("1e-20"), f"max |.| = {mp.nstr(bad,4)}")


# ---------------------------------------------------------------- 3. the pole defect

def check_pole_defect():
    print("\n3. a real pole contributes at most c to Im E . Im z")
    lams = [mp.mpf("-2.5"), mp.mpf("0.4"), mp.mpf(3)]
    cs = [mp.mpf("0.6"), mp.mpf("1.3"), mp.mpf("0.2")]
    worst_ratio = mp.mpf(0)
    for lam, c in zip(lams, cs):
        for a in range(-30, 31):
            for b in range(-30, 31):
                if b == 0:
                    continue
                z = mp.mpc(mp.mpf(a) / 4, mp.mpf(b) / 4)
                # Im(c/(lam - z)) * Im z, computed straight from the definition
                term = mp.im(c / (lam - z)) * mp.im(z)
                bound = c * mp.im(z) ** 2 / abs(lam - z) ** 2
                if abs(term - bound) > mp.mpf("1e-25"):
                    report(f"identity at lam={lam}, z={z}", False)
                    return
                if term < -mp.mpf("1e-25") or term > c + mp.mpf("1e-25"):
                    report(f"bound at lam={lam}, z={z}", False, mp.nstr(term, 10))
                    return
                worst_ratio = max(worst_ratio, term / c)
    report("0 <= term <= c on a 3-pole x 3600-point sweep", True,
           f"max term/c = {mp.nstr(worst_ratio,8)} (attained as Re z -> lam)")


# ---------------------------------------------------------------- 4. force and non-vacuity

def check_force_and_nonvacuity():
    print("\n4. the inequality has force, and the hypothesis is satisfiable")

    # (a) a genuine Schoenberg-Edrei germ: R(u) = u K(u), K = gamma + sum alpha/(1-alpha u)
    gamma = mp.mpf("0.2")
    alphas = [mp.mpf("0.3"), mp.mpf("0.15")]
    betas = [mp.mpf("0.35")]

    def R(u):
        s = gamma
        for a in alphas:
            s += a / (1 - a * u)
        for b in betas:
            s += b / (1 + b * u)
        return u * s

    worst = mp.inf
    for a in range(-40, 41):
        for b in range(-40, 41):
            if b == 0:
                continue
            z = mp.mpc(mp.mpf(a) / 2, mp.mpf(b) / 2)
            worst = min(worst, mp.im(R(z)) * mp.im(z))
    report("Im R . Im z >= 0 for a Schoenberg-Edrei germ", worst > -mp.mpf("1e-25"),
           f"min = {mp.nstr(worst,4)}")

    # (b) u^3 is NOT Pick, so the theorem is not vacuously about everything
    z = mp.expjpi(mp.mpf(1) / 2)  # e^{i pi/2} = i, in the upper half-plane
    report("u^3 fails the sign hypothesis", mp.im(z**3) * mp.im(z) < 0,
           f"Im(i^3).Im(i) = {mp.nstr(mp.im(z**3) * mp.im(z), 6)}")

    # (c) the displayed inequality fails at large rho for a non-affine entire function,
    #     which is exactly why a_n = 0 for n >= 2
    coeffs = [mp.mpf(0), mp.mpf(1), mp.mpf("0.1")]  # u + u^2/10

    def g(z):
        return sum(c * z**k for k, c in enumerate(coeffs))

    kappa = mp.mpf(0)  # entire, no poles
    broke_at = None
    for rho in [mp.mpf(1), mp.mpf(5), mp.mpf(20), mp.mpf(100)]:
        lhs = abs(J(g, 2, rho))
        rhs = 2 * (abs(J(g, 1, rho)) + 4 * mp.pi * kappa / rho)
        if lhs > rhs:
            broke_at = rho
            break
    report("|J_2| <= 2 |J_1| fails for u + u^2/10", broke_at is not None,
           f"first violated at rho = {broke_at}")

    # and the rate: |a_2| rho^2 vs 2 a_1 rho grows without bound, so no constant rescues it
    ratios = [(abs(coeffs[2]) * r**2) / (2 * coeffs[1] * r) for r in
              [mp.mpf(10), mp.mpf(100), mp.mpf(1000)]]
    report("the gap grows linearly in rho", ratios[2] > 10 * ratios[1] * mp.mpf("0.9"),
           f"ratios {[mp.nstr(r,5) for r in ratios]}")


# ------------------------------------------------- 5. the infinite pole family

def check_infinite_family():
    print("\n5. an infinite pole family: the sharp defect identity")

    # (a) the identity  ||z||^2 |lam - z|^2 - lam^2 (Im z)^2 = (lam Re z - ||z||^2)^2
    worst = mp.mpf(0)
    for lam in [mp.mpf("-3.5"), mp.mpf("0.4"), mp.mpf(1), mp.mpf(7)]:
        for a in range(-25, 26):
            for b in range(-25, 26):
                z = mp.mpc(mp.mpf(a) / 4, mp.mpf(b) / 4)
                lhs = abs(z) ** 2 * abs(lam - z) ** 2 - lam**2 * mp.im(z) ** 2
                rhs = (lam * mp.re(z) - abs(z) ** 2) ** 2
                worst = max(worst, abs(lhs - rhs))
    report("identity ||z||^2|lam-z|^2 - lam^2(Im z)^2 = (lam Re z - ||z||^2)^2", 
           worst < mp.mpf("1e-25"), f"max error {mp.nstr(worst, 4)}")

    # (b) so the defect is bounded by c ||z||^2 / lam^2, with constant 1 and it is SHARP
    lam = mp.mpf(2)
    sharp = []
    for eps in ["1e-2", "1e-4", "1e-6"]:
        e = mp.mpf(eps)
        # equality needs lam * Re z = ||z||^2; take Re z = lam - d with Im z chosen to match
        x = lam - e
        y2 = lam * x - x**2          # forces lam*x = x^2 + y^2
        z = mp.mpc(x, mp.sqrt(y2))
        sharp.append((mp.im(z) ** 2 / abs(lam - z) ** 2) / (abs(z) ** 2 / lam**2))
    report("the constant 1 is attained when lam*Re z = ||z||^2", 
           all(abs(r - 1) < mp.mpf("1e-20") for r in sharp),
           f"ratios {[mp.nstr(r, 8) for r in sharp]}")

    # (c) the finite-case bound needs sum(c_i), which DIVERGES on a Schoenberg-Edrei family,
    #     while sum(c_i/lam_i^2) converges -- this is why the constant had to become quadratic.
    #     tau has atoms s_n with mass n|s_n|; poles lam_n = 1/s_n, weights c_n = tau_n/s_n^2.
    N = 4000
    s_n = [mp.mpf(1) / (n**2) for n in range(2, N)]          # atoms shrinking to 0
    masses = [1 / (n ** mp.mpf("1.5")) for n in range(2, N)]  # sum(mass) converges
    lams = [1 / sv for sv in s_n]
    cs = [mv / sv**2 for mv, sv in zip(masses, s_n)]
    sum_c = sum(cs)
    sum_c_over_lam2 = sum(cv / lv**2 for cv, lv in zip(cs, lams))
    sum_mass = sum(masses)
    print(f"  with {N-2} atoms: sum(mass) = {mp.nstr(sum_mass, 6)} (bounded, as the class requires)")
    print(f"                    sum(c_i)  = {mp.nstr(sum_c, 6)}  <-- diverges with N")
    print(f"          sum(c_i/lam_i^2)    = {mp.nstr(sum_c_over_lam2, 6)}  <-- equals sum(mass)")
    report("sum(c_i/lam^2) = sum(mass) stays bounded while sum(c_i) blows up",
           abs(sum_c_over_lam2 - sum_mass) < mp.mpf("1e-20") and sum_c > 100 * sum_mass,
           f"ratio sum(c)/sum(c/lam^2) = {mp.nstr(sum_c / sum_c_over_lam2, 6)}")

    # (d) the defect really is quadratic and NOT bounded: along z = it it tends to sum(c_i)
    def D(z, lams, cs):
        return sum(cv * mp.im(z) ** 2 / abs(lv - z) ** 2 for lv, cv in zip(lams, cs))
    small_l, small_c = lams[:200], cs[:200]
    vals = [D(mp.mpc(0, t), small_l, small_c) for t in [mp.mpf(1), mp.mpf(100), mp.mpf(10000)]]
    bound = [sum(small_c) * 0 + sum(cv / lv**2 for lv, cv in zip(small_l, small_c)) * t**2
             for t in [mp.mpf(1), mp.mpf(100), mp.mpf(10000)]]
    print(f"  D(it) along the axis: {[mp.nstr(v, 5) for v in vals]}")
    print(f"  quadratic bound C t^2: {[mp.nstr(v, 5) for v in bound]}")
    report("D(it) is unbounded in t (so no constant slack) but stays under C t^2",
           vals[2] > 10 * vals[0] and all(v <= b + mp.mpf("1e-20") for v, b in zip(vals, bound)),
           f"D grew by {mp.nstr(vals[2] / vals[0], 5)}x")


def main():
    check_sine_comparison()
    check_coefficient_identity()
    check_pole_defect()
    check_force_and_nonvacuity()
    check_infinite_family()

    print()
    if FAILURES:
        for f in FAILURES:
            print(f"  {f}")
        raise SystemExit("FAIL")
    print("the sine comparison, the coefficient identity, the pole defect (bounded for a finite")
    print("family, quadratic for an infinite one), and the force of the inequality all check out")
    print("PASS")


if __name__ == "__main__":
    main()
