"""Paper section 11 (Bessel and neutral models).  The displayed a=1 Bessel table.

The paper displays, for the 0F1 model at a=1 and r=1,2,3:

    p_{1,r}      0.712881   0.800189   0.835795
    C_{1,r}      3.70743    20.4155    45.9321
    beta_{1,r}   0.333333  -2.41614   -6.45861

from
    phi_a(t) = 0F1(;a;-t),        tau_hat_{a,r} = j_{a,2r-1}^2 / 4,
    m_{a,r}  = phi_a(tau_hat),    p_{a,r} = 1/(1 - m_{a,r}),
    C_{a,r}  = (pi^2/2) p^2 (-m) tau_hat,
    beta_{a,r} = 2r-1 - (a+1)/3 + 2 tau_hat * sum_{l=1}^{2r-2} 1/(eta_l - tau_hat),

the eta_l being the solutions of phi_a(t) = m_{a,r} of modulus below tau_hat_{a,r},
counted with multiplicity.  Those inner poles are the only part needing
root-finding, so the table's digits rest on it: they are located here by bracketing
sign changes of phi_1(t) - m_{1,r} on (0, tau_hat) and polishing with mpmath's
solver at 40 digits.

Every displayed digit is asserted against the recomputation.

The same table is asserted a SECOND, independent way inside
verify_bessel_neutral.py (search for `table = {`), and the duplication is
deliberate: the two agree on the values while differing in route.  Here
    C   = (pi^2/2) p^2 (-m) tau_hat        and the shift is the closed -(a+1)/3;
there
    C   = pi^2 kappa p^2 tau_hat^2,  kappa = f''(tau_hat)/2 taken by mp.diff,
and the shift is the differentiated-ODE form tau_hat f'''/(3 f''), with the
tolerance set to half a unit in the last printed place.  A defect in either
route's constants therefore fails only one of the two scripts.
"""

import mpmath as mp

mp.mp.dps = 40

TABLE = {  # r -> (p, C, beta) as printed
    1: ("0.712881", "3.70743", "0.333333"),
    2: ("0.800189", "20.4155", "-2.41614"),
    3: ("0.835795", "45.9321", "-6.45861"),
}
A = mp.mpf(1)


def phi(t):
    return mp.hyp0f1(A, -t)


def tau_hat(r):
    return mp.besseljzero(A, 2 * r - 1) ** 2 / 4


def inner_poles(r):
    """Solutions of phi(t) = m_{1,r} with 0 < t < tau_hat, with multiplicity."""
    th, m = tau_hat(r), phi(tau_hat(r))
    g = lambda t: phi(t) - m
    roots, N = [], 4000
    lo = th / N
    prev_t, prev_v = lo, g(lo)
    for i in range(2, N):
        t = th * i / N
        v = g(t)
        if prev_v == 0:
            roots.append(prev_t)
        elif prev_v * v < 0:
            roots.append(mp.findroot(g, (prev_t, t), solver="bisect",
                                     tol=mp.mpf("1e-50")))
        prev_t, prev_v = t, v
    return roots


if __name__ == "__main__":
    for r, (ps, Cs, bs) in TABLE.items():
        th = tau_hat(r)
        m = phi(th)
        p = 1 / (1 - m)
        C = mp.pi**2 / 2 * p**2 * (-m) * th
        eta = inner_poles(r)
        assert len(eta) == 2 * r - 2, (r, "expected %d inner poles, got %d"
                                       % (2 * r - 2, len(eta)))
        beta = (2 * r - 1) - (A + 1) / 3 + 2 * th * mp.fsum(
            1 / (e - th) for e in eta)
        print("r=%d  tau_hat=%s  #eta=%d" % (r, mp.nstr(th, 12), len(eta)))
        for name, got, want in (("p", p, ps), ("C", C, Cs), ("beta", beta, bs)):
            w = mp.mpf(want)
            # agreement to the number of digits printed
            digits = len(want.lstrip("-0.").replace(".", ""))
            tol = abs(w) * mp.mpf(10) ** (-(digits - 1)) + mp.mpf("1e-30")
            print("   %-5s computed %s   printed %s" % (
                name, mp.nstr(got, digits + 3), want))
            assert abs(got - w) <= tol, (r, name, mp.nstr(got, 15), want)
    print("\nALL PASS: every displayed a=1 digit reproduced at 40-digit working precision")
