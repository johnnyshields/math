r"""Paper section 7 (Meromorphic exterior asymptotics) -- lem:no-escape, gamma > 0.

The printed proof rules out A + qC = P e^{ct} by asserting

    "If gamma > 0 the indicator of A+qC is exactly max(0, -gamma cos theta)"

The referee objects that the indicator of a SUM is not the maximum of the
indicators of its summands without an argument (equality can fail on exceptional
directions, and here the two indicators agree at theta = +- pi/2).  The claim is
in fact true -- indicators of order-one finite-type functions are
trigonometrically convex, hence continuous, so equality off theta = +- pi/2
propagates to those two directions -- but that is two unstated theorems.

This script checks a replacement that needs neither: evaluate on the two real
rays only.  With f = A/C, A(t) = e^{-gamma t} P_A(t), P_A = prod(1 - alpha_i t),
C = prod(1 + beta_j t), both P_A and C of genus zero with summable reciprocal
zeros, so log|P_A(\pm r)| = o(r) and log|C(\pm r)| = o(r):

    r -> +oo :  |A(r)| <= e^{-gamma r} e^{o(r)} -> 0  and  |q C(r)| >= |q|,
                so  log|A+qC|(r)/r -> 0 ;
    r -> +oo :  |A(-r)| >= e^{gamma r}  and  |q C(-r)| = e^{o(r)},
                so  log|A+qC|(-r)/r -> gamma > 0 .

If A + qC = P e^{ct} then those two limits are Re c and -Re c, forcing
Re c = 0 = -gamma, a contradiction.  No indicator, no extra citation, and it
applies verbatim to gamma > 0; the gamma = 0 branch still needs the printed
coefficient comparison, where the two limits are both 0.

Test symbols use finitely many alpha_i, beta_j -- enough to exhibit the two
limits, since the o(r) bound only improves as more summable factors are added.
Arbitrary precision (mpmath).
"""

import mpmath as mp

mp.mp.dps = 40


def make(gamma, alphas, betas):
    gamma = mp.mpf(gamma)
    alphas = [mp.mpf(a) for a in alphas]
    betas = [mp.mpf(b) for b in betas]

    def PA(t):
        out = mp.mpf(1)
        for a in alphas:
            out *= 1 - a * t
        return out

    def C(t):
        out = mp.mpf(1)
        for b in betas:
            out *= 1 + b * t
        return out

    def A(t):
        return mp.exp(-gamma * t) * PA(t)

    return gamma, PA, C, A


def main():
    cases = [
        ("gamma=0.7, a=b=3", mp.mpf("0.7"), [1, mp.mpf("0.5"), mp.mpf("0.25")],
         [mp.mpf("0.9"), mp.mpf("0.3"), mp.mpf("0.1")]),
        ("gamma=2.0, a=b=4", mp.mpf(2), [2, 1, mp.mpf("0.5"), mp.mpf("0.2")],
         [mp.mpf("1.5"), mp.mpf("0.7"), mp.mpf("0.4"), mp.mpf("0.05")]),
        ("gamma=0 (control)", mp.mpf(0), [1, mp.mpf("0.5")], [mp.mpf("0.8")]),
    ]
    qs = [mp.mpf(1), mp.mpf(-3), mp.mpc(2, 1)]

    for name, gamma, alphas, betas in cases:
        gamma, PA, C, A = make(gamma, alphas, betas)
        print("=" * 72)
        print(name)
        print("=" * 72)
        for q in qs:
            print("  q = %s" % mp.nstr(q, 8))
            print("        r      log|A+qC|( r)/r    log|A+qC|(-r)/r")
            plus, minus = [], []
            for e in (3, 4, 5, 6, 7):
                r = mp.mpf(10) ** e
                gp = mp.log(abs(A(r) + q * C(r))) / r
                gm = mp.log(abs(A(-r) + q * C(-r))) / r
                plus.append(gp)
                minus.append(gm)
                print("     1e%d   %s   %s"
                      % (e, mp.nstr(gp, 12), mp.nstr(gm, 12)))
            # positive ray -> 0
            assert abs(plus[-1]) < mp.mpf("1e-5"), ("positive ray limit", plus)
            # negative ray -> gamma
            assert abs(minus[-1] - gamma) < mp.mpf("1e-5"), \
                ("negative ray limit", minus, gamma)
            print("     [ok] positive ray -> 0 (|%s| < 1e-5), negative ray -> %s"
                  % (mp.nstr(plus[-1], 4), mp.nstr(gamma, 8)))
            if gamma > 0:
                print("     [ok] the two limits differ, so A+qC = P e^{ct} would need")
                print("          Re c = 0 and -Re c = %s simultaneously: impossible"
                      % mp.nstr(gamma, 8))
            else:
                print("     [note] at gamma = 0 both limits are 0, so this route gives")
                print("            nothing and the printed coefficient comparison is")
                print("            still required -- exactly the paper's own split")
        print()

    print("=" * 72)
    print("VERDICT: the gamma>0 branch of lem:no-escape can be closed by growth on")
    print("  the two real rays alone.  The printed indicator sentence, which the")
    print("  referee flags as unjustified, is then not needed at all; the gamma=0")
    print("  branch is untouched.")
    print("=" * 72)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
