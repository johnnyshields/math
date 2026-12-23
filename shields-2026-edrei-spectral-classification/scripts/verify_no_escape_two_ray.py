r"""Paper \S7, `lem:no-escape`, the \(\gamma>0\) case: a two-ray argument replacing the indicator.

The printed proof supposes \(A+qC=Pe^{ct}\) and then computes the Phragmén--Lindelöf indicator
of \(A+qC\) as \(\max(0,-\gamma\cos\theta)\), deriving the equality from subadditivity applied
twice and continuity at \(\theta=\pm\pi/2\).  `scripts/verify_no_escape_indicator.py` records
the referee exposure: the indicator of a *sum* is not the maximum of the summands' indicators
without an argument, and supplying it needs two theorems the paper does not state.

None of it is necessary.  Evaluate the supposed factorization on the two real rays and multiply:

    F(r) F(-r) = P(r) e^{cr+c0} * P(-r) e^{-cr+c0} = P(r) P(-r) e^{2 c0},

so **the exponential cancels identically, whatever `c` is**, and the left side would have to be a
polynomial in `r`.  But with \(A(t)=e^{-\gamma t}\prod(1-\alpha_i t)\) and
\(C(t)=\prod(1+\beta_j t)\):

    F(r)  = A(r) + qC(r)   ~ q * C(r)          (A(r) decays like e^{-gamma r})
    F(-r) = A(-r) + qC(-r) ~ A(-r) ~ e^{gamma r} * poly

so |F(r)F(-r)| grows like e^{gamma r} times a polynomial, and no polynomial matches that.
Contradiction, with no indicator, no subadditivity, and no continuity at the exceptional
directions.

Checked here in exact-ish high precision:
  (1) the product F(r)F(-r) outgrows every polynomial -- the ratio to r^N keeps increasing for
      N far above any plausible deg P(r)P(-r);
  (2) the cancellation is exact: for a genuine P e^{ct+c0}, F(r)F(-r)/r^N settles, so the test
      in (1) separates the two cases rather than firing on everything;
  (3) gamma > 0 is load-bearing: at gamma = 0 the growth is polynomial and the argument must
      (correctly) fail, which is why the paper treats gamma = 0 by Taylor coefficients instead.
"""
import mpmath as mp

mp.mp.dps = 40


def make_F(gamma, alphas, betas, q):
    """F = A + qC with A(t) = e^{-gamma t} prod(1-alpha_i t), C(t) = prod(1+beta_j t)."""
    def A(t):
        v = mp.e ** (-gamma * t)
        for a in alphas:
            v *= (1 - a * t)
        return v

    def C(t):
        v = mp.mpf(1)
        for b in betas:
            v *= (1 + b * t)
        return v
    return (lambda t: A(t) + q * C(t)), A, C


CASES = [
    (mp.mpf('1.0'), [mp.mpf('0.5'), mp.mpf('2')], [mp.mpf('0.25')], mp.mpf('1')),
    (mp.mpf('0.3'), [mp.mpf('1')], [mp.mpf('0.5'), mp.mpf('3')], mp.mpf('-2')),
    (mp.mpf('2.5'), [], [mp.mpf('1')], mp.mpf('1')),
    (mp.mpf('0.7'), [mp.mpf('0.2'), mp.mpf('0.9'), mp.mpf('4')], [], mp.mpf('3')),
]

RS = [mp.mpf(r) for r in (200, 400, 800, 1600)]

print("(1) gamma > 0: log|F(r)F(-r)| grows LINEARLY in r, with slope gamma")
print("    (a polynomial of degree N would give log ~ N log r, so slope -> 0)")
print("%-30s %s" % ("(gamma; a, b; q)", "log|F(r)F(-r)| / r  at r = 200, 400, 800, 1600"))
print("-" * 92)
for gamma, alphas, betas, q in CASES:
    F, A, C = make_F(gamma, alphas, betas, q)
    slopes = [mp.log(abs(F(r) * F(-r))) / r for r in RS]
    print("%-30s %s" % ("(%s; %d,%d; %s)" % (mp.nstr(gamma, 3), len(alphas), len(betas),
                                             mp.nstr(q, 3)),
                        "  ".join(mp.nstr(x, 6) for x in slopes)))
    assert abs(slopes[-1] - gamma) < mp.mpf('0.02'), ("slope not gamma", gamma, slopes[-1])
    assert all(abs(slopes[i+1] - gamma) < abs(slopes[i] - gamma) + mp.mpf('1e-9')
               for i in range(len(slopes) - 1)), ("slope not converging", gamma, slopes)
print("    every case converges to its own gamma: the product is of exponential type gamma.")

print("\n(2) the test separates: for a genuine P(r)P(-r)e^{2c0} the slope goes to ZERO")
P = lambda r: (r ** 3 - 2 * r + 5)
c, c0 = mp.mpf('1.7'), mp.mpf('0.4')
G = lambda t: P(t) * mp.e ** (c * t + c0)
gslopes = [mp.log(abs(G(r) * G(-r))) / r for r in RS]
print("    %s" % "  ".join(mp.nstr(x, 6) for x in gslopes))
assert all(gslopes[i+1] < gslopes[i] for i in range(len(gslopes) - 1))
# the sharp form: slope ~ (deg P(r)P(-r)) * log r / r, i.e. slope * r / log r -> 6
# slope * r = log|P(r)P(-r)| + 2 c0 exactly, so subtracting the known constant isolates the degree
degest = [(g * r - 2 * c0) / mp.log(r) for g, r in zip(gslopes, RS)]
print("    (slope*r - 2c0)/log r = %s  -> 6 = deg P(r)P(-r)"
      % "  ".join(mp.nstr(x, 8) for x in degest))
assert abs(degest[-1] - 6) < mp.mpf('1e-5'), degest[-1]
print("    -> 0, because the exponential cancels in the product.  So no P e^{ct+c0} can")
print("    reproduce a product of exponential type gamma > 0.  That is the contradiction.")

print("\n(3) gamma = 0: the slope is 0 too, so this argument correctly does NOT apply")
F0, _, _ = make_F(mp.mpf(0), [mp.mpf('0.5'), mp.mpf('2')], [mp.mpf('0.25')], mp.mpf('1'))
s0 = [mp.log(abs(F0(r) * F0(-r))) / r for r in RS]
print("    %s" % "  ".join(mp.nstr(x, 6) for x in s0))
assert all(s0[i+1] < s0[i] for i in range(len(s0) - 1))
d0 = [g * r / mp.log(r) for g, r in zip(s0, RS)]
print("    slope * r / log r = %s  (a polynomial rate, -> deg)"
      % "  ".join(mp.nstr(x, 5) for x in d0))
assert d0[-1] < 8, d0[-1]
print("    so gamma > 0 is load-bearing, and the paper's separate Taylor-coefficient")
print("    treatment of gamma = 0 is still needed.")

print("\nALL PASS")
