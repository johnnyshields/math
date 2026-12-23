r"""Paper section 9 (Generic bi-infinite bands and two sinc edges) -- lem:edge-normal-form.

eq:beta-shift asserts  -delta'(0) = beta_{k,pm}  for delta = arg A, where the proof of
lem:edge-normal-form computes

    delta'(0) = tau g'(tau)/g(tau) - tau f'''(tau)/(3 f''(tau)).

`EdgeResidues.betaShift_eq_neg_deltaDeriv` already assembles the right-hand side; what this
script checks is the IDENTIFICATION -- that delta really is the argument of the amplitude and
that differentiating it at the edge produces exactly that expression.  Five steps:

(1) The regularized amplitude.  With T = t_+ as a function of theta (T(0) = tau,
    T'(0) = i tau, T''(0) = 2 tau a, a = tau f'''/(6 f'')), the composite
    F(theta) = f'(T(theta)) satisfies
        F(0) = 0,   F'(0) = i tau f''(tau),   F''(0) = -2 tau^2 f'''(tau)/3.
    The last uses a: F'' = f''' T'^2 + f'' T'' = -tau^2 f''' + tau^2 f'''/3.

(2) Splitting off the simple zero.  G = dslope F 0 satisfies F(z) = z G(z), and
        G(0) = F'(0),   G'(0) = F''(0)/2.
    With Phi = G/(i tau f'')  --  so that f'(t_+) = i theta tau f'' Phi(theta) --
        Phi(0) = 1,   Phi'(0) = i tau f'''(tau)/(3 f''(tau)),
    which is the paper's step (4), the coefficient tau f'''/(2f'') - a reducing to
    tau f'''/(3f'').

(3) The amplitude's logarithmic derivative.  A(theta) = W(p) g(T)/(p * tau f'' * Phi) with
    p even in theta, so p'(0) = 0 and both W and 1/p contribute nothing:
        A'(0)/A(0) = i tau g'(tau)/g(tau) - i tau f'''/(3 f'').

(4) delta = arg A.  Along real theta, arg A = Im(log A) on a branch, so
        delta'(0) = Im(A'(0)/A(0)) = tau g'(tau)/g(tau) - tau f'''/(3 f'')
    whenever the bracket is real -- which it is, the inner index set being stable under
    conjugation.  Checked NUMERICALLY on a concrete A, against mpmath's own arg.

(5) -delta'(0) = beta_{k,pm}, using tau g'/g = -k + 2 tau sum 1/(tau - t_nu).

Steps (1)-(3) and (5) are exact (sympy); step (4) is arbitrary precision (mpmath).
Every claim is an assert.
"""

import mpmath as mp
import sympy as sp

# ---------------------------------------------------------------------------
# (1) F = f' o T at the edge
# ---------------------------------------------------------------------------
th = sp.symbols('theta')
tau = sp.symbols('tau', nonzero=True)
f2, f3 = sp.symbols('f2 f3', nonzero=True)
I = sp.I

a_cub = tau * f3 / (6 * f2)                     # eq:edge-uniformizer
T = tau + I * tau * th + a_cub * tau * th ** 2  # T(0)=tau, T'(0)=i tau, T''(0)=2 tau a

# f'(t) near tau, with f'(tau) = 0:  f'(tau + s) = f2 s + f3 s^2/2 + O(s^3)
s = T - tau
Fser = sp.expand(f2 * s + f3 * s ** 2 / 2)
Fser = sp.expand(sp.series(Fser, th, 0, 3).removeO())

F0 = sp.simplify(Fser.subs(th, 0))
F1 = sp.simplify(sp.diff(Fser, th).subs(th, 0))
F2 = sp.simplify(sp.diff(Fser, th, 2).subs(th, 0))

assert F0 == 0, F0
assert sp.simplify(F1 - I * tau * f2) == 0, ("F'(0)", F1)
assert sp.simplify(F2 - (-2 * tau ** 2 * f3 / 3)) == 0, ("F''(0)", F2)

print("(1) F(0)=0, F'(0)=i tau f'', F''(0)=-2 tau^2 f'''/3  -- OK")

# ---------------------------------------------------------------------------
# (2) G = dslope F 0, Phi = G/(i tau f'')
# ---------------------------------------------------------------------------
G = sp.simplify(sp.expand(Fser / th))
G0 = sp.simplify(sp.limit(G, th, 0))
G1 = sp.simplify(sp.diff(G, th).subs(th, 0))
assert sp.simplify(G0 - F1) == 0, ("G(0)", G0, F1)
assert sp.simplify(G1 - F2 / 2) == 0, ("G'(0)", G1, F2 / 2)

Phi = sp.simplify(G / (I * tau * f2))
Phi0 = sp.simplify(sp.limit(Phi, th, 0))
Phi1 = sp.simplify(sp.diff(Phi, th).subs(th, 0))
assert sp.simplify(Phi0 - 1) == 0, ("Phi(0)", Phi0)
assert sp.simplify(Phi1 - I * tau * f3 / (3 * f2)) == 0, ("Phi'(0)", Phi1)
# the paper's own reduction, tau f'''/(2f'') - a = tau f'''/(3f'')
assert sp.simplify((tau * f3 / (2 * f2) - a_cub) - tau * f3 / (3 * f2)) == 0

print("(2) Phi(0)=1, Phi'(0)= i tau f'''/(3 f'')  -- OK")

# ---------------------------------------------------------------------------
# (3) the amplitude's logarithmic derivative
# ---------------------------------------------------------------------------
w0, w1, q0, q2 = sp.symbols('w0 w1 q0 q2', nonzero=True)
gt, gp = sp.symbols('gtau gptau', nonzero=True)     # g(tau), g'(tau)

pfun = q0 + q2 * th ** 2                            # p even in theta
Wf = lambda x: w0 + w1 * (x - q0)                   # W about p(0)
gf = lambda t: gt + gp * (t - tau)                  # g about tau

Aamp = sp.simplify(Wf(pfun) * gf(T) / (pfun * tau * f2 * Phi))
A0 = sp.simplify(sp.limit(Aamp, th, 0))
A1 = sp.simplify(sp.limit(sp.diff(Aamp, th), th, 0))
logd = sp.simplify(A1 / A0)
want = sp.simplify(I * (tau * gp / gt - tau * f3 / (3 * f2)))
assert sp.simplify(logd - want) == 0, ("logDeriv A", logd, want)
# p is even, so it contributes nothing
assert sp.diff(pfun, th).subs(th, 0) == 0

print("(3) A'(0)/A(0) = i(tau g'/g - tau f'''/(3f''))  -- OK")

# ---------------------------------------------------------------------------
# (4) delta = arg A, numerically, on a concrete amplitude
# ---------------------------------------------------------------------------
mp.mp.dps = 40

CASES = [
    # (tau, f2, f3, gtau, gptau, w0, w1, q0, q2)
    ("1.3", "-0.7", "2.1", "0.9", "-1.4", "1.7", "0.3", "0.42", "-0.6"),
    ("-0.8", "1.1", "-3.3", "2.2", "0.75", "0.6", "-1.1", "0.31", "0.9"),
    ("2.5", "0.4", "0.9", "1.05", "2.6", "1.2", "0.0", "0.55", "0.0"),
]

for row in CASES:
    tv, f2v, f3v, gtv, gpv, w0v, w1v, q0v, q2v = (mp.mpf(x) for x in row)
    av = tv * f3v / (6 * f2v)

    def Tn(x, tv=tv, av=av):
        return tv + mp.mpc(0, 1) * tv * x + av * tv * x ** 2

    def Phin(x, tv=tv, f2v=f2v, f3v=f3v, av=av):
        # s = tau x (i + a x), so F/x = f2 tau (i + a x) + f3 tau^2 x (i + a x)^2/2
        # is a polynomial: no removable singularity to step across when differentiating.
        j = mp.mpc(0, 1)
        base = j + av * x
        FoverX = f2v * tv * base + f3v * tv ** 2 * x * base ** 2 / 2
        return FoverX / (j * tv * f2v)

    def An(x, **kw):
        p = q0v + q2v * x ** 2
        W = w0v + w1v * (p - q0v)
        g = gtv + gpv * (Tn(x) - tv)
        return W * g / (p * tv * f2v * Phin(x))

    # the bracket is real here, so delta'(0) must be the real expression
    bracket = tv * gpv / gtv - tv * f3v / (3 * f2v)
    logd_n = mp.diff(An, 0) / An(0)
    assert abs(logd_n - mp.mpc(0, 1) * bracket) < mp.mpf(10) ** (-22), \
        ("logDeriv A numeric", logd_n, bracket)

    # delta = arg A on a BRANCH, differentiated directly.  The principal `mp.arg` will not
    # do: A(0) is a negative real in the first case, so mp.arg sits exactly on its cut and
    # the difference quotient jumps by 2pi.  The paper's delta is a continuous branch, which
    # is Im of log(A/A(0)) plus a constant -- the constant is the "log(i theta) contributes
    # only a constant to arg A" of the proof, and it drops on differentiation.
    delta = lambda x: mp.im(mp.log(An(mp.mpf(x)) / An(0)))
    dprime = mp.diff(delta, 0)
    assert abs(dprime - bracket) < mp.mpf(10) ** (-18), ("delta'(0)", dprime, bracket)
    # and it is Im of the logarithmic derivative
    assert abs(dprime - (logd_n).imag) < mp.mpf(10) ** (-18)
    # the branch does agree with the principal argument modulo 2pi near 0
    for x0 in [mp.mpf("0.01"), mp.mpf("-0.013")]:
        diff = delta(x0) + mp.arg(An(0)) - mp.arg(An(x0))
        assert abs(diff / (2 * mp.pi) - mp.nint(diff / (2 * mp.pi))) < mp.mpf(10) ** (-25)

print("(4) delta'(0) = Im(A'(0)/A(0)) = tau g'/g - tau f'''/(3f'')  -- OK")

# ---------------------------------------------------------------------------
# (5) -delta'(0) = beta_{k,pm}
# ---------------------------------------------------------------------------
for k, ts, tv in [(3, ["0.2", "-0.5"], "1.3"),
                  (5, ["0.1", "0.9", "-2.0", "0.33"], "-0.7"),
                  (1, [], "2.5")]:
    tvv = mp.mpf(tv)
    tsv = [mp.mpf(x) for x in ts]

    def gfun(w, k=k, tsv=tsv):
        out = mp.mpf(1)
        for t0 in tsv:
            out *= (w - t0) ** 2
        return out / w ** k

    log_g = tvv * mp.diff(gfun, tvv) / gfun(tvv)
    assert abs(log_g - (-mp.mpf(k) + 2 * tvv * sum((tvv - t0) ** -1 for t0 in tsv))) \
        < mp.mpf(10) ** (-15)

    f2v, f3v = mp.mpf("0.83"), mp.mpf("-1.9")
    delta_prime = log_g - tvv * f3v / (3 * f2v)
    beta = (mp.mpf(k) + tvv * f3v / (3 * f2v)
            - 2 * tvv * sum((tvv - t0) ** -1 for t0 in tsv))
    assert abs(-delta_prime - beta) < mp.mpf(10) ** (-20), (k, -delta_prime, beta)

print("(5) -delta'(0) = beta_{k,pm}  -- OK")
print("ALL PASS")
