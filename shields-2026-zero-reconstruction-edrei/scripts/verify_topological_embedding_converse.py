"""The converse leg of the topological embedding: uniform germ closeness bounds the moments.

Paper section: §4.4 (`subsec:scalar-topology`), `cor:topological-embedding`, the
implication (3) => (1).  Supporting displays: \\eqref{eq:absolute-radius},
\\eqref{eq:Xi-mu}, \\eqref{eq:inverse-comparison}, \\eqref{eq:reconstruct-symbol}.

The paper reaches (1) from (3) through the parameter measure.  The chain checked
here goes straight from the germ to the exponent, which is the route the Lean
module `EdreiRecon.Embedding` proves, and every constant in it is asserted:

    S   := sup_{|u| <= r0} |f_mu(u) - f_nu(u)|,        0 < r0 <= 1/12
    r   := (25/36) r0
  (a)   |Xi_mu(w) - Xi_nu(w)|  <=  (36/25) S           on |w| <= r
  (b)   |L_mu(w) - L_nu(w)|    <=  (9/5) S / r         on |w| =  r
  (c)   |m_l(mu)/l - m_l(nu)/l|  <=  eps / r^l         eps = sup_{|w|=r}|L_mu-L_nu|
  (d)   |m_l(mu) - m_l(nu)|    <=  l (9/5) S / r^{l+1}

together with the two facts (a)-(d) rest on: that Xi_nu o eta_nu is the identity
with |eta_nu| <= 1/6 on |u| <= 1/12, and that L_nu is its own moment series,
L_nu(w) = sum_{l>=1} m_l(nu) w^l / l, on the unit disk.  The last block checks the
Kantorovich--Rubinstein leg |m_l(mu) - m_l(nu)| <= l W_1(mu, nu), which is what
turns W_1 -> 0 back into weak convergence.

Nothing is taken from the chain: eta is computed by the contraction itself, S and
eps by maximizing on the boundary circles, the moments from the atoms, and W_1
from the CDF integral.

mpmath only, 40 digits.
"""
import mpmath as mp

mp.mp.dps = 40

FAIL = []


def ck(name, cond, detail=""):
    print(f"  [{'ok ' if cond else 'FAIL'}] {name}{('  ' + detail) if detail else ''}")
    if not cond:
        FAIL.append(name)


# --- the objects of eq:Xi-mu and eq:reconstruct-symbol -------------------------

def logexp(nu, w):
    """L_nu(w) = -int log(1 - w p) dnu(p), for an atomic nu = [(weight, atom)]."""
    return -sum(mp.mpf(wt) * mp.log(1 - w * mp.mpf(p)) for wt, p in nu)


def kerov(nu, w):
    """Xi_nu(w) = w exp(L_nu(w))."""
    return w * mp.exp(logexp(nu, w))


def eta(nu, u):
    """The inverse branch, by the contraction w |-> u - (Xi(w) - w) of the Lean proof."""
    w = mp.mpc(0)
    for _ in range(400):
        nxt = u - (kerov(nu, w) - w)
        if abs(nxt - w) < mp.mpf(10) ** (-mp.mp.dps + 5):
            return nxt
        w = nxt
    raise RuntimeError("contraction did not converge")


def germ(nu, u):
    """f_nu(u) = 1 - eta_nu(u)."""
    return 1 - eta(nu, u)


def moment(nu, ell):
    return sum(mp.mpf(wt) * mp.mpf(p) ** ell for wt, p in nu)


def sup_on_circle(fn, rad, n=720):
    return max(abs(fn(rad * mp.expj(2 * mp.pi * k / n))) for k in range(n))


def w1(mu, nu):
    """W_1 on [0,1] as the L^1 distance of the distribution functions."""
    pts = sorted({mp.mpf(p) for _, p in mu} | {mp.mpf(p) for _, p in nu} | {mp.mpf(0), mp.mpf(1)})

    def cdf(rho, t):
        return sum(mp.mpf(wt) for wt, p in rho if mp.mpf(p) <= t)

    total = mp.mpf(0)
    for a, b in zip(pts[:-1], pts[1:]):
        mid = (a + b) / 2
        total += (b - a) * abs(cdf(mu, mid) - cdf(nu, mid))
    return total


# --- the measures ------------------------------------------------------------

PAIRS = [
    ([(1, mp.mpf(1) / 2)], [(1, mp.mpf(1) / 2 + mp.mpf(1) / 50)]),
    ([(mp.mpf(1) / 2, 0), (mp.mpf(1) / 2, 1)],
     [(mp.mpf(1) / 2, mp.mpf(1) / 100), (mp.mpf(1) / 2, mp.mpf(99) / 100)]),
    ([(mp.mpf(1) / 3, mp.mpf(1) / 5), (mp.mpf(1) / 3, mp.mpf(1) / 2), (mp.mpf(1) / 3, mp.mpf(9) / 10)],
     [(mp.mpf(1) / 4, mp.mpf(1) / 10), (mp.mpf(1) / 2, mp.mpf(3) / 5), (mp.mpf(1) / 4, 1)]),
    ([(1, mp.mpf(1))], [(1, mp.mpf(0))]),
    ([(mp.mpf(7) / 10, mp.mpf(1) / 8), (mp.mpf(3) / 10, mp.mpf(7) / 8)],
     [(mp.mpf(1) / 10, mp.mpf(1) / 8), (mp.mpf(9) / 10, mp.mpf(7) / 8)]),
]
RADII = [mp.mpf(1) / 12, mp.mpf(1) / 13, mp.mpf(1) / 20, mp.mpf(1) / 100]
ELLS = [1, 2, 3, 4, 5, 6]

print("--- the inverse branch: Xi(eta(u)) = u and |eta| <= 1/6 on |u| <= 1/12 ---")
for idx, (mu, _) in enumerate(PAIRS):
    worst_id = mp.mpf(0)
    worst_eta = mp.mpf(0)
    for k in range(180):
        u = (mp.mpf(1) / 12) * mp.expj(2 * mp.pi * k / 180)
        w = eta(mu, u)
        worst_id = max(worst_id, abs(kerov(mu, w) - u))
        worst_eta = max(worst_eta, abs(w))
    ck(f"pair {idx}: |Xi(eta(u)) - u| < 1e-25", worst_id < mp.mpf(10) ** -25,
       f"worst {mp.nstr(worst_id, 3)}")
    ck(f"pair {idx}: |eta(u)| <= 1/6", worst_eta <= mp.mpf(1) / 6,
       f"worst {mp.nstr(worst_eta, 6)}")

print("\n--- L_nu is its own moment series:  L_nu(w) = sum_l m_l w^l / l ---")
for idx, (mu, _) in enumerate(PAIRS):
    worst = mp.mpf(0)
    for rad in [mp.mpf(1) / 6, mp.mpf(1) / 2, mp.mpf(9) / 10]:
        for k in range(60):
            w = rad * mp.expj(2 * mp.pi * k / 60)
            series = sum(moment(mu, ell) * w ** ell / ell for ell in range(1, 900))
            worst = max(worst, abs(series - logexp(mu, w)))
    ck(f"pair {idx}: |sum_l m_l w^l/l - L(w)| < 1e-20 on |w| in {{1/6, 1/2, 9/10}}",
       worst < mp.mpf(10) ** -20, f"worst {mp.nstr(worst, 3)}")

print("\n--- (a) germ closeness inverts:  |Xi_mu - Xi_nu| <= (36/25) S  on |w| <= (25/36) r0 ---")
DATA = {}
for idx, (mu, nu) in enumerate(PAIRS):
    for r0 in RADII:
        S = sup_on_circle(lambda u: germ(mu, u) - germ(nu, u), r0)
        r = mp.mpf(25) / 36 * r0
        DATA[(idx, r0)] = (S, r)
        worst = mp.mpf(0)
        for frac in [mp.mpf(1), mp.mpf(3) / 4, mp.mpf(1) / 2, mp.mpf(1) / 8]:
            worst = max(worst, sup_on_circle(lambda w: kerov(mu, w) - kerov(nu, w), frac * r, 240))
        bound = mp.mpf(36) / 25 * S
        ck(f"pair {idx}, r0 = {mp.nstr(r0, 4)}", worst <= bound,
           f"sup {mp.nstr(worst, 5)} <= {mp.nstr(bound, 5)}  (ratio {mp.nstr(worst / bound, 4)})")

print("\n--- (b) the exponent inherits it:  |L_mu - L_nu| <= (9/5) S / r  on |w| = r ---")
EPS = {}
for idx, (mu, nu) in enumerate(PAIRS):
    for r0 in RADII:
        S, r = DATA[(idx, r0)]
        eps = sup_on_circle(lambda w: logexp(mu, w) - logexp(nu, w), r, 720)
        EPS[(idx, r0)] = eps
        bound = mp.mpf(9) / 5 * S / r
        ck(f"pair {idx}, r0 = {mp.nstr(r0, 4)}", eps <= bound,
           f"sup {mp.nstr(eps, 5)} <= {mp.nstr(bound, 5)}  (ratio {mp.nstr(eps / bound, 4)})")

print("\n--- (c) Cauchy estimate:  |m_l(mu)/l - m_l(nu)/l| <= eps / r^l ---")
for idx, (mu, nu) in enumerate(PAIRS):
    for r0 in RADII:
        _, r = DATA[(idx, r0)]
        eps = EPS[(idx, r0)]
        ok = True
        worst_ratio = mp.mpf(0)
        for ell in ELLS:
            lhs = abs(moment(mu, ell) - moment(nu, ell)) / ell
            rhs = eps / r ** ell
            ok = ok and lhs <= rhs
            worst_ratio = max(worst_ratio, lhs / rhs)
        ck(f"pair {idx}, r0 = {mp.nstr(r0, 4)}, l = 1..6", ok,
           f"worst ratio {mp.nstr(worst_ratio, 4)}")

print("\n--- (d) end to end:  |m_l(mu) - m_l(nu)| <= l (9/5) S / r^{l+1} ---")
for idx, (mu, nu) in enumerate(PAIRS):
    for r0 in RADII:
        S, r = DATA[(idx, r0)]
        ok = True
        worst_ratio = mp.mpf(0)
        for ell in ELLS:
            lhs = abs(moment(mu, ell) - moment(nu, ell))
            rhs = ell * (mp.mpf(9) / 5) * S / r ** (ell + 1)
            ok = ok and lhs <= rhs
            worst_ratio = max(worst_ratio, lhs / rhs)
        ck(f"pair {idx}, r0 = {mp.nstr(r0, 4)}, l = 1..6", ok,
           f"worst ratio {mp.nstr(worst_ratio, 4)}")

print("\n--- the bound has content: S -> 0 drives every moment difference to 0 ---")
base = [(mp.mpf(1) / 3, mp.mpf(1) / 5), (mp.mpf(1) / 3, mp.mpf(1) / 2), (mp.mpf(1) / 3, mp.mpf(9) / 10)]
r0 = mp.mpf(1) / 12
r = mp.mpf(25) / 36 * r0
prev_S = None
prev_bound = None
for e in [mp.mpf(1) / 10, mp.mpf(1) / 100, mp.mpf(1) / 1000, mp.mpf(1) / 10000]:
    pert = [(wt, p + e * (1 if i == 0 else -1) * mp.mpf(1) / 2) for i, (wt, p) in enumerate(base)]
    S = sup_on_circle(lambda u: germ(base, u) - germ(pert, u), r0)
    bound1 = 1 * (mp.mpf(9) / 5) * S / r ** 2
    lhs1 = abs(moment(base, 1) - moment(pert, 1))
    ck(f"e = {mp.nstr(e, 3)}: S = {mp.nstr(S, 4)}, |m_1 diff| = {mp.nstr(lhs1, 4)} <= {mp.nstr(bound1, 4)}",
       lhs1 <= bound1)
    if prev_S is not None:
        ck(f"e = {mp.nstr(e, 3)}: S shrinks with the perturbation", S < prev_S,
           f"{mp.nstr(prev_S, 4)} -> {mp.nstr(S, 4)}")
        ck(f"e = {mp.nstr(e, 3)}: the bound shrinks with it", bound1 < prev_bound)
    prev_S, prev_bound = S, bound1

print("\n--- the W_1 leg:  |m_l(mu) - m_l(nu)| <= l W_1(mu, nu) ---")
for idx, (mu, nu) in enumerate(PAIRS):
    W = w1(mu, nu)
    ok = True
    worst_ratio = mp.mpf(0)
    for ell in ELLS:
        lhs = abs(moment(mu, ell) - moment(nu, ell))
        rhs = ell * W
        ok = ok and lhs <= rhs
        if rhs > 0:
            worst_ratio = max(worst_ratio, lhs / rhs)
    ck(f"pair {idx}: W_1 = {mp.nstr(W, 5)}, l = 1..6", ok,
       f"worst ratio {mp.nstr(worst_ratio, 4)}")

print("\n--- the test function p |-> p^l / l is 1-Lipschitz on [0,1] ---")
for ell in ELLS:
    worst = mp.mpf(0)
    n = 400
    for i in range(n):
        for j in range(i + 1, n + 1):
            if (j - i) > 3 and (j - i) % 37:
                continue
            x, y = mp.mpf(i) / n, mp.mpf(j) / n
            worst = max(worst, abs(x ** ell / ell - y ** ell / ell) / (y - x))
    ck(f"l = {ell}: sup |x^l/l - y^l/l| / |x - y| <= 1", worst <= 1,
       f"worst {mp.nstr(worst, 6)}")

print("\n" + ("ALL PASS" if not FAIL else f"FAILURES ({len(FAIL)}): " + "; ".join(FAIL)))
raise SystemExit(1 if FAIL else 0)
