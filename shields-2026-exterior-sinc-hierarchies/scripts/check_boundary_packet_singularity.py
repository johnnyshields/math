"""The boundary pair of Lemma 26 (`lem:edge-packet`, §7) as a quadratic collision.

The boundary roots are `psi(w)`, `psi(-w)` with `f(psi(w)) = m_r + kappa_r w^2`, so
differentiating gives `f'(psi(w)) psi'(w) = 2 kappa_r w`.  A term of
`eq:edge-packet-decomp` therefore meets one of two singular factors as `w -> 0`,
and the proof needs both to be regularized:

  (A) retaining exactly ONE of the two boundary roots carries `1/f'(psi(±w))`, a
      genuine `1/w` -- `Theta(n)` on the window `|w| = C/n` -- bounded only after the
      two branch choices are summed, which is `prop:packet-sum`(i) applied to the
      boundary packet rather than to an inner one;

  (B) retaining BOTH carries `1/(f'(psi(w)) f'(psi(-w)))`, a genuine `1/w^2` -- worse
      than the single-branch `1/w` -- canceled exactly by the `(psi(w)-psi(-w))^2` of
      the squared Vandermonde of `eq:andreief-staircase`, the product tending to
      `-1/kappa_r^2`.

Both are checked on the neutral symbol `f(t) = cos(2 sqrt t)` of §11 at ranks
`r = 1,2,3`: `tau_r = varpi_r^2` with `varpi_r = (2r-1)pi/2`, `m_r = -1`,
`f'(tau_r) = 0`, `kappa_r = f''(tau_r)/2 = 1/(2 varpi_r^2)`.  The neutral symbol is
the strongest available test rather than a restriction -- its critical values all
coincide, so the collision happens in every disk about every `tau_r` at once.

The mechanism in (B) applies to the boundary pair and not to inner collisions alone,
which is what makes it the scope-setting case here; the count of incomplete packets
is checked separately in `check_edge_packet_count.py`.
"""

import mpmath as mp
from mpmath import mpf

mp.mp.dps = 40
OK = []


def check(name, cond, detail=""):
    assert cond, f"FAILED: {name} {detail}"
    OK.append(name)
    print(f"  ok  {name}  {detail}")


def f(t):
    return mp.cos(2 * mp.sqrt(t))


def fp(t):
    return -mp.sin(2 * mp.sqrt(t)) / mp.sqrt(t)


def psi(w, tau, kappa):
    """Morse inverse: f(psi(w)) = m + kappa w^2 with psi(0) = tau, psi'(0) = 1."""
    target = f(tau) + kappa * w**2
    return mp.findroot(lambda t: f(t) - target, tau + w)


def H(t, tau):
    """A generic numerator: holomorphic and nonvanishing near tau."""
    return mp.exp(-t / tau)


# ---- (A) exactly one boundary root retained: a 1/w, i.e. Theta(n) on |w| = C/n ----
print("(A) one boundary root retained")
for r in (1, 2, 3):
    varpi = mpf(2 * r - 1) * mp.pi / 2
    tau = varpi**2
    kappa = 1 / (2 * varpi**2)                     # f''(tau)/2 for the neutral symbol
    check(f"f'(tau) = 0 at r={r}", abs(fp(tau)) < mpf(10) ** -25)
    check(f"f''(tau)/2 = 1/(2 varpi^2) at r={r}",
          abs(mp.diff(f, tau, 2) / 2 - kappa) < mpf(10) ** -20 * kappa,
          f"kappa={mp.nstr(kappa, 8)}")
    check(f"m_r = -1 at r={r}", abs(f(tau) + 1) < mpf(10) ** -30)

    for C in (mpf(1), mpf(4)):
        prev_single, prev_pair = None, None
        for n in (10**3, 10**4, 10**5):
            w = C / mpf(n)
            a, b = psi(w, tau, kappa), psi(-w, tau, kappa)
            # the branches are symmetric about tau to O(w^2)
            check(f"psi(w)-psi(-w) = 2w + O(w^2) (r={r}, C={int(C)}, n={n})",
                  abs(abs(a - b) - 2 * w) < mpf("0.01") * w,
                  f"={mp.nstr(a - b, 8)}")
            # f'(psi(w)) = 2 kappa w / psi'(w) ~ 2 kappa w, so 1/f' ~ n/(2 kappa C)
            check(f"f'(psi(w)) = 2 kappa w (1+O(w)) (r={r}, C={int(C)}, n={n})",
                  abs(fp(a) / (2 * kappa * w) - 1) < mpf("0.02"),
                  f"ratio={mp.nstr(fp(a) / (2 * kappa * w), 8)}")
            check(f"|1/f'(psi(w))| = n/(2 kappa C) (r={r}, C={int(C)}, n={n})",
                  abs(abs(1 / fp(a)) / (mpf(n) / (2 * kappa * C)) - 1) < mpf("0.03"),
                  f"scaled={mp.nstr(abs(1 / fp(a)) * (2 * kappa * C) / n, 8)}")

            single = H(a, tau) / fp(a)                       # one branch retained
            pair = single + H(b, tau) / fp(b)                # both branch choices summed
            if prev_single is not None:
                # a decade in n gives a decade in the single term: it is Theta(n)
                check(f"|single| grows tenfold per decade in n (r={r}, C={int(C)}, n={n})",
                      abs(abs(single) / prev_single - 10) < mpf("0.3"),
                      f"ratio={mp.nstr(abs(single) / prev_single, 6)}")
                # while the summed pair converges: it is O(1), the divided difference
                check(f"|pair| stable in n (r={r}, C={int(C)}, n={n})",
                      abs(abs(pair) / prev_pair - 1) < mpf("0.02"),
                      f"ratio={mp.nstr(abs(pair) / prev_pair, 8)}")
            check(f"|single| exceeds |pair| by ~n (r={r}, C={int(C)}, n={n})",
                  abs(single) / abs(pair) > mpf(n) / (100 * C),
                  f"ratio={mp.nstr(abs(single) / abs(pair), 6)}")
            prev_single, prev_pair = abs(single), abs(pair)

# ---- (B) both boundary roots retained: a 1/w^2, canceled by the Vandermonde ----
print("(B) both boundary roots retained")
for r in (1, 2, 3):
    varpi = mpf(2 * r - 1) * mp.pi / 2
    tau = varpi**2
    kappa = 1 / (2 * varpi**2)

    prev_scaled = None
    for e in (2, 3, 4, 5):
        w = mpf(10) ** (-e)
        pw, pmw = psi(w, tau, kappa), psi(-w, tau, kappa)

        # the product of the two boundary residue denominators is Theta(w^2)
        prod = fp(pw) * fp(pmw)
        scaled = prod / w**2
        # the approach to the limit is O(w^2), so scale the tolerance accordingly
        rel = abs(scaled + 4 * kappa**2) / abs(4 * kappa**2)
        check(f"f'(psi(w))f'(psi(-w))/w^2 -> -4 kappa^2 (r={r}, w=1e-{e})",
              rel < mpf("1e-1") * w**2 + mpf("1e-30"),
              f"={mp.nstr(scaled, 8)} vs {mp.nstr(-4 * kappa**2, 8)}, rel={mp.nstr(rel, 3)}")

        # reciprocal grows like 1/w^2: a decade in w gives two decades in |1/prod|
        if prev_scaled is not None:
            ratio = abs(1 / prod) / prev_scaled
            check(f"|1/prod| grows by ~10^2 per decade (r={r}, w=1e-{e})",
                  abs(ratio - 100) < 1, f"ratio={mp.nstr(ratio, 6)}")
        prev_scaled = abs(1 / prod)

        # the squared Vandermonde factor cancels it exactly
        vdm2 = (pw - pmw) ** 2
        check(f"(psi(w)-psi(-w))^2 ~ 4w^2 (r={r}, w=1e-{e})",
              abs(vdm2 / (4 * w**2) - 1) < mpf("1e-1") * w**2 + mpf("1e-30"),
              f"={mp.nstr(vdm2 / (4 * w**2), 8)}")
        combined = vdm2 / prod
        check(f"Vandermonde/residue product is FINITE, -> -1/kappa^2 (r={r}, w=1e-{e})",
              abs(combined + 1 / kappa**2) / abs(1 / kappa**2) < mpf("1e-1") * w**2 + mpf("1e-30"),
              f"={mp.nstr(combined, 8)} vs {mp.nstr(-1 / kappa**2, 8)}")

print(f"\nALL PASS ({len(OK)} checks)")
print("One boundary root retained: 1/w, Theta(n) on |w| = C/n, regular only after "
      "summing\nthe two branch choices.  Both retained: a genuine 1/w^2, canceled "
      "exactly by the\nsquared Vandermonde, the quotient tending to -1/kappa_r^2.")
