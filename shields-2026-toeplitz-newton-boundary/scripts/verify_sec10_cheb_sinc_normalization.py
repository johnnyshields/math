"""The endpoint rescalings of the Chebyshev array need a vertical normalization.

`cor:Cheb-sinc` reads the two sinc edges off the exact unfolding `eq:Cheb-Q`,

    Q_{n,eps}(p) = (eta_eps/2)^{n-1} U_{n-1}( (p - m_eps)/eta_eps ),

with band endpoints p_{eps,pm} = m_eps pm eta_eps from `eq:eps-band`.  Rescaling the
spectral variable alone does not produce a sinc limit: Q_{n,eps} carries the factor
(eta_eps/2)^{n-1}, which is exponentially small for eta_eps < 2, and U_{n-1}(pm 1) = pm^{n-1} n
grows linearly.  The limit exists only after dividing by that amplitude.

Two equivalent normalizations are checked, together with the failure of the unnormalized
statement:

  (1) division by n (eta_eps/2)^{n-1}, with an explicit (-1)^{n-1} at the lower edge;
  (2) division by the endpoint value Q_{n,eps}(p_{eps,pm}), which equals
      pm^{n-1} n (eta_eps/2)^{n-1} and so absorbs both the amplitude and the sign;

in each case against sinc(sqrt(lam)) at p = p_{eps,+} - eta_eps lam/(2 n^2) and at
p = p_{eps,-} + eta_eps lam/(2 n^2).
"""

import mpmath as mp

mp.mp.dps = 40

ALPHA, BETA, EPS = mp.mpf("0.6"), mp.mpf("0.4"), mp.mpf("0.5")

m_eps = (BETA + EPS * ALPHA) / ((ALPHA + BETA) * (1 + EPS))
eta_eps = 2 * mp.sqrt(EPS * ALPHA * BETA) / ((ALPHA + BETA) * (1 + EPS))
p_plus, p_minus = m_eps + eta_eps, m_eps - eta_eps

assert eta_eps > 0, "the unfolded band must have positive width"
assert 0 < p_minus < p_plus < 1, f"band must sit inside (0,1): {p_minus}, {p_plus}"


def U(k, x):
    """Chebyshev polynomial of the second kind, by its trigonometric form."""
    x = mp.mpf(x) if not isinstance(x, mp.mpf) else x
    # The endpoints are exact values, not limits: U_k(1) = k+1 and U_k(-1) = (-1)^k (k+1).
    # Routing them through sin((k+1)th)/sin(th) is a numerical 0/0 at th = 0 and th = pi.
    if x == 1:
        return mp.mpf(k + 1)
    if x == -1:
        return mp.mpf((-1) ** k * (k + 1))
    if abs(x) < 1:
        th = mp.acos(x)
        return mp.sin((k + 1) * th) / mp.sin(th)
    ch = mp.acosh(abs(x))
    val = mp.sinh((k + 1) * ch) / mp.sinh(ch)
    return val if x > 0 else (-1) ** k * val


def Q(n, p):
    return (eta_eps / 2) ** (n - 1) * U(n - 1, (p - m_eps) / eta_eps)


def sinc(x):
    return mp.mpf(1) if x == 0 else mp.sin(x) / x


# The endpoint values are exactly pm^{n-1} n (eta_eps/2)^{n-1}.
for n in (5, 20, 101):
    assert mp.almosteq(Q(n, p_plus), n * (eta_eps / 2) ** (n - 1), rel_eps=mp.mpf("1e-25"))
    assert mp.almosteq(
        Q(n, p_minus), (-1) ** (n - 1) * n * (eta_eps / 2) ** (n - 1), rel_eps=mp.mpf("1e-25")
    )
print("endpoint values: Q(p_pm) = (pm 1)^{n-1} n (eta/2)^{n-1}, as the unfolding gives.")

LAMS = [mp.mpf("0.5"), mp.mpf("2"), mp.mpf("9.8696"), mp.mpf("20")]

print("\nnormalization (1), division by n (eta/2)^{n-1}:")
worst_prev = None
for n in (200, 800, 3200):
    worst = mp.mpf(0)
    for lam in LAMS:
        amp = n * (eta_eps / 2) ** (n - 1)
        up = Q(n, p_plus - eta_eps * lam / (2 * n**2)) / amp
        lo = (-1) ** (n - 1) * Q(n, p_minus + eta_eps * lam / (2 * n**2)) / amp
        tgt = sinc(mp.sqrt(lam))
        worst = max(worst, abs(up - tgt), abs(lo - tgt))
    print(f"  n={n:>5}  max |normalized - sinc(sqrt(lam))| = {mp.nstr(worst, 6)}")
    if worst_prev is not None:
        assert worst < worst_prev, "the normalized error must decrease with n"
    worst_prev = worst
assert worst_prev < mp.mpf("1e-5"), f"must converge to sinc; worst {worst_prev}"

print("\nnormalization (2), division by the endpoint value Q(p_pm):")
worst_prev = None
for n in (200, 800, 3200):
    worst = mp.mpf(0)
    for lam in LAMS:
        up = Q(n, p_plus - eta_eps * lam / (2 * n**2)) / Q(n, p_plus)
        lo = Q(n, p_minus + eta_eps * lam / (2 * n**2)) / Q(n, p_minus)
        tgt = sinc(mp.sqrt(lam))
        worst = max(worst, abs(up - tgt), abs(lo - tgt))
    print(f"  n={n:>5}  max |normalized - sinc(sqrt(lam))| = {mp.nstr(worst, 6)}")
    if worst_prev is not None:
        assert worst < worst_prev, "the normalized error must decrease with n"
    worst_prev = worst
assert worst_prev < mp.mpf("1e-5"), f"must converge to sinc; worst {worst_prev}"
print("  the endpoint-value normalization absorbs the sign at the lower edge:")
print("  no explicit (-1)^{n-1} is needed there.")

# The unnormalized statement is false: Q itself collapses, it does not tend to sinc.
print("\nwithout normalization, Q_{n,eps} itself at the upper edge:")
bare = []
for n in (200, 800, 3200):
    v = Q(n, p_plus - eta_eps * LAMS[0] / (2 * n**2))
    bare.append(abs(v))
    print(f"  n={n:>5}  |Q| = {mp.nstr(abs(v), 6)}")
assert bare[-1] < bare[0], "the bare Q must collapse rather than converge to sinc"
assert bare[-1] < mp.mpf("1e-100"), "the bare Q is exponentially small, so no sinc limit"
print("  it is exponentially small, so the unnormalized reading has no sinc limit.")

print("\nALL PASS")
