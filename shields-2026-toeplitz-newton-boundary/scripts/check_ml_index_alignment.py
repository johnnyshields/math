"""The index alignment of eq:ML-zero-asymptotic is 1-based, not 0-based (Section 3).

Equation \\ref{eq:ML-zero-asymptotic} places the zeros of Phi_m by
w_{m,j}^{1/m} = K_m (j + 1/2 - 1/m) + O_m(e^{-kappa_m j}),  K_m = pi/sin(pi/m),
and the paragraph after \\ref{eq:ML-two-term-zeros} says which j it runs over: "the index
j = 0 is carried by the two-term function alone ... no zero transfers".  So the enumeration
starts at j = 1, which is also how the figure caption names the first zero of Phi_4 --
w_{4,1}, "near 951".

This matters because a formalization indexes an enumeration from 0, and the increasing
0-based enumeration w_0 < w_1 < ... of the zero set satisfies

    w_j^{1/m} = K_m (j + 1 + 1/2 - 1/m) + O(e^{-kappa_m j}),

one whole spacing K_m above the 0-based reading of eq:ML-zero-asymptotic.  Since any
Rouche radius for the alignment is capped below K_m, the 0-based form is not merely
imprecise: it is unsatisfiable, and a hypothesis carrying it is empty.  Every claim below
is asserted, not printed.

(1) Two independent routes to Phi_m agree: the series of eq:Phi-m, and eq:root-unity-ML,
    Phi_m(s^m) = -(Gamma(m)/m) s^(1-m) sum_{nu<m} omega_nu exp(s omega_nu).  The zero
    hunting runs on the second, which is cheap; the first is what certifies it.

(2) m = 2 in closed form.  Phi_2(lam) = sin(sqrt lam)/sqrt lam, so the zeros are exactly
    pi^2 k^2 for k >= 1 and w_j^{1/2} = pi(j+1) on the 0-based enumeration -- already the
    +1 shift, exactly and with no error term.

(3) The 0-based alignment fails, for m = 2..6: |w_j^{1/m} - mlZero(m,j)| converges to
    K_m, while the field's own constraints force radius < min(K_m, 1/(2 sin(pi/m))).

(4) The 1-based alignment holds, and sharply: |w_j^{1/m} - mlZero(m,j+1)| decays
    geometrically and is already below 1e-3 by the third zero.

(5) The paper's figure caption is the independent check on the convention: the first zero
    of Phi_4 is w_{4,1} = 951 to the caption's precision.
"""
import mpmath as mp

mp.mp.dps = 30


def phi_series(m, lam):
    """eq:Phi-m directly: Gamma(m) sum_j (-lam)^j / (m j + m - 1)!."""
    return mp.factorial(m - 1) * mp.nsum(
        lambda j: (-lam) ** int(j) / mp.factorial(m * int(j) + m - 1), [0, mp.inf])


def mlroot(m, nu):
    return mp.expjpi(mp.mpf(2 * nu + 1) / m)


def expsum(m, s):
    """S(s) = sum_{nu<m} omega_nu exp(s omega_nu); real for real s."""
    return mp.fsum(mlroot(m, nu) * mp.exp(s * mlroot(m, nu)) for nu in range(m))


def phi_rootunity(m, s):
    """eq:root-unity-ML, valid for s != 0."""
    return -(mp.factorial(m - 1) / m) * s ** (1 - m) * expsum(m, s)


def mlZero(m, j):
    return mp.pi / mp.sin(mp.pi / m) * (j + mp.mpf(1) / 2 - mp.mpf(1) / m)


def radius_cap(m):
    """The largest radius the alignment field's own constraints allow."""
    return min(mp.pi / mp.sin(mp.pi / m), 1 / (2 * mp.sin(mp.pi / m)))


def scaled_expsum(m, s):
    """Re S(s) divided by its dominant scale e^{s cos(pi/m)}.  Same zeros for real s,
    but bounded, so a root is located by bracket width rather than by residual size --
    S itself grows exponentially and defeats a residual tolerance."""
    return (expsum(m, s) * mp.exp(-s * mp.cos(mp.pi / m))).real


def positive_roots(m, count):
    """The positive real zeros of S, in increasing order.  These are the w_j^{1/m}."""
    out, step, x = [], mp.mpf("0.02"), mp.mpf("0.02")
    prev_x, prev_v = x, scaled_expsum(m, x)
    while len(out) < count and x < 500:
        x += step
        v = scaled_expsum(m, x)
        if mp.sign(v) != mp.sign(prev_v) and prev_v != 0:
            lo, hi, flo = prev_x, x, prev_v
            for _ in range(200):
                if hi - lo < mp.mpf(10) ** -25:
                    break
                mid = (lo + hi) / 2
                fm = scaled_expsum(m, mid)
                if fm == 0:
                    lo = hi = mid
                    break
                if mp.sign(fm) == mp.sign(flo):
                    lo, flo = mid, fm
                else:
                    hi = mid
            out.append((lo + hi) / 2)
        prev_x, prev_v = x, v
    assert len(out) == count, (m, len(out))
    return out


# (1) the two routes to Phi_m agree
for m in range(2, 7):
    for s in [mp.mpf("0.7"), mp.mpf("1.9"), mp.mpf("4.3")]:
        a, b = phi_series(m, s ** m), phi_rootunity(m, s)
        assert abs(a - b) <= mp.mpf(10) ** -18 * max(1, abs(a)), (m, s, a, b)

# (2) m = 2 in closed form: zeros exactly pi^2 (j+1)^2
r2 = positive_roots(2, 6)
for j, s in enumerate(r2):
    assert abs(s - mp.pi * (j + 1)) < mp.mpf(10) ** -18, (j, s)
    assert abs(phi_series(2, s ** 2)) < mp.mpf(10) ** -18
    # sinc form
    assert abs(phi_series(2, s ** 2) - mp.sin(s) / s) < mp.mpf(10) ** -18
# and that is exactly mlZero(2, j+1), with zero error
for j in range(6):
    assert abs(r2[j] - mlZero(2, j + 1)) < mp.mpf(10) ** -20, j
    assert abs(r2[j] - mlZero(2, j)) > mp.pi - mp.mpf(10) ** -20, j

for m in range(2, 7):
    cap = radius_cap(m)
    K = mp.pi / mp.sin(mp.pi / m)
    roots = positive_roots(m, 8)

    # (3) the 0-based alignment is unsatisfiable: the gap tends to K_m > cap
    zero_based = [abs(roots[j] - mlZero(m, j)) for j in range(len(roots))]
    assert all(d > cap for d in zero_based[1:]), (m, zero_based)
    assert abs(zero_based[-1] - K) < mp.mpf("1e-15"), (m, zero_based[-1], K)

    # (4) the 1-based alignment holds and is sharp
    one_based = [abs(roots[j] - mlZero(m, j + 1)) for j in range(len(roots))]
    assert all(d < cap for d in one_based), (m, one_based)
    assert one_based[2] < mp.mpf("1e-3"), (m, one_based[2])
    if m == 2:
        # m = 2 is exact -- Phi_2 = sinc(sqrt lam) and the zeros ARE the two-term zeros,
        # so there is no error term to decay and the residual is bisection noise
        assert all(d < mp.mpf("1e-20") for d in one_based), (m, one_based)
    else:
        # elsewhere the O(e^{-kappa_m j}) really decays rather than merely sitting
        # under the cap
        assert one_based[-1] < one_based[1] / 100, (m, one_based)

# (5) the figure caption's own number, on the 1-based convention
w41 = positive_roots(4, 1)[0] ** 4
assert abs(w41 - 951) < 1, w41
assert abs(mlZero(4, 1) ** 4 - 951) < 1, mlZero(4, 1) ** 4

print("ALL PASS")
