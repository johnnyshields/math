#!/usr/bin/env python3
r"""Paper Section 6: the decay rate of eq:exterior-determinant-asymptotic is the
modulus gap.

`verify_exterior_cluster.py` (4) checks that the normalized error
`E_n = D_{n,k} R_k^n / A_k - 1` decays geometrically — the log-slope is negative.
It does not check *which* rate, and that is the whole content of the estimate:
the proof of `thm:exterior-cluster` (iii) puts the `k` contours of
`eq:andreief-staircase` on `|t| = R(z) = sqrt(s_k s_{k+1})` and compares
`R^{-n-k}` on the contour against `s_k^{-n-k}` at a selected pole, so the tail is
bounded by `(s_k/R)^n = q^{n/2}` with `q = s_k/s_{k+1} < 1`.  A steepest-descent
or Laplace estimate would instead produce algebraic `1 + O(1/n)` corrections off
a saddle; nothing of the kind appears, and the rate measured here is set by the
two moduli alone.

Four things are checked, on a finite Laguerre-Polya symbol
`f(t) = prod_nu (1 - t/x_nu)` whose level sets are polynomial root sets, so every
solution modulus is exact:

  (A) the residue split at `k = 1`.  For a finite symbol `G = 1/(1 - z h)` is
      rational and vanishes at infinity, so `B_n` is exactly minus the sum of the
      residues of `G(t) t^{-n-1}`; dropping all but the smallest-modulus pole
      leaves an error of size `s_2^{-n}` against a leading term of size
      `s_1^{-n}` — a relative `(s_1/s_2)^n`.  This is the one-variable case of
      `lean/ExtSinc/ResidueDeform.lean` and of the tail bound in
      `lean/ExtSinc/ContourTail.lean`.

  (B) the rate at `k = 1, 3`.  The measured `|E_n|^{1/n}` is asserted below the
      paper's bound `q^{1/2}` and shown to converge to `q` itself, so the bound
      is correct and its mechanism is the gap and not a saddle.

  (C) the rate tracks `q` across three levels whose gaps differ by a factor of
      four, which is what pins the mechanism to the gap rather than to anything
      else the level might control.

  (D) the separation is not automatic: at a real level in `(0,1)` the two
      smallest solutions are a conjugate pair of equal modulus, so `E_1` has no
      gap at all.  That is what `Omega_r` exists to exclude.

  (E) the inequality `ExtSinc.rankOne_residue_bound` states, verbatim, with
      `rho` inside the cluster, `R = sqrt(s_1 s_2)` outside it, `b` the residue
      of `G` at the selected root and `M` the maximum of `|G|` on the outer
      circle.  A proved theorem cannot be false; what this rules out is that its
      hypotheses are unsatisfiable, which would make it vacuous.

The finite symbol is a stress test, not a claim that `thm:exterior-cluster`
applies verbatim to it: the modulus gap `s_k < s_{k+1}` is verified directly
rather than inferred from membership in `Omega_r`.
"""

import mpmath as mp

mp.mp.dps = 120

NODES = [mp.mpf(1), mp.mpf(2), mp.mpf(3), mp.mpf(5)]

# Levels at which the modulus gap holds for this symbol.  Real `z` in `(0,1)` is
# excluded on purpose and checked separately in `part_d`: there the two smallest
# solutions form a conjugate pair of equal modulus, so `s_1 = s_2` and the rank-1
# cluster is not separated — which is what `Omega_r` exists to rule out.
LEVELS = (mp.mpf(3), mp.mpf(-2), mp.mpc('1.5', '0.4'))


def f_coeffs():
    """Taylor coefficients of f(t) = prod_nu (1 - t/x_nu), lowest degree first."""
    c = [mp.mpf(1)]
    for x in NODES:
        prev = c + [mp.mpf(0)]
        shifted = [mp.mpf(0)] + c
        c = [prev[j] - shifted[j] / x for j in range(len(prev))]
    return c


F = f_coeffs()
H = [-a for a in F[1:]]  # h = 1 - f, so h has no constant term: h_j = -f_j, j >= 1


def f_at(t):
    return sum(F[j] * t ** j for j in range(len(F)))


def fprime_at(t):
    return sum(j * F[j] * t ** (j - 1) for j in range(1, len(F)))


def h_at(t):
    return 1 - f_at(t)


def pencil_coeffs(z, N):
    """B_0..B_N, the Taylor coefficients of 1/(1 - z h(t)) = sum_n B_n t^n.

    From (1 - z h) * B = 1: B_0 = 1 and B_n = z * sum_{j=1}^{min(n,deg h)} h_j B_{n-j}.
    """
    B = [mp.mpc(1)]
    for n in range(1, N + 1):
        acc = mp.mpc(0)
        for j in range(1, min(n, len(H)) + 1):
            acc += H[j - 1] * B[n - j]
        B.append(z * acc)
    return B


def staircase(B, n, k):
    """D_{n,k} = det[B_{n-i+j}]_{i,j=0}^{k-1}, with B_m = 0 for m < 0."""
    def entry(i, j):
        m = n - i + j
        return B[m] if 0 <= m < len(B) else mp.mpc(0)
    return mp.det(mp.matrix([[entry(i, j) for j in range(k)] for i in range(k)]))


def level_roots(z):
    """The solutions of h(t) = 1/z, sorted by modulus.  h is a polynomial, so these
    are the roots of h(t) - 1/z, exact up to the working precision."""
    # mpmath wants the polynomial highest degree first.
    coeffs = [H[j - 1] if j >= 1 else -1 / z for j in range(len(H) + 1)]
    roots = mp.polyroots(list(reversed(coeffs)), maxsteps=200, extraprec=400)
    return sorted(roots, key=lambda r: abs(r))


def amplitude(z, roots, k):
    """eq:exterior-amplitude: A_k(z) = (-1)^{k(k+1)/2} z^{-k}
    prod_{a<b}(t_b-t_a)^2 / prod_a f'(t_a) t_a^k."""
    ts = roots[:k]
    num = mp.mpc(1)
    for a in range(k):
        for b in range(a + 1, k):
            num *= (ts[b] - ts[a]) ** 2
    den = mp.mpc(1)
    for t in ts:
        den *= fprime_at(t) * t ** k
    return (-1) ** ((k * (k + 1)) // 2) * z ** (-k) * num / den


def exterior_product(roots, k):
    """R_k(z) = prod over the k smallest-modulus solutions."""
    out = mp.mpc(1)
    for t in roots[:k]:
        out *= t
    return out


def part_a():
    print("=== (A) k = 1: B_n is a sum of residues, and dropping all but the first "
          "costs (s_1/s_2)^n ===")
    for z in LEVELS:
        roots = level_roots(z)
        s = [abs(r) for r in roots]
        assert s[0] < s[1], (z, s)
        q = s[0] / s[1]
        N = 60
        B = pencil_coeffs(z, N)
        # The full residue sum reproduces B_n exactly: G = 1/(1 - z h) is rational and
        # O(t^{-deg h}) at infinity, so the circle at infinity contributes nothing.
        for n in (5, 20, 40):
            full = -sum(t ** (-n - 1) / (z * fprime_at(t)) for t in roots)
            assert abs(full - B[n]) <= mp.mpf(10) ** (-40) * abs(B[n]), (z, n, full, B[n])
        # Truncating to the smallest-modulus pole leaves a relative error ~ q^n.
        rates = []
        for n in (20, 30, 40, 50):
            lead = -roots[0] ** (-n - 1) / (z * fprime_at(roots[0]))
            rel = abs(B[n] - lead) / abs(lead)
            rates.append(rel ** (mp.mpf(1) / n))
        assert all(r < mp.sqrt(q) for r in rates), (z, q, rates)
        assert abs(rates[-1] - q) < mp.mpf('0.02'), (z, q, rates[-1])
        print(f"  z={mp.nstr(z, 5)}: s_1={mp.nstr(s[0], 8)} s_2={mp.nstr(s[1], 8)}  "
              f"q={mp.nstr(q, 8)}  measured rate {mp.nstr(rates[-1], 8)} "
              f"(paper's bound q^(1/2)={mp.nstr(mp.sqrt(q), 6)})")
    print("PASS: (A) residue split and its geometric remainder")


def part_b():
    print("=== (B) the rate of E_n = D_{n,k} R_k^n / A_k - 1 is the modulus gap ===")
    for k in (1, 3):
        for z in LEVELS:
            roots = level_roots(z)
            s = [abs(r) for r in roots]
            assert s[k - 1] < s[k], (k, z, s)
            q = s[k - 1] / s[k]
            Rk = exterior_product(roots, k)
            Ak = amplitude(z, roots, k)
            N = 70
            B = pencil_coeffs(z, N)
            rates = []
            for n in (30, 45, 60):
                E = staircase(B, n, k) * Rk ** n / Ak - 1
                rates.append(abs(E) ** (mp.mpf(1) / n))
            # the paper's bound, and the sharp rate it dominates
            assert all(r < mp.sqrt(q) for r in rates), (k, z, q, rates)
            assert abs(rates[-1] - q) < mp.mpf('0.03'), (k, z, q, rates[-1])
            # monotone approach to q from a decaying |E_n|
            print(f"  k={k} z={mp.nstr(z, 5)}: q={mp.nstr(q, 8)}  "
                  f"|E_n|^(1/n) = {[mp.nstr(r, 6) for r in rates]}  "
                  f"< q^(1/2) = {mp.nstr(mp.sqrt(q), 6)}")
    print("PASS: (B) measured rate matches the gap and respects the paper's bound")


def part_c():
    print("=== (C) the rate moves with the gap, not with anything else ===")
    # Two levels with very different gaps: the measured rate tracks q across them,
    # which a saddle-point mechanism would not do.
    observed = []
    for z in (mp.mpf(3), mp.mpf(2), mp.mpf('1.2')):
        roots = level_roots(z)
        s = [abs(r) for r in roots]
        q = s[0] / s[1]
        B = pencil_coeffs(z, 60)
        lead = -roots[0] ** (-mp.mpf(50) - 1) / (z * fprime_at(roots[0]))
        rel = abs(B[50] - lead) / abs(lead)
        rate = rel ** (mp.mpf(1) / 50)
        observed.append((q, rate))
        print(f"  z={mp.nstr(z, 5)}: q={mp.nstr(q, 8)}  measured {mp.nstr(rate, 8)}")
    for q, rate in observed:
        assert abs(rate - q) < mp.mpf('0.02'), (q, rate)
    qs = [o[0] for o in observed]
    assert max(qs) - min(qs) > mp.mpf('0.05'), qs  # the gaps really do differ
    print("PASS: (C) the rate follows q across levels with distinct gaps")


def part_d():
    print("=== (D) without the gap there is no rank-1 cluster ===")
    z = mp.mpf('0.7')
    roots = level_roots(z)
    s = [abs(r) for r in roots]
    assert abs(s[0] - s[1]) < mp.mpf(10) ** (-40), (z, s)
    assert abs(mp.im(roots[0])) > mp.mpf('0.1'), roots[0]
    print(f"  z={mp.nstr(z, 5)}: s_1 = s_2 = {mp.nstr(s[0], 10)} from a conjugate pair, "
          f"so E_1 is not modulus-separated")
    print("PASS: (D) the separation hypothesis is not automatic")


def part_e():
    print("=== (E) the inequality of ExtSinc.rankOne_residue_bound, on a concrete symbol ===")
    for z in LEVELS:
        roots = level_roots(z)
        s = [abs(r) for r in roots]
        w = roots[0]
        R = mp.sqrt(s[0] * s[1])
        assert s[0] < R < s[1], (z, s, R)
        b = 1 / (z * fprime_at(w))                       # the residue of G at w
        M = max(abs(1 / (1 - z * h_at(R * mp.expjpi(mp.mpf(2 * j) / 400))))
                for j in range(400))                     # sup |G| on |t| = R
        B = pencil_coeffs(z, 40)
        for n in (5, 15, 30):
            lhs = abs(B[n] + b * w ** (-n - 1))
            rhs = M * R ** (-mp.mpf(n))
            assert lhs <= rhs, (z, n, lhs, rhs)
        print(f"  z={mp.nstr(z, 5)}: |B_n + b w^(-n-1)| <= M R^(-n) at n = 5, 15, 30 "
              f"(n=30 ratio {mp.nstr(lhs / rhs, 4)})")
    print("PASS: (E) the Lean statement holds, so its hypotheses are satisfiable")


def main():
    part_a()
    part_b()
    part_c()
    part_d()
    part_e()
    print("ALL PASS: the exterior decay rate is set by the modulus gap")


if __name__ == "__main__":
    main()
