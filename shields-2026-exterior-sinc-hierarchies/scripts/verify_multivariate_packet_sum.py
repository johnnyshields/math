"""Paper section 6 (Exterior clusters and collision-safe Andreief asymptotics),
Proposition 22 (prop:packet-sum) at its stated generality.

The proposition takes h_n holomorphic JOINTLY in all its variables, not separable
across packets.  That generality is what the applications need: the mixed
Andreief / residue terms of eq:exterior-amplitude carry cross factors
    prod_{a<b} (xi_a - xi_b)^2,   prod_{a,j} (t_a - xi_j)^2,
which couple the branch choices, so no reading of the sum as a product of
one-variable packet sums is available.  `check_packet_sum.py` exercises the
separable case on the neutral model; this script covers the joint one.

Three things the joint statement needs.

(A) ALGEBRA.  With f(t) - c = u_j(t)(t - xi_{j,+})(t - xi_{j,-}) on packet j, so that
        f'(xi_{j,+}) = +u_j(xi_{j,+})(xi_{j,+} - xi_{j,-}),
        f'(xi_{j,-}) = -u_j(xi_{j,-})(xi_{j,+} - xi_{j,-}),
    the full sign-alternating sum over eps in {+,-}^J equals the ITERATED first
    divided difference of H_n / prod_j u_j(xi_j), one difference per variable.
    Checked symbolically for J = 1, 2, 3.

(B) HOLOMORPHY through SIMULTANEOUS confluence.  The iterated divided difference
    admits an iterated Cauchy representation, so it is holomorphic in the nodes
    jointly.  Checked numerically: two packets of a genuine f(t) = c level set
    driven through a simultaneous double collision, with a cross-Vandermonde
    numerator.  The sum stays bounded and matches the confluent limit
    d_x d_y [H/(u_1 u_2)].

(C) GROWTH.  For H_n = A(x,y) prod_j b_j(xi_j)^{-n} the mixed partial costs
    exactly one factor n per packet, so the bound is O(n^J prod beta_j^{-n}) --
    the SAME power n^J as the separable case, so claim (ii) survives verbatim and
    no n^{J+M} is needed.  Checked by fitting the exponent in n.
"""

import mpmath as mp
import sympy as sp

mp.mp.dps = 40

# ---------------------------------------------------------------- (A) algebra

def packet_sum_symbolic(J):
    """Sum over eps in {+,-}^J of H(xi_eps)/prod_j f'(xi_{j,eps_j}),
    with f' expressed through the Weierstrass units u_j."""
    xp = sp.symbols(f"xp1:{J+1}")          # xi_{j,+}
    xm = sp.symbols(f"xm1:{J+1}")          # xi_{j,-}
    us = [sp.Function(f"u{j+1}") for j in range(J)]
    H = sp.Function("H")

    total = 0
    for mask in range(2 ** J):
        nodes, denom = [], 1
        for j in range(J):
            plus = (mask >> j) & 1 == 0
            xi = xp[j] if plus else xm[j]
            nodes.append(xi)
            sign = 1 if plus else -1
            denom *= sign * us[j](xi) * (xp[j] - xm[j])
        total += H(*nodes) / denom

    # iterated first divided difference of G = H / prod u_j(xi_j)
    def G(*nodes):
        out = H(*nodes)
        for j, xi in enumerate(nodes):
            out = out / us[j](xi)
        return out

    iterated = 0
    for mask in range(2 ** J):
        nodes, sign = [], 1
        for j in range(J):
            plus = (mask >> j) & 1 == 0
            nodes.append(xp[j] if plus else xm[j])
            if not plus:
                sign = -sign
        iterated += sign * G(*nodes)
    iterated /= sp.prod([xp[j] - xm[j] for j in range(J)])

    return sp.simplify(total - iterated)


for J in (1, 2, 3):
    diff = packet_sum_symbolic(J)
    print(f"(A) J={J}: sum over eps  ==  iterated divided difference, residual = {diff}")
    assert diff == 0, (J, diff)

# ------------------------------------- (B) holomorphy through simultaneous confluence
# Two packets of a real level set with a genuine simultaneous double collision.
# f(t) = (t-1)^2 (t-4)^2 has critical points t=1, t=4 (value 0) and t=5/2.
# The level f(t) = c has, for small c > 0, two near-1 roots and two near-4 roots;
# at c = 0 BOTH packets collide simultaneously.  That is the worst case for the
# proposition and the case the paper claims ("simultaneous confluences included").

f = lambda t: (t - 1) ** 2 * (t - 4) ** 2
fp = lambda t: 2 * (t - 1) * (t - 4) ** 2 + 2 * (t - 1) ** 2 * (t - 4)

# u_1(t) = f(t)/((t-xi_{1,+})(t-xi_{1,-})) on packet 1 -> (t-4)^2 - c/(...)  handled
# numerically below; we only need u_j at the nodes, via f'(xi)/( +-(xi_+ - xi_-) ).

def packets(c):
    """The two roots of f(t)=c near 1 and near 4 (c>0 small: real; c<0: complex)."""
    s = mp.sqrt(mp.mpc(c))                      # branch fixed once
    # (t-1)(t-4) = +- s  ->  t^2 -5t +4 +- s = 0
    out = []
    for sign in (1, -1):
        disc = mp.sqrt(25 - 4 * (4 + sign * s))
        out.append(((5 - disc) / 2, (5 + disc) / 2))
    # regroup: near-1 roots and near-4 roots
    roots = [r for pair in out for r in pair]
    near1 = sorted(roots, key=lambda z: abs(z - 1))[:2]
    near4 = sorted(roots, key=lambda z: abs(z - 4))[:2]
    return near1, near4


def cross_numerator(x, y, n):
    """A JOINTLY holomorphic numerator of the shape eq:exterior-amplitude produces:
    a cross-Vandermonde factor times separable exponentials b_j(xi)^{-n}."""
    return (x - y) ** 2 * (x + 2 * y) * x ** (-n) * (2 * y) ** (-n)


def packet_sum_numeric(c, n):
    (a1, a2), (b1, b2) = packets(c)
    d1, d2 = a1 - a2, b1 - b2
    total = mp.mpc(0)
    for x in (a1, a2):
        for y in (b1, b2):
            total += cross_numerator(x, y, n) / (fp(x) * fp(y))
    return total, d1, d2


print()
print("(B) two packets driven into a SIMULTANEOUS collision at c=0, n=6")
prev = None
for e in range(2, 13):
    c = mp.mpf(10) ** (-e)
    val, d1, d2 = packet_sum_numeric(c, 6)
    print(f"    c=1e-{e:<2d}  |xi_+-xi_-| ~ {float(abs(d1)):.3e}  "
          f"sum = {mp.nstr(val, 12)}")
    if prev is not None:
        # bounded and Cauchy-convergent: no blow-up as the packets coalesce
        assert abs(val - prev) < mp.mpf(10) ** (-(e - 3)) * max(1, abs(prev)), (e, val, prev)
    prev = val
limit = prev
# individual terms DO blow up like 1/(xi_+-xi_-) -- confirm the cancellation is real
c = mp.mpf("1e-12")
(a1, a2), (b1, b2) = packets(c)
one_term = abs(cross_numerator(a1, b1, 6) / (fp(a1) * fp(b1)))
print(f"    single term at c=1e-12 = {mp.nstr(one_term, 8)}  vs  sum = {mp.nstr(abs(limit), 8)}")
assert one_term > 10 ** 6 * abs(limit), "cancellation is not actually load-bearing"

# match against the confluent limit d_x d_y [ H/(u_1 u_2) ] at c=0
x, y = sp.symbols("x y", complex=True)
fs = (x - 1) ** 2 * (x - 4) ** 2
u1s = sp.simplify(fs / (x - 1) ** 2)                      # u_1(x) = (x-4)^2 at c=0
u2s = sp.simplify(((y - 1) ** 2 * (y - 4) ** 2) / (y - 4) ** 2)   # u_2(y) = (y-1)^2
n = 6
Hs = (x - y) ** 2 * (x + 2 * y) * x ** (-n) * (2 * y) ** (-n)
Gs = sp.simplify(Hs / (u1s * u2s))
mixed = sp.diff(Gs, x, 1, y, 1)
conf = complex(sp.N(mixed.subs({x: 1, y: 4})))
print(f"    confluent limit  d_x d_y [H/(u1 u2)] at (1,4) = {conf:.12g}")
assert abs(complex(limit) - conf) < 1e-9 * max(1, abs(conf)), (limit, conf)
print("    -> iterated divided difference extends holomorphically through the "
      "simultaneous collision, jointly-dependent numerator included")

# ------------------------------------------------------------- (C) growth in n
print()
print("(C) growth of the confluent value in n  (claim: n^J = n^2, not worse)")
c = mp.mpf("1e-14")
vals = []
for n in (200, 400, 800, 1600, 3200):
    val, _, _ = packet_sum_numeric(c, n)
    # strip the exponential prod_j beta_j^{-n}; here b_1 = x ~ 1, b_2 = 2y ~ 8
    scaled = abs(val) * mp.mpf(8) ** n
    vals.append((n, scaled))
    print(f"    n={n:<5d} |sum| * 8^n = {mp.nstr(scaled, 10)}")
slopes = [float(mp.log(vals[i + 1][1] / vals[i][1]) / mp.log(2)) for i in range(len(vals) - 1)]
print(f"    log2 slopes = {[round(s, 4) for s in slopes]}")
assert all(abs(s - 2.0) < 0.05 for s in slopes), slopes
print("    -> exponent is 2 = J: one power of n per packet, SAME as part (ii).")
print("    -> the bound O(n^J prod beta_j^{-n}) survives verbatim; no n^{J+M} needed.")

print()
print("ALL PASS")
