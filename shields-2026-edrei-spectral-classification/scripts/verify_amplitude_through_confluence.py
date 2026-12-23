r"""Paper section 7 (Meromorphic exterior asymptotics) -- eq:Asubset-closed,
and paper appendix A -- lem:app-higher-confluence-amplitude.

The last paragraph of the proof of lem:app-higher-confluence-amplitude asserts
that A_k "is a polynomial in those and in the coefficients of H_z divided by a
power of the packet product", hence holomorphic across z_0.  The representation
is asserted, not derived.  The referee asks for a derivation "through a
contour-integral representation, a divided-difference determinant, or an explicit
symmetric resultant formula".

This script verifies the explicit resultant formula, which is four lines of
algebra from what the paper already has.  Write H_z = l * W * V with
    W(t) = prod_{nu in S} (t - zeta_nu)      the monic packet factor,
    V(t) = prod_{nu not in S} (t - zeta_nu)  the monic outer factor,
    l    = [t^{deg H_z}] H_z.
Then H_z'(zeta_nu) = l W'(zeta_nu) V(zeta_nu), and since W is monic

    prod_nu W'(zeta_nu) = (-1)^{k(k-1)/2} Delta(zeta_S)^2 ,

so the squared Vandermonde of eq:Asubset CANCELS the k residue denominators
exactly and

    A_S = (-1)^k (prod_nu zeta_nu)^{-k} Res(W, C) / ( l^k Res(W, V) ).      (*)

Q1  verifies (*) as an exact polynomial identity in symbolic packet roots for
    k = 1, 2, 3, 4, together with the two ingredients it uses --
    1/(p f'(zeta)) = C(zeta)/H_p'(zeta) (the display before eq:Rsubset) and the
    product-of-derivatives identity above.
Q2  verifies (*) numerically on a rational symbol at a simple parameter.
Q3  runs (*) into a genuine internal confluence: at the rank-2 collision
    parameter of a symbol, with k = 3, two of the three selected
    roots coalesce, so every factor of eq:Asubset as printed is singular
    (f'(zeta) = 0) while (*) is finite and nonzero.  The naive amplitude at
    nearby parameters converges to the value (*) gives at z_0, and the
    difference quotients of (*) stay bounded through z_0 while those of an
    individual selected root blow up like a square root.  This is the step the
    referee says is missing: the representation is holomorphic in the
    coefficients, not merely finite at the collision.

sympy exact for Q1; mpmath at 60 digits for Q2 and Q3.
"""

import itertools

import mpmath as mp
import sympy as sp

mp.mp.dps = 60

FAIL = []


def check(name, cond, detail=""):
    print(f"  [{'ok' if cond else 'FAIL'}] {name}" + (f"  --  {detail}" if detail else ""))
    if not cond:
        FAIL.append(name)


t = sp.symbols("t")

# ================================================================= Q1  exact
print("=" * 74)
print("Q1  the resultant representation (*) as an exact identity")
print("=" * 74)

for k in (1, 2, 3, 4):
    zs = sp.symbols(f"z1:{k+1}")
    W = sp.prod([t - zv for zv in zs])
    # Generic monic outer factor and generic C, of small degree, with free coefficients.
    vc = sp.symbols("v0:3")
    cc = sp.symbols("c0:3")
    V = t**2 + vc[1] * t + vc[0]
    C = cc[2] * t**2 + cc[1] * t + cc[0]
    ell = sp.symbols("ell")
    H = sp.expand(ell * W * V)

    # (i)  prod_nu W'(zeta_nu) = (-1)^{k(k-1)/2} Delta^2
    Wp = sp.diff(W, t)
    lhs = sp.prod([Wp.subs(t, zv) for zv in zs])
    Delta2 = sp.prod([(zs[b] - zs[a]) ** 2 for a, b in itertools.combinations(range(k), 2)])
    rhs = (-1) ** (k * (k - 1) // 2) * Delta2
    check(
        f"k={k}: prod_nu W'(zeta_nu) = (-1)^(k(k-1)/2) Delta(zeta)^2",
        sp.simplify(sp.expand(lhs - rhs)) == 0,
    )

    # (ii) 1/(p f'(zeta)) = C(zeta)/H_p'(zeta) at a zero of H_p, with f = A/C,
    #      H_p = (1-p)C + pA.  Verified as an identity in p and the zero.
    pp, aa = sp.symbols("p a0:3")[0], sp.symbols("a0:3")
    A = aa[2] * t**2 + aa[1] * t + aa[0]
    Hp = sp.expand((1 - pp) * C + pp * A)
    f = A / C
    zeta = sp.symbols("zeta")
    # impose H_p(zeta) = 0 by solving for a0 and substituting
    sol = sp.solve(Hp.subs(t, zeta), aa[0])[0]
    e1 = sp.simplify(
        (1 / (pp * sp.diff(f, t).subs(t, zeta)) - C.subs(t, zeta) / sp.diff(Hp, t).subs(t, zeta))
        .subs(aa[0], sol)
    )
    check(f"k={k}: 1/(p f'(zeta)) = C(zeta)/H_p'(zeta) at a zero of H_p", sp.simplify(e1) == 0)

    # (iii) the representation (*) itself
    prodz = sp.prod(zs)
    A_S = (
        (-1) ** (k * (k + 1) // 2)
        * Delta2
        * sp.prod([zv ** (-k) * C.subs(t, zv) / sp.diff(H, t).subs(t, zv) for zv in zs])
    )
    ResWC = sp.resultant(W, C, t)
    ResWV = sp.resultant(W, V, t)
    A_res = (-1) ** k * prodz ** (-k) * ResWC / (ell**k * ResWV)
    check(
        f"k={k}: A_S = (-1)^k (prod zeta)^(-k) Res(W,C)/(l^k Res(W,V))",
        sp.simplify(sp.together(A_S - A_res)) == 0,
    )

# ============================================================ symbol machinery


class Symbol:
    def __init__(self, xs, ys):
        self.xs = [mp.mpf(v) for v in xs]
        self.ys = [mp.mpf(v) for v in ys]
        self.al = [1 / v for v in self.xs]
        self.be = [1 / v for v in self.ys]

    def f(self, u):
        n = mp.mpf(1)
        for a in self.al:
            n *= 1 - a * u
        d = mp.mpf(1)
        for b in self.be:
            d *= 1 + b * u
        return n / d

    def dlogf(self, u):
        s = mp.mpf(0)
        for a in self.al:
            s -= a / (1 - a * u)
        for b in self.be:
            s -= b / (1 + b * u)
        return s

    def _coeffs(self, rs, sign):
        c = [mp.mpf(1)]
        for r in rs:
            nc = [mp.mpf(0)] * (len(c) + 1)
            for i, ci in enumerate(c):
                nc[i] += ci
                nc[i + 1] += (sign * r) * ci
            c = nc
        return c

    def AC(self):
        return self._coeffs(self.al, -1), self._coeffs(self.be, +1)

    def H(self, z):
        ca, cc = self.AC()
        d = max(len(ca), len(cc))
        ca += [mp.mpf(0)] * (d - len(ca))
        cc += [mp.mpf(0)] * (d - len(cc))
        return [(1 - z) * cc[i] + z * ca[i] for i in range(d)]

    def roots(self, z):
        ch = self.H(z)
        while len(ch) > 1 and abs(ch[-1]) < mp.mpf(10) ** (-45):
            ch.pop()
        rs = mp.polyroots(list(reversed(ch)), maxsteps=500, extraprec=500)
        return sorted(rs, key=lambda r: abs(r))

    def crit(self, lo, hi):
        a, b = mp.mpf(lo), mp.mpf(hi)
        a += (b - a) * mp.mpf("1e-14")
        b -= (b - a) * mp.mpf("1e-14")
        ga = self.dlogf(a)
        for _ in range(400):
            m = (a + b) / 2
            if self.dlogf(m) * ga > 0:
                a = m
            else:
                b = m
        return (a + b) / 2


def polyval(c, u):
    """Horner on a low-order-first coefficient list."""
    v = mp.mpf(0)
    for ci in reversed(c):
        v = v * u + ci
    return v


def amplitude_naive(sym, z, k):
    """eq:Asubset for the modulus-minimal k-subset, as printed."""
    r = sym.roots(z)
    S = r[:k]
    Delta2 = mp.mpf(1)
    for a, b in itertools.combinations(range(k), 2):
        Delta2 *= (S[b] - S[a]) ** 2
    out = (-1) ** (k * (k + 1) // 2) * Delta2
    for zv in S:
        fp = mp.diff(sym.f, zv)
        out *= zv ** (-k) / (z * fp)
    return out


def amplitude_resultant(sym, z, k):
    """(*) evaluated from the packet factor W and the outer factor V."""
    r = sym.roots(z)
    S, O = r[:k], r[k:]
    ch = sym.H(z)
    while len(ch) > 1 and abs(ch[-1]) < mp.mpf(10) ** (-45):
        ch.pop()
    ell = ch[-1]
    ca, cc = sym.AC()
    ResWC = mp.mpf(1)
    for zv in S:
        ResWC *= polyval(cc, zv)
    ResWV = mp.mpf(1)
    for zv in S:
        v = mp.mpf(1)
        for w in O:
            v *= zv - w
        ResWV *= v
    prodz = mp.mpf(1)
    for zv in S:
        prodz *= zv
    return (-1) ** k * prodz ** (-k) * ResWC / (ell**k * ResWV)


# ================================================================ Q2  simple z
print()
print("=" * 74)
print("Q2  (*) at a simple parameter, k = 1, 2, 3")
print("=" * 74)

sym = Symbol([1, 2, 3, 5], [mp.mpf(3) / 2, mp.mpf(5) / 2, 4, 7])
for k in (1, 2, 3):
    for zv in (mp.mpf("0.3"), mp.mpf("0.62"), mp.mpf("1.4"), mp.mpf("-0.8")):
        an, ar = amplitude_naive(sym, zv, k), amplitude_resultant(sym, zv, k)
        rel = abs(an - ar) / abs(an)
        check(
            f"k={k} z={mp.nstr(zv,4)}: naive eq:Asubset = resultant form",
            rel < mp.mpf("1e-40"),
            f"rel.err = {mp.nstr(rel,4)}",
        )

# =========================================================== Q3  a confluence
print()
print("=" * 74)
print("Q3  (*) through an internal confluence: k = 3 at the rank-2 collision")
print("=" * 74)

k = 3
# The rank-2 collision.  Its radial rank is even, so by lem:switching-parity the
# parameter lies off [0,1] and hence off the odd locus Sigma_3: the collision is
# internal to the 3-packet and the packet stays separated from the outer roots,
# which is exactly the hypothesis of lem:app-higher-confluence-amplitude with
# m = 2.  (The rank-1 collision of this symbol will not do: p_{1,+} = 0.9902
# also lies inside the rank-3 band, so there |t_3| = |t_4|.)
tau2 = sym.crit(sym.xs[1], sym.xs[2])          # tau_{2,+} in (x_2, x_3)
z0 = 1 / (1 - sym.f(tau2))
r0 = sym.roots(z0)
print(f"    tau_(2,+) = {mp.nstr(tau2,15)}   z_0 = {mp.nstr(z0,20)}")
print(f"    |t_1..t_4| at z_0 = {[mp.nstr(abs(u),10) for u in r0[:4]]}")
check(
    "z_0 is a rank-2 collision internal to the selected 3-packet",
    not (0 <= z0 <= 1)
    and abs(r0[1] - r0[2]) < mp.mpf("1e-12") * abs(tau2)
    and abs(r0[1] - tau2) < mp.mpf("1e-12") * abs(tau2)
    and abs(r0[2]) < abs(r0[3]) * (1 - mp.mpf("1e-6")),
    "t_2 = t_3 = tau_(2,+) double, |t_3| < |t_4| so the 3-packet is separated",
)

fp_min = min(abs(mp.diff(sym.f, u)) for u in r0[:k])
A_res_0 = amplitude_resultant(sym, z0, k)
check(
    "every printed factor of eq:Asubset is singular at z_0, (*) is finite nonzero",
    fp_min < mp.mpf("1e-12") and mp.mpf("1e-30") < abs(A_res_0) < mp.mpf("1e30"),
    f"min|f'(zeta)| = {mp.nstr(fp_min,4)}   (*) = {mp.nstr(A_res_0,12)}",
)

print("    approach z_0 from off the collision:")
prev = None
for e in ("1e-6", "1e-8", "1e-10", "1e-12"):
    zz = z0 - mp.mpf(e)
    an, ar = amplitude_naive(sym, zz, k), amplitude_resultant(sym, zz, k)
    d = abs(an - A_res_0) / abs(A_res_0)
    print(
        f"      z_0 - {e}:  naive = {mp.nstr(an,10)}   |naive - (*)(z_0)|/|(*)| = {mp.nstr(d,4)}"
    )
    check(
        f"  naive = (*) at z_0 - {e}",
        abs(an - ar) / abs(an) < mp.mpf("1e-25"),
    )
    if prev is not None:
        check(f"  naive -> (*)(z_0) as z -> z_0 ({e})", d < prev)
    prev = d

# difference quotients: (*) is C^1 through z_0, an individual root is not
def dq(g, h):
    return (g(z0 + h) - g(z0 - h)) / (2 * h)


q_amp = [abs(dq(lambda u: amplitude_resultant(sym, u, k), mp.mpf(h))) for h in ("1e-6", "1e-8")]
# t_2 is one of the two colliding roots; its difference quotient is O(h^{-1/2}).
q_root = [abs(dq(lambda u: sym.roots(u)[1], mp.mpf(h))) for h in ("1e-6", "1e-8")]
check(
    "difference quotients of (*) stay bounded through z_0",
    q_amp[1] < 4 * q_amp[0] + 1,
    f"|D(*)| = {mp.nstr(q_amp[0],6)} -> {mp.nstr(q_amp[1],6)}",
)
check(
    "difference quotients of a colliding selected root blow up (square-root branch)",
    q_root[1] > 5 * q_root[0],
    f"|D t_2| = {mp.nstr(q_root[0],6)} -> {mp.nstr(q_root[1],6)}",
)

# the two nonvanishing conditions the representation needs
r0k, r0o = r0[:k], r0[k:]
ca, cc = sym.AC()
ResWC = mp.mpf(1)
for zv in r0k:
    ResWC *= polyval(cc, zv)
ResWV = mp.mpf(1)
for zv in r0k:
    v = mp.mpf(1)
    for w in r0o:
        v *= zv - w
    ResWV *= v
check(
    "Res(W,C) != 0 at z_0 (no selected root is a pole of f)",
    abs(ResWC) > mp.mpf("1e-20"),
    f"Res(W,C) = {mp.nstr(ResWC,10)}",
)
check(
    "Res(W,V) != 0 at z_0 (no selected root meets an outer root: z_0 not in Sigma_k)",
    abs(ResWV) > mp.mpf("1e-20"),
    f"Res(W,V) = {mp.nstr(ResWV,10)}",
)

print()
if FAIL:
    print(f"FAILURES: {FAIL}")
    raise SystemExit(1)
print("ALL ASSERTIONS PASSED.")
