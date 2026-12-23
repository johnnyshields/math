r"""Pre-formalization check of lem:reflection-duality and eq:Pnk-reflection.

Fixes the exact statements EdreiRecon/Reflection.lean proves, in the division-free
form Lean uses, and pins their signs numerically before any of them is formalized.

Everything is an identity of formal power series over Q[p], computed by recursion
from the defining relation F_p (1 - p h) = 1 -- no geometric-series accumulation and
no alpha/beta bookkeeping, so this is independent of verify_reflection_duality.py.

Objects.  h = 1 - f with h(0) = 0; F_p = 1/(1 - p h) = sum_n B_n(p) t^n;
G_p = h F_p, so that B_n = p G_n for n >= 1 (this is the exactness of the division
in Q_n = B_n/(p d_1^n));  h^vee = 1 - 1/f(-t), computed by inverting the series of
f(-t) rather than by swapping the Edrei parameters.

Checked:

  A  the two intermediate series identities of the paper's proof,
       p f F_p = 1 - (1-p) F_p           and     F^vee_{1-p}(t) = f(-t) F_p(-t);
  B  the division-free strengthening  G^vee_{1-p}(t) = -G_p(-t), from which
     eq:Bn-reflection follows by multiplying by p, and which is what the
     Q_n half of lem:reflection-duality needs (the paper divides by p and by
     (1-p) to get there);
  C  eq:Bn-reflection itself, in cleared form and evaluated at rational p;
  D  d_1^vee = d_1, and that reflection is an involution;
  E  eq:Pnk-reflection, with the sign exponent MEASURED rather than assumed, at
     (n,k) = (2,1), (3,1), (3,2), (4,2), (4,3);
  F  the moment action m_l -> sum_q (-1)^q C(l,q) m_q of cor:tau-duality: an
     involution on arbitrary sequences, agreeing with m1refl, m2refl at l = 1, 2;
  G  the zero correspondence: the roots of G^vee_n are the reflections 1 - rho of
     the roots of G_n, with multiplicity, and likewise for P_{n,k}.
"""

import sympy as sp

FAILURES = []


def check(name, cond, detail=""):
    print(f"  [{'ok  ' if cond else 'FAIL'}] {name}" + (f"   {detail}" if detail else ""))
    if not cond:
        FAILURES.append(name)


t, p = sp.symbols("t p")
N = 10  # series truncation order


def coeffs(expr, order=N):
    """Taylor coefficients of expr in t, indices 0..order."""
    s = sp.series(expr, t, 0, order + 1).removeO()
    s = sp.expand(s)
    return [sp.expand(s.coeff(t, i)) for i in range(order + 1)]


def mul(a, b):
    return [sp.expand(sum(a[i] * b[n - i] for i in range(n + 1))) for n in range(len(a))]


def inv_series(a):
    """1/a for a series with a[0] = 1."""
    assert sp.simplify(a[0] - 1) == 0
    out = [sp.Integer(1)] + [sp.Integer(0)] * (len(a) - 1)
    for n in range(1, len(a)):
        out[n] = sp.expand(-sum(a[j] * out[n - j] for j in range(1, n + 1)))
    return out


def negate_arg(a):
    """a(-t)."""
    return [sp.expand((-1) ** n * a[n]) for n in range(len(a))]


def pencil(h):
    """F_p and G_p = h F_p from F = 1 + p h F, by recursion on the defining relation."""
    F = [sp.Integer(1)] + [sp.Integer(0)] * (len(h) - 1)
    G = [sp.Integer(0)] * len(h)
    for n in range(1, len(h)):
        G[n] = sp.expand(sum(h[j] * F[n - j] for j in range(1, n + 1)))
        F[n] = sp.expand(p * G[n])
    return F, G


def reflect(h):
    """h^vee = 1 - 1/f(-t) with f = 1 - h."""
    f = [sp.Integer(1) - h[0]] + [sp.expand(-h[n]) for n in range(1, len(h))]
    fv = inv_series(negate_arg(f))
    return [sp.expand(-fv[0] + 1)] + [sp.expand(-fv[n]) for n in range(1, len(h))]


def at_reflected_p(a):
    """Substitute p -> 1-p, coefficientwise."""
    return [sp.expand(x.subs(p, 1 - p)) for x in a]


SYMBOLS = {
    "f = 1 - t": 1 - t,
    "f = (1-t)/((1+t)(1+2t))": (1 - t) / ((1 + t) * (1 + 2 * t)),
    "f = (1-t)(1-3t)/(1+2t)": (1 - t) * (1 - 3 * t) / (1 + 2 * t),
    "f = e^{-t/2}(1-t)/(1+3t)": sp.exp(-t / 2) * (1 - t) / (1 + 3 * t),
}

print("\nA. the two intermediate series identities of the proof of lem:reflection-duality")
for tag, fexpr in SYMBOLS.items():
    h = coeffs(1 - fexpr)
    f = coeffs(fexpr)
    F, G = pencil(h)
    hv = reflect(h)
    Fv, Gv = pencil(hv)
    Fv_at = at_reflected_p(Fv)

    lhs = [sp.expand(p * x) for x in mul(f, F)]
    rhs = [sp.expand((1 if n == 0 else 0) - (1 - p) * F[n]) for n in range(N + 1)]
    check(f"{tag}:  p f F_p = 1 - (1-p) F_p",
          all(sp.simplify(lhs[n] - rhs[n]) == 0 for n in range(N + 1)))

    rhs2 = negate_arg(mul(f, F))
    check(f"{tag}:  F^vee_{{1-p}}(t) = f(-t) F_p(-t)",
          all(sp.simplify(Fv_at[n] - rhs2[n]) == 0 for n in range(N + 1)))

print("\nB. the division-free strengthening:  G^vee_{1-p}(t) = -G_p(-t),  G = h F_p")
for tag, fexpr in SYMBOLS.items():
    h = coeffs(1 - fexpr)
    _, G = pencil(h)
    hv = reflect(h)
    _, Gv = pencil(hv)
    Gv_at = at_reflected_p(Gv)
    tgt = [sp.expand(-x) for x in negate_arg(G)]
    check(f"{tag}:  holds for n = 0..{N}",
          all(sp.simplify(Gv_at[n] - tgt[n]) == 0 for n in range(N + 1)))

print("\nC. eq:Bn-reflection:  p B^vee_n(1-p) = (-1)^{n+1} (1-p) B_n(p),  n >= 1")
for tag, fexpr in SYMBOLS.items():
    h = coeffs(1 - fexpr)
    F, G = pencil(h)
    hv = reflect(h)
    Fv, _ = pencil(hv)
    Fv_at = at_reflected_p(Fv)
    ok = all(sp.simplify(sp.expand(p * Fv_at[n])
                         - sp.expand((-1) ** (n + 1) * (1 - p) * F[n])) == 0
             for n in range(1, N + 1))
    div = all(sp.simplify(F[n] - p * G[n]) == 0 for n in range(1, N + 1))
    check(f"{tag}:  n = 1..{N}", ok and div, "and p | B_n on the nose (B_n = p G_n)")

print("\n   the numbers, for f(t) = (1-t)/((1+t)(1+2t))  (paper's witness symbol)")
h = coeffs(1 - SYMBOLS["f = (1-t)/((1+t)(1+2t))"])
F, G = pencil(h)
Fv, Gv = pencil(reflect(h))
for n in range(1, 5):
    print(f"     B_{n}(p) = {sp.factor(F[n])}")
    print(f"     B^vee_{n}(p) = {sp.factor(Fv[n])}")
for pv in [sp.Rational(1, 3), sp.Rational(3, 5)]:
    for n in range(1, 5):
        L = sp.nsimplify(Fv[n].subs(p, 1 - pv))
        R = sp.nsimplify((-1) ** (n + 1) * (1 - pv) / pv * F[n].subs(p, pv))
        check(f"     p={pv}, n={n}:  B^vee_n(1-p) = {L}", sp.simplify(L - R) == 0,
              f"(-1)^(n+1)((1-p)/p)B_n(p) = {R}")

print("\nD. d_1^vee = d_1, and the reflection is an involution")
for tag, fexpr in SYMBOLS.items():
    h = coeffs(1 - fexpr)
    hv = reflect(h)
    hvv = reflect(hv)
    check(f"{tag}:  d_1^vee = d_1 = {h[1]}", sp.simplify(hv[1] - h[1]) == 0)
    check(f"{tag}:  h^vee(0) = 0 and (h^vee)^vee = h",
          sp.simplify(hv[0]) == 0 and all(sp.simplify(hvv[n] - h[n]) == 0
                                          for n in range(N + 1)))

print("\nE. eq:Pnk-reflection, with the sign MEASURED")


def staircase(B, n, k):
    """D_{n,k} = det[B_{n-i+j}]_{i,j=1}^k  (dual Jacobi-Trudi form of eq:candD)."""
    return sp.expand(sp.Matrix(k, k, lambda i, j: B[n - (i + 1) + (j + 1)]).det())


PAIRS = [(2, 1), (3, 1), (3, 2), (4, 2), (4, 3)]
for tag, fexpr in SYMBOLS.items():
    h = coeffs(1 - fexpr)
    F, G = pencil(h)
    hv = reflect(h)
    Fv, Gv = pencil(hv)
    Gv_at = at_reflected_p(Gv)
    for (n, k) in PAIRS:
        # P_{n,k} = det[G_{n-i+j}] is D_{n,k}/p^k with the division already done
        Pf = staircase(G, n, k)
        Pv = staircase(Gv_at, n, k)
        Df = staircase(F, n, k)
        check(f"{tag}: (n,k)=({n},{k})  D_{{n,k}} = p^k P_{{n,k}} exactly",
              sp.simplify(Df - p ** k * Pf) == 0)
        if sp.simplify(Pf) == 0:
            print(f"        (n,k)=({n},{k}) degenerate for this symbol, sign not testable")
            continue
        ratio = sp.simplify(sp.cancel(Pv / Pf))
        check(f"{tag}: (n,k)=({n},{k})  P^vee(1-p)/P(p) = {ratio}, "
              f"paper says (-1)^(k(n+1)) = {(-1) ** (k * (n + 1))}",
              sp.simplify(ratio - (-1) ** (k * (n + 1))) == 0)

print("\nF. cor:tau-duality at moment level:  m_l -> sum_{q<=l} (-1)^q C(l,q) m_q")
m = sp.symbols("m0:8")


def mrefl(seq, l):
    return sp.expand(sum((-1) ** q * sp.binomial(l, q) * seq[q] for q in range(l + 1)))


seq = list(m)
ref = [mrefl(seq, l) for l in range(8)]
ref2 = [mrefl(ref, l) for l in range(8)]
check("involution on an arbitrary sequence, l = 0..7 (no m_0 = 1 needed)",
      all(sp.simplify(ref2[l] - seq[l]) == 0 for l in range(8)))
one = [sp.Integer(1)] + list(m[1:])
r1 = mrefl(one, 1)
r2 = mrefl(one, 2)
check(f"l = 1 reproduces m1refl:  {r1}", sp.simplify(r1 - (1 - m[1])) == 0)
check(f"l = 2 reproduces m2refl:  {r2}", sp.simplify(r2 - (1 - 2 * m[1] + m[2])) == 0)

print("\nG. zero correspondence:  roots(G^vee_n) = {1 - rho : rho in roots(G_n)}")


def monic(expr):
    """expr as a monic polynomial in p, or None if it is a nonzero constant."""
    poly = sp.Poly(sp.expand(sp.cancel(expr)), p)
    if poly.degree() < 1:
        return None
    return sp.expand(poly.as_expr() / poly.LC())


def roots_reflect(A, B):
    """roots(A) = {1 - rho : rho in roots(B)} with multiplicity, tested exactly.

    Writing d = deg A, the multiset statement is equivalent to the polynomial identity
    monic(A)(p) = (-1)^d monic(B)(1-p), since both sides are the monic polynomial with
    the asserted root multiset.  No root is extracted, so a repeated root -- which
    defeats numerical root finding -- costs nothing.
    """
    mA, mB = monic(A), monic(B)
    if mA is None or mB is None:
        return mA is None and mB is None
    d = sp.Poly(mA, p).degree()
    if d != sp.Poly(mB, p).degree():
        return False
    return sp.simplify(sp.expand(mA - (-1) ** d * mB.subs(p, 1 - p))) == 0


def root_report(expr):
    poly = sp.Poly(sp.expand(sp.cancel(expr)), p)
    if poly.degree() < 1:
        return "no zeros"
    rs = sp.roots(poly)
    if sum(rs.values()) != poly.degree():
        return f"degree {poly.degree()}, not solvable in radicals by sp.roots"
    return ", ".join(f"{sp.nsimplify(r)}" + (f" (x{m})" if m > 1 else "")
                     for r, m in rs.items())


for tag, fexpr in SYMBOLS.items():
    h = coeffs(1 - fexpr)
    _, G = pencil(h)
    _, Gv = pencil(reflect(h))
    for n in range(1, 5):
        if sp.simplify(G[n]) == 0:
            continue
        check(f"{tag}: n={n}  roots(B^vee_n/p) = 1 - roots(B_n/p)",
              roots_reflect(Gv[n], G[n]),
              f"zeros of B_n/p: {root_report(G[n])}")
    for (n, k) in PAIRS:
        Pf = staircase(G, n, k)
        Pv = staircase(Gv, n, k)
        if sp.simplify(Pf) == 0:
            continue
        check(f"{tag}: (n,k)=({n},{k})  roots(P^vee) = 1 - roots(P)",
              roots_reflect(Pv, Pf), f"zeros of P_{{n,k}}: {root_report(Pf)}")

print()
if FAILURES:
    raise SystemExit("FAILURES: " + "; ".join(FAILURES))
print("ALL PASS")
