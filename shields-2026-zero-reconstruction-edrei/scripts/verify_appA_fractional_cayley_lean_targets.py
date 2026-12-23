r"""Paper appendix A, prop:app-no-finite and eq:app-fractional-Cayley -- the
statements formalized in Lean.

Independent of verify_appA_fractional_cayley.py: that script works numerically in
mpmath from the closed-form density; every quantity here is exact rational or
symbolic, and the coefficient sequence is rebuilt from the ODE recurrence rather
than from a series expansion, so the closed forms are targets rather than inputs.

Checks, in the order the Lean module proves them:

  (1) The ODE (1 - z^2) D_a' = 2a D_a for D_a(z) = ((1+z)/(1-z))^a, and the
      recurrence n d_n = 2a d_{n-1} + (n-2) d_{n-2} it is equivalent to.
      Cross-checked against the generalized-binomial convolution.
  (2) The six exact values d_0..d_5 at a = 11/10, and
      det([d_{2+j-i}(a)]_{i,j=0}^3 + q S_4^2) = 847(10847q^2 - 23318q + 10847)/125000000,
      negative at q = 1.
  (3) The normalized germ Dhat_a(z) = ((1+z/(2a))/(1-z/(2a)))^a: dhat_1 = 1, the
      exact shape of dhat_n as a polynomial in s = 1/(4a^2) of degree floor((n-1)/2),
      and Dhat_1(z) = (1+z/2)/(1-z/2).
  (4) Xi_a as the compositional inverse of 1 - Dhat_a(-u), the closed form
      eq:app-Ma for M_a = w Xi_a'/Xi_a, and the a = 1 specialization.
  (5) The density denominator identity 1 - 2r^2 cos 2t + r^4 = |1 - r^2 e^{2it}|^2
      = (1-r^2)^2 + 4 r^2 sin^2 t, its zero set, and strict positivity of
      eq:app-fractional-density on (0,1) for a > 1.
"""

from fractions import Fraction

import sympy as sp

a, q, z, w, u, r, th, x = sp.symbols('a q z w u r theta x')

FAIL = []


def check(name, cond, detail=""):
    print(("PASS " if cond else "FAIL ") + name + ("   " + detail if detail else ""))
    if not cond:
        FAIL.append(name)


# ------------------------------------------------------------------ (1) the ODE
D = ((1 + z) / (1 - z)) ** a
check("eq: (1-z^2) D_a' = 2a D_a",
      sp.simplify((1 - z ** 2) * sp.diff(D, z) - 2 * a * D) == 0)


def d_rec(av, N):
    """d_0..d_N from n d_n = 2a d_{n-1} + (n-2) d_{n-2}, d_0 = 1, d_{-1} = 0."""
    d = [sp.Integer(1), 2 * av]
    for n in range(2, N + 1):
        d.append(sp.simplify((2 * av * d[n - 1] + (n - 2) * d[n - 2]) / n))
    return d[:N + 1]


ser = sp.series(D, z, 0, 8).removeO()
d_ser = [sp.simplify(sp.expand(ser).coeff(z, n)) for n in range(8)]
d_ode = d_rec(a, 7)
check("recurrence reproduces the Taylor coefficients of D_a",
      all(sp.simplify(d_ser[n] - d_ode[n]) == 0 for n in range(8)))


def d_conv(av, m):
    """Generalized-binomial convolution: [z^m] (1+z)^a (1-z)^{-a}."""
    tot = Fraction(0)
    for k in range(m + 1):
        ck = Fraction(1)
        for i in range(k):
            ck *= Fraction(av) - i
        ck /= Fraction(sp.factorial(k))
        cm = Fraction(1)
        for i in range(m - k):
            cm *= Fraction(av) + i
        cm /= Fraction(sp.factorial(m - k))
        tot += ck * cm
    return tot


A0 = Fraction(11, 10)
check("convolution route agrees with the recurrence at a = 11/10",
      all(sp.Rational(d_conv(A0, m)) == sp.nsimplify(d_ode[m].subs(a, sp.Rational(11, 10)))
          for m in range(8)))

# --------------------------------------------- (2) a = 11/10 and the determinant
d11 = [sp.nsimplify(sp.simplify(v.subs(a, sp.Rational(11, 10)))) for v in d_ode]
want = [sp.Integer(1), sp.Rational(11, 5), sp.Rational(121, 50), sp.Rational(627, 250),
        sp.Rational(12947, 5000), sp.Rational(330517, 125000)]
check("d_0..d_5 at a = 11/10", d11[:6] == want, str(d11[:6]))


def block(dv, n, kshift, qv):
    """[d_{kshift+j-i}]_{i,j=0}^{n-1} + q S_n^kshift, S_n the nilpotent lower shift."""
    def dd(m):
        return dv[m] if 0 <= m < len(dv) else sp.Integer(0)
    return sp.Matrix(n, n, lambda i, j: dd(kshift + j - i)
                     + (qv if i == j + kshift else sp.Integer(0)))


det4 = sp.expand(sp.factor(block(d11, 4, 2, q).det()))
target = sp.expand(sp.Rational(847, 125000000) * (10847 * q ** 2 - 23318 * q + 10847))
check("det(T_{4,2}^{(11/10)} + q S_4^2) equals the printed polynomial",
      sp.simplify(det4 - target) == 0, str(sp.factor(det4)))
check("the determinant is negative at q = 1",
      sp.nsimplify(det4.subs(q, 1)) == sp.Rational(-171941, 15625000)
      and det4.subs(q, 1) < 0, str(sp.nsimplify(det4.subs(q, 1))))

# ------------------------------------------------ (3) the normalized germ Dhat_a
Dhat = ((1 + z / (2 * a)) / (1 - z / (2 * a))) ** a
sh = sp.series(Dhat, z, 0, 7).removeO()
dhat = [sp.simplify(sp.expand(sh).coeff(z, n)) for n in range(7)]
check("dhat_0 = 1", sp.simplify(dhat[0] - 1) == 0)
check("dhat_1 = 1", sp.simplify(dhat[1] - 1) == 0, str(dhat[1]))
check("dhat_n = d_n / (2a)^n",
      all(sp.simplify(dhat[n] - d_ode[n] / (2 * a) ** n) == 0 for n in range(7)))

# dhat_n is a polynomial of degree floor((n-1)/2) in s = 1/(4a^2) for n >= 1, and is
# NOT a polynomial in a
s = sp.Symbol('s', positive=True)
dhat_s = [sp.simplify(sp.expand(sp.simplify(dd.subs(a, 1 / (2 * sp.sqrt(s)))))) for dd in dhat]
for n, e in enumerate(dhat_s):
    deg = 0 if n == 0 else (n - 1) // 2
    check(f"dhat_{n} is a polynomial in s = 1/(4a^2) of degree {deg}",
          sp.Poly(sp.expand(e), s).total_degree() == deg, f"dhat_{n} = {sp.factor(e)}")
print("   dhat_n in s = 1/(4a^2):",
      [sp.expand(e) for e in dhat_s])
print("   dhat_n in a          :", [sp.factor(sp.expand(e)) for e in dhat])

# the recurrence the reparametrization satisfies: (n+2) dhat_{n+2} = dhat_{n+1} + n s dhat_n
check("(n+2) dhat_{n+2} = dhat_{n+1} + n s dhat_n",
      all(sp.simplify((n + 2) * dhat_s[n + 2] - dhat_s[n + 1] - n * s * dhat_s[n]) == 0
          for n in range(5)))

check("Dhat_1(z) = (1+z/2)/(1-z/2)",
      sp.simplify(Dhat.subs(a, 1) - (1 + z / 2) / (1 - z / 2)) == 0)
check("d_n(1) = 2 for n >= 1",
      all(sp.simplify(d_ode[n].subs(a, 1) - 2) == 0 for n in range(1, 8)))
check("(1 - z) D_1(z) = 1 + z",
      sp.simplify((1 - z) * D.subs(a, 1) - (1 + z)) == 0)

# --------------------------------------------------- (4) Xi_a, M_a, and a = 1
Xi = 2 * a * (1 - (1 - w) ** (1 / a)) / (1 + (1 - w) ** (1 / a))
# eta = 1 - Dhat_a(-u) is the series Xi_a inverts.  Compared as formal series in
# the variable with a symbolic: (X^a)^(1/a) is not simplifiable without a branch.
NORD = 7
eta_s = sp.expand(sp.series(1 - Dhat.subs(z, -u), u, 0, NORD).removeO())
Xi_s = sp.expand(sp.series(Xi, w, 0, NORD).removeO())
comp = sp.expand(sp.series(Xi_s.subs(w, eta_s), u, 0, NORD).removeO())
check("Xi_a(1 - Dhat_a(-u)) = u",
      all(sp.simplify(comp.coeff(u, n) - (1 if n == 1 else 0)) == 0 for n in range(NORD)),
      str(sp.simplify(comp)))
comp2 = sp.expand(sp.series(eta_s.subs(u, Xi_s), w, 0, NORD).removeO())
check("1 - Dhat_a(-Xi_a(w)) = w",
      all(sp.simplify(comp2.coeff(w, n) - (1 if n == 1 else 0)) == 0 for n in range(NORD)),
      str(sp.simplify(comp2)))
check("Xi_a'(0) = 1, so the reflected symbol has derivative -1 at the origin",
      sp.simplify(Xi_s.coeff(w, 1) - 1) == 0)

Ma = sp.simplify(w * sp.diff(Xi, w) / Xi)
Ma_closed = 2 * w * (1 - w) ** (1 / a) / (a * (1 - w) * (1 - (1 - w) ** (2 / a)))
check("eq:app-Ma closed form",
      sp.simplify(sp.powsimp(Ma - Ma_closed, force=True)) == 0, str(Ma))
# multiplicative form, free of division: a(1-w)(1-(1-w)^{2/a}) M_a = 2 w (1-w)^{1/a}
check("eq:app-Ma, multiplicative form",
      sp.simplify(sp.powsimp(
          a * (1 - w) * (1 - (1 - w) ** (2 / a)) * Ma_closed - 2 * w * (1 - w) ** (1 / a),
          force=True)) == 0)

check("a = 1: Xi_1(w) = w/(1 - w/2)",
      sp.simplify(Xi.subs(a, 1) - w / (1 - w / 2)) == 0, str(sp.simplify(Xi.subs(a, 1))))
check("a = 1: M_1(w) = 1/(1 - w/2)",
      sp.simplify(Ma_closed.subs(a, 1) - 1 / (1 - w / 2)) == 0,
      str(sp.simplify(Ma_closed.subs(a, 1))))
# M_1 is the moment transform of the Bernoulli(1/2)-type law: m_n = 2^{-n}
m1_ser = sp.series(Ma_closed.subs(a, 1), w, 0, 6).removeO()
check("a = 1: M_1 has moments m_n = 2^{-n}",
      all(sp.simplify(sp.expand(m1_ser).coeff(w, n) - sp.Rational(1, 2) ** n) == 0
          for n in range(6)))

# ------------------------------------------------------------ (5) the density
den = 1 - 2 * r ** 2 * sp.cos(2 * th) + r ** 4
check("1 - 2r^2 cos 2t + r^4 = (1-r^2)^2 + 4 r^2 sin^2 t",
      sp.simplify(den - ((1 - r ** 2) ** 2 + 4 * r ** 2 * sp.sin(th) ** 2)) == 0)
rr, tt = sp.symbols('rr tt', real=True)
zc = 1 - rr ** 2 * sp.exp(2 * sp.I * tt)
normsq = sp.expand(sp.simplify(sp.re(sp.expand_complex(zc)) ** 2
                               + sp.im(sp.expand_complex(zc)) ** 2))
check("1 - 2r^2 cos 2t + r^4 = |1 - r^2 e^{2it}|^2",
      sp.simplify(normsq - den.subs({r: rr, th: tt})) == 0, str(normsq))
# zero set: for r > 0 the sum of squares vanishes iff r = 1 and sin t = 0
check("zero set of the denominator is r = 1, sin t = 0",
      sp.simplify(den.subs({r: 1, th: 0})) == 0
      and sp.simplify(den.subs({r: 1, th: sp.pi})) == 0
      and all(sp.simplify(den.subs({r: 1, th: t0})) > 0
              for t0 in [sp.pi / 2, sp.pi / 3, sp.Rational(1, 7)])
      and all(sp.simplify(den.subs({r: r0, th: 0})) > 0
              for r0 in [sp.Rational(1, 2), 2, sp.Rational(3, 2)]))

# strict positivity of eq:app-fractional-density on (0,1) for a > 1, sampled exactly
def density(av, xv):
    av, xv = sp.nsimplify(av), sp.nsimplify(xv)
    rr = ((1 - xv) / xv) ** (1 / av)
    tt = sp.pi / av
    num = 2 * rr * (1 + rr ** 2) * sp.sin(tt)
    dn = sp.pi * av * xv * (1 - xv) * (1 - 2 * rr ** 2 * sp.cos(2 * tt) + rr ** 4)
    return sp.simplify(num / dn)


bad = []
for av in [sp.Rational(11, 10), sp.Rational(3, 2), 2, sp.Rational(5, 2), 3,
           sp.Rational(7, 2), 10]:
    for xv in [sp.Rational(1, 100), sp.Rational(1, 4), sp.Rational(1, 2),
               sp.Rational(3, 4), sp.Rational(99, 100)]:
        if sp.N(density(av, xv)) <= 0:
            bad.append((av, xv))
check("eq:app-fractional-density > 0 on (0,1) for a > 1", bad == [], str(bad))
check("0 < pi/a < pi for a > 1",
      all(0 < sp.N(sp.pi / av) < sp.N(sp.pi)
          for av in [sp.Rational(11, 10), 2, sp.Rational(5, 2), 100]))

print()
if FAIL:
    print("FAILURES:")
    for f in FAIL:
        print("  ", f)
    raise SystemExit(1)
print("ALL PASS")
