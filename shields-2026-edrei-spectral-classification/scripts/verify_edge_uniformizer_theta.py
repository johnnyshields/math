r"""Paper section 9 (Generic bi-infinite bands and two sinc edges) -- lem:edge-normal-form.

The `u -> theta` change of coordinate, to second order.  `verify_edge_third_derivative.py`
establishes the cubic coefficient of eq:edge-uniformizer in the MORSE coordinate,

    a_morse = -tau psi''(0)/(2 psi'(0)^2)    (= tau f'''(tau)/(6 f''(tau))),

and this script checks that a_morse really is the theta^2 Taylor coefficient of t_+/tau,
which is what eq:edge-uniformizer asserts.  Five claims, all exact (sympy series):

(1) branchDeriv_eq.  With  exp(Lg(u)) = Rin(p(u)) psi(u),  p even in u, Rin(p(0)) != 0,
        Lg'(0) = psi'(0)/tau.
    The 𝔯_I factor drops out because p is even, so p'(0) = 0.

(2) edgeTheta.  theta(u) = (Lg(u) - Lg(-u))/(2i) is odd, theta(0) = 0, and
        theta'(0) = Lg'(0)/i = psi'(0)/(i tau).
    Oddness is exact, not to leading order, so theta''(0) = 0.

(3) The local inverse eta = theta^{-1} satisfies
        eta'(0)  = i tau/psi'(0),
        eta''(0) = 0,
    the second because theta''(0) = 0 and eta'' = -theta''(eta) eta'^3.

(4) T(theta) = psi(eta(theta)) is t_+ as a function of theta, and
        T'(0)  = psi'(0) eta'(0)  = i tau,
        T''(0) = psi''(0) eta'(0)^2 + psi'(0) eta''(0) = psi''(0) eta'(0)^2.
    The first is the normalization of eq:edge-theta: the linear coefficient of t_+/tau in
    theta is exactly i, whatever Lg'(0) was.

(5) Hence the theta^2 coefficient of T/tau is
        T''(0)/(2 tau) = -tau psi''(0)/(2 psi'(0)^2) = a_morse,
    which is eq:edge-uniformizer's `a`.

Also checked, as the smallest concrete instance: a symbol-free numerical instantiation with
psi(u) = tau e^{u}, so that psi'(0) = tau, psi''(0) = tau, and a_morse = -1/2; the series
route must reproduce that.

All generic: psi, p and Rin carry symbolic coefficients, so nothing is special to a
particular symbol.  Every claim is an assert.
"""

import sympy as sp

u, th = sp.symbols('u theta')
tau = sp.symbols('tau', nonzero=True)
p1, p2, p3, p4 = sp.symbols('p1 p2 p3 p4')          # psi(u) = tau + p1 u + p2 u^2 + ...
q2, q4 = sp.symbols('q2 q4')                        # p(u) = pstar + q2 u^2 + q4 u^4
pstar = sp.symbols('pstar')
r0, r1, r2 = sp.symbols('r0 r1 r2', nonzero=True)   # Rin about pstar

N = 6                                               # series order in u

psi = tau + p1 * u + p2 * u ** 2 + p3 * u ** 3 + p4 * u ** 4
pfun = pstar + q2 * u ** 2 + q4 * u ** 4
Rin = lambda x: r0 + r1 * (x - pstar) + r2 * (x - pstar) ** 2

# ---------------------------------------------------------------------------
# (1) Lg'(0) = psi'(0)/tau
# ---------------------------------------------------------------------------
prod = sp.expand(Rin(pfun) * psi)
Lg = sp.series(sp.log(prod), u, 0, N).removeO()
Lg = sp.expand(sp.simplify(Lg))

Lg_prime_0 = sp.simplify(sp.diff(Lg, u).subs(u, 0))
assert sp.simplify(Lg_prime_0 - p1 / tau) == 0, Lg_prime_0
# p is even, so p'(0) = 0 and the inner factor contributes nothing linear
assert sp.diff(pfun, u).subs(u, 0) == 0

print("(1) branchDeriv_eq: Lg'(0) = psi'(0)/tau  -- OK")

# ---------------------------------------------------------------------------
# (2) theta odd, theta'(0) = Lg'(0)/i, theta''(0) = 0
# ---------------------------------------------------------------------------
I = sp.I
theta = sp.expand((Lg - Lg.subs(u, -u)) / (2 * I))
theta = sp.expand(sp.simplify(theta))

assert sp.simplify(sp.expand(theta.subs(u, -u) + theta)) == 0, "theta not odd"
assert sp.simplify(theta.subs(u, 0)) == 0
th1 = sp.simplify(sp.diff(theta, u).subs(u, 0))
assert sp.simplify(th1 - Lg_prime_0 / I) == 0, th1
assert sp.simplify(th1 - p1 / (I * tau)) == 0, th1
th2 = sp.simplify(sp.diff(theta, u, 2).subs(u, 0))
assert th2 == 0, ("theta''(0)", th2)

print("(2) edgeTheta: odd, theta'(0) = Lg'(0)/i, theta''(0) = 0  -- OK")

# ---------------------------------------------------------------------------
# (3) the local inverse eta
# ---------------------------------------------------------------------------
# series reversion: eta(th) = e1 th + e2 th^2 + e3 th^3, solved from theta(eta(th)) = th
e1, e2, e3 = sp.symbols('e1 e2 e3')
eta = e1 * th + e2 * th ** 2 + e3 * th ** 3
comp = sp.series(theta.subs(u, eta), th, 0, 4).removeO()
comp = sp.expand(comp)
eqs = [sp.simplify(sp.expand(comp).coeff(th, k) - (1 if k == 1 else 0)) for k in (1, 2, 3)]
sol = sp.solve(eqs, [e1, e2, e3], dict=True)
assert sol, "series reversion failed"
sol = sol[0]

eta1 = sp.simplify(sol[e1])
eta2 = sp.simplify(sol[e2])
assert sp.simplify(eta1 - I * tau / p1) == 0, ("eta'(0)", eta1)
# eta'' (0) = 2 * e2
assert sp.simplify(eta2) == 0, ("eta''(0)/2", eta2)
# and eta is odd where it is determined
assert sp.simplify(eta1 - 1 / th1) == 0

print("(3) local inverse: eta'(0) = i tau/psi'(0), eta''(0) = 0  -- OK")

# ---------------------------------------------------------------------------
# (4)-(5) T = psi o eta, and its theta^2 coefficient
# ---------------------------------------------------------------------------
eta_sol = eta.subs(sol)
T = sp.series(psi.subs(u, eta_sol), th, 0, 4).removeO()
T = sp.expand(sp.simplify(T))

T0 = sp.simplify(T.subs(th, 0))
T1 = sp.simplify(sp.diff(T, th).subs(th, 0))
T2 = sp.simplify(sp.diff(T, th, 2).subs(th, 0))

assert sp.simplify(T0 - tau) == 0, T0
assert sp.simplify(T1 - I * tau) == 0, ("T'(0)", T1)

# the composition rule, with eta''(0) = 0
psi1, psi2 = p1, 2 * p2                       # psi'(0), psi''(0)
assert sp.simplify(T2 - psi2 * eta1 ** 2) == 0, ("T''(0)", T2)

a_theta = sp.simplify(T2 / (2 * tau))
a_morse = sp.simplify(-tau * psi2 / (2 * psi1 ** 2))
assert sp.simplify(a_theta - a_morse) == 0, ("a", a_theta, a_morse)

print("(4) T'(0) = i tau  and  T''(0) = psi''(0) eta'(0)^2  -- OK")
print("(5) theta^2 coefficient of t_+/tau = -tau psi''(0)/(2 psi'(0)^2)  -- OK")

# ---------------------------------------------------------------------------
# smallest concrete instance: psi(u) = tau e^u
# ---------------------------------------------------------------------------
subs_small = {p1: tau, p2: tau / 2, p3: tau / 6, p4: tau / 24,
              q2: 0, q4: 0, r1: 0, r2: 0}
a_small = sp.simplify(a_theta.subs(subs_small))
assert sp.simplify(a_small - sp.Rational(-1, 2)) == 0, a_small
# and directly: -tau * (tau) / (2 * tau^2) = -1/2
assert sp.simplify(sp.Rational(-1, 2) - (-tau * tau / (2 * tau ** 2))) == 0

print("smallest instance psi(u) = tau e^u: a = -1/2  -- OK")

# ---------------------------------------------------------------------------
# tie-back to the closed form: psi''(0) = -f'''(tau) psi'(0)^2/(3 f''(tau))
# (morse_deriv_two) turns a_morse into tau f'''/(6 f''), which is eq:edge-uniformizer.
# ---------------------------------------------------------------------------
f2s, f3s = sp.symbols('f2 f3', nonzero=True)
psi2_from_morse = -f3s * psi1 ** 2 / (3 * f2s)
a_closed = sp.simplify((-tau * psi2_from_morse / (2 * psi1 ** 2)))
assert sp.simplify(a_closed - tau * f3s / (6 * f2s)) == 0, a_closed

print("tie-back: a = tau f'''(tau)/(6 f''(tau))  -- OK")
print("ALL PASS")
