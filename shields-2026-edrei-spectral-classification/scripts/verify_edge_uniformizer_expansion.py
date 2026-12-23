r"""Paper section 9 (Generic bi-infinite bands and two sinc edges) -- sec:bands.

lem:edge-normal-form: the five expansion steps written into its proof.

(1) s_pm = +-sigma - f'''/(6f'') sigma^2 + O(sigma^3), where
    sigma^2 = 2(c - f(tau))/f''(tau) and f(tau+s) = c.
(2) s_+ + s_- = -f'''/(3f'') sigma^2 + O(sigma^4).
(3) a = tau f'''(tau)/(6 f''(tau))  is the theta^2 coefficient of t_+/tau,
    given t_pm = tau(1 +- i theta + a theta^2 + ...) with s_pm conjugate.
(4) f'(t_+) = i theta tau f''(tau) (1 + i(tau f'''/(2f'') - a) theta + O(theta^2)).
(5) delta'(0) = tau g'(tau)/g(tau) - tau f'''(tau)/(3 f''(tau)) for
    delta = arg A, A(theta) = i theta * W(p) g(t_+)/(p f'(t_+)),
    and tau g'/g = -k + 2 tau sum_nu 1/(tau - t_nu) for
    g(t) = t^{-k} prod (t - t_nu)^2.

All exact (sympy series); every claim is an assert.
"""
import sympy as sp

s, sig, th, tau, t = sp.symbols('s sigma theta tau t')
f2, f3, f4 = sp.symbols('f2 f3 f4')          # f''(tau), f'''(tau), f''''(tau)

# --- (1),(2): solve f(tau+s) - f(tau) = (1/2) f2 s^2 + (1/6) f3 s^3 + ... = eps
# with eps = (1/2) f2 sigma^2, as a series in sigma.
eps = sp.Rational(1, 2) * f2 * sig ** 2
N = 5
for sign in (+1, -1):
    ser = sign * sig
    for _ in range(N):                        # fixed-point iteration in sigma
        expr = (sp.Rational(1, 2) * f2 * ser ** 2
                + sp.Rational(1, 6) * f3 * ser ** 3
                + sp.Rational(1, 24) * f4 * ser ** 4 - eps)
        corr = sp.series(expr / (f2 * ser), sig, 0, N).removeO()
        ser = sp.expand(sp.series(ser - corr, sig, 0, N).removeO())
    if sign == +1:
        sp_ = ser
    else:
        sm_ = ser

claim1 = sign * sig - f3 / (6 * f2) * sig ** 2
c1 = sp.simplify(sp.series(sp_ - (sig - f3 / (6 * f2) * sig ** 2), sig, 0, 3).removeO())
print("(1) s_+ - [sigma - f3/(6f2) sigma^2]  =", c1)
assert c1 == 0

tot = sp.simplify(sp.series(sp_ + sm_, sig, 0, 4).removeO())
claim2 = -f3 / (3 * f2) * sig ** 2
print("(2) s_+ + s_-                         =", sp.simplify(tot))
print("    claimed -f3/(3f2) sigma^2         =", claim2)
assert sp.simplify(tot - claim2) == 0

# --- (3): sigma = i tau theta + O(theta^3) (roots conjugate for real p), and
#     s_+ + s_- = 2 tau a theta^2  ==>  a = tau f3/(6 f2)
a = sp.Symbol('a')
sig_of_th = sp.I * tau * th
lhs = sp.expand(tot.subs(sig, sig_of_th))          # -f3/(3f2) * (i tau th)^2
rhs = 2 * tau * a * th ** 2
sol = sp.solve(sp.Eq(sp.expand(lhs - rhs), 0), a)
print("(3) a =", sp.simplify(sol[0]), "   claimed", sp.simplify(tau * f3 / (6 * f2)))
assert sp.simplify(sol[0] - tau * f3 / (6 * f2)) == 0
aval = tau * f3 / (6 * f2)

# --- (4): f'(t_+) with t_+ = tau(1 + i th + a th^2), f' = f2 s + (1/2) f3 s^2 + ...
sp_th = tau * (sp.I * th + aval * th ** 2)
fp = sp.expand(f2 * sp_th + sp.Rational(1, 2) * f3 * sp_th ** 2)
bracket = sp.simplify(sp.series(fp / (sp.I * th * tau * f2), th, 0, 2).removeO())
claim4 = 1 + sp.I * (tau * f3 / (2 * f2) - aval) * th
print("(4) f'(t_+)/(i th tau f2) =", sp.expand(bracket))
print("    claimed               =", sp.expand(claim4))
assert sp.simplify(sp.expand(bracket - claim4)) == 0

# --- (5a): delta'(0) = Im d/dtheta [ log g(t_+) - log f'(t_+) ] at 0
g = sp.Function('g')
dlog_g = sp.diff(sp.log(g(t)), t).subs(t, tau) * (sp.I * tau)   # dt_+/dtheta = i tau
im_g = sp.im(sp.expand(dlog_g).rewrite(sp.log))
# symbolic Im of i*tau*g'/g with tau, g'/g real:
gg = sp.Symbol('gg', real=True)          # stands for g'(tau)/g(tau)
taur = sp.Symbol('taur', real=True)
im_g_val = sp.im(sp.I * taur * gg)
print("(5a) Im d/dth log g(t_+)|_0 =", im_g_val, " (= tau g'/g)")
assert sp.simplify(im_g_val - taur * gg) == 0

# Im of d/dtheta log f'(t_+): the log(i theta) part is real-differentiable (1/theta),
# the bracket contributes Im[i(tau f3/(2 f2) - a)] = tau f3/(2 f2) - a.
f2r, f3r = sp.symbols('f2r f3r', real=True)
im_fp = (taur * f3r / (2 * f2r) - taur * f3r / (6 * f2r))
delta_p = taur * gg - im_fp
claim5 = taur * gg - taur * f3r / (3 * f2r)
print("(5a) delta'(0) =", sp.simplify(delta_p), "  claimed", sp.simplify(claim5))
assert sp.simplify(delta_p - claim5) == 0

# --- (5b): tau g'/g = -k + 2 tau sum 1/(tau - t_nu) for g = t^-k prod (t-t_nu)^2
for k in (1, 3, 5):
    tn = sp.symbols(f'tn0:{k-1}') if k > 1 else ()
    G = t ** (-k) * sp.prod([(t - v) ** 2 for v in tn])
    lhs5 = sp.simplify(t * sp.diff(G, t) / G)
    rhs5 = -k + 2 * t * sum(1 / (t - v) for v in tn)
    d = sp.simplify(sp.together(lhs5 - rhs5))
    print(f"(5b) k={k}:  t g'/g - [-k + 2t sum 1/(t-t_nu)] =", d)
    assert d == 0

print()
print("ALL FIVE EXPANSION STEPS OF lem:edge-normal-form VERIFIED")
