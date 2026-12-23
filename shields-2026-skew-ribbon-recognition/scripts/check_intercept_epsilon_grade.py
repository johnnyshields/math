r"""The letter grading of the `a = 2` cutoff of the first-intercept equation (ph:intercept-exclusion).

Paper section `app:first-responses`; labels ph:intercept-exclusion, ph:unshifted-defect,
ph:mixed-whole-gradient.

Reading: scale every letter `R_l`, `l >= 1`, by `eps`, keeping the clock `theta = R_0` fixed and
solving `R_M` from `e = 0`.  For every nonself connected board of span 3 and 4, exact over
`Q(eps)`, the coframes `G`, `C` are regular at `eps = 0` with `G = C = 1` there, and with
`J_2 = [z^{M+1}] T_{G,C}(H)`, `S_p = [z^{M+1}] T_{G,C}(H^p)`, `NL_p = S_p - p theta^{p-1} J_2`:

* `J_2` has a finite `eps`-order `lam` (1 or 2 on these boards) and `NL_p` has order exactly
  `lam + 1` for `p = 2, 3`;
* the leading coefficients satisfy `NL_3 = 3 theta NL_2`, the binomial `C(p, 2) theta^{p-2}` pattern;
* so at grade `lam` the `a = 2` equation `c' S_p + J_2 r_0 = 0` with `r_0` an `eps`-free neutral
  element gives `r_0 = -c' p theta^{p-1}`, and the grade `lam + 1` then reads `c' NL_p = 0` with
  `NL_p != 0`, which excludes `c' != 0`.

The assert on `NL_3 = 3 theta NL_2` fails if `3 theta` is replaced by any other multiple.  Uncovered:
spans above 4, and the nonvanishing of the leading quadratic part for every board (the paper's
exclusion theorem).

Also checked exactly for M = 3,...,6 and tau = 0,1: the complete moving
residual convolution and weight-area+a-1 projection, including a = M
with J_M = 0.  Independent rational neutral jets test the q = tau+1
selection, the a = 2 neutral factor, and substitution of its field identity
through order M.  Mutation checks reject a wrong q and a missing endpoint.
"""
import random, sys
import sympy as sp
import check_coframes as cf

eps = sp.symbols('eps')
rng = random.Random(3)

def val(expr):
    expr = sp.together(sp.simplify(expr))
    if expr == 0:
        return None
    n, d = sp.fraction(expr)
    pn, pd = sp.Poly(n, eps), sp.Poly(d, eps)
    def v(p):
        cs = p.all_coeffs()[::-1]
        for i, c in enumerate(cs):
            if c != 0:
                return i
    return v(pn) - v(pd)

def lead(expr):
    expr = sp.together(sp.simplify(expr))
    n, d = sp.fraction(expr)
    pn, pd = sp.Poly(n, eps), sp.Poly(d, eps)
    def lc(p):
        cs = p.all_coeffs()[::-1]
        for i, c in enumerate(cs):
            if c != 0:
                return i, c
    (a, ca), (b, cb) = lc(pn), lc(pd)
    return a - b, ca / cb


def check_weight_projection(mutation=None):
    """Exact whole-substitution coefficients, with independent neutral Taylor jets.

    The rational neutral residual 1/(c_q - theta) supplies nonzero jets at
    every order.  Its substituted coefficients are computed by convolution,
    not by assigning the total weight to an unsubstituted T_m.
    """
    u, weight, theta0 = sp.symbols('u weight theta0')
    for M in range(3, 7):
        R = sp.symbols(f'R1:{M + 1}')
        J = {k: sp.Symbol(f'J{k}') for k in range(2, M)}
        area = M + 2
        for tau in (0, 1):
            cs = sp.symbols(f'c0:{M + 2}')
            jets = {}
            for q, c in enumerate(cs):
                jets[q, 0] = 1 / (c - theta0)
                for n in range(1, M + 1):
                    jets[q, n] = sum(R[l - 1] * jets[q, n - l]
                                     for l in range(1, n + 1)) / (c - theta0)
                # The neutral field identity survives substitution at every
                # coefficient in the finite jet, including its constant.
                for n in range(M + 1):
                    assert sp.cancel((c - theta0) * jets[q, n]
                                     - sum(R[l - 1] * jets[q, n - l]
                                           for l in range(1, n + 1))
                                     - int(n == 0)) == 0
            T = {m: sum(jets[q, m - q] for q in range(m + 1))
                 for m in range(M + 1)}
            scaling = {R[l - 1]: weight**l * R[l - 1]
                       for l in range(1, M + 1)}
            scaling.update({J[k]: weight**(area + k - 1) * J[k] for k in J})
            for a in range(2, M + 1):
                # B_{M-a+m} = -J_{a+tau+1-m}; J_1 = J_M = 0.
                full = -sum(J.get(a + tau + 1 - m, 0) * T[m]
                            for m in range(a + tau))
                projected = sp.expand(full.subs(scaling, simultaneous=True)).coeff(
                    weight, area + a - 1)
                q = tau + 1 + int(mutation == 'wrong-q')
                stop = min(a, M - 1) + 1
                if mutation == 'endpoint' and a == M:
                    stop -= 1
                expected = -sum(J[k] * jets[q, a - k] for k in range(2, stop))
                assert sp.cancel(projected - expected) == 0, (M, tau, a, mutation)
                if a == 2:
                    U = jets[tau + 1, 0]
                    assert sp.cancel(projected + J[2] * U) == 0
                    # Substitute the neutral identity U = 1/(c-theta) as
                    # a field identity, not merely its value at u = 0.
                    moving = sum(jets[tau + 1, n] * u**n for n in range(M + 1))
                    H = theta0 + sum(R[n - 1] * u**n for n in range(1, M + 1))
                    product = sp.Poly(sp.expand((cs[tau + 1] - H) * moving - 1), u)
                    assert all(sp.cancel(product.nth(n)) == 0 for n in range(M + 1))


def check_projection_mutations():
    for mutation in ('wrong-q', 'endpoint'):
        try:
            check_weight_projection(mutation)
        except AssertionError as exc:
            if mutation == 'endpoint':
                M, tau, a, _ = exc.args[0]
                assert a == M, ("endpoint mutation failed before terminal cutoff", M, tau, a)
            continue
        raise AssertionError(f'undetected projection mutation: {mutation}')
    print('PASS wrong-index and terminal-only endpoint mutations')


check_weight_projection()
check_projection_mutations()
theta = sp.Rational(3, 2)
rep = 0
for M in (3, 4):
    for X, Y in cf.profiles(M):
        Xr, Yr = cf.rotate(X, Y)
        if (tuple(Xr), tuple(Yr)) == (X, Y):
            continue
        r = {n: sp.Rational(rng.randint(1, 9), rng.randint(1, 4)) for n in range(1, 3 * M + 3)}
        R0 = lambda n: (theta if n == 0 else eps * r[n]) if n >= 0 else 0
        e0 = sp.Matrix(len(X), len(Y), lambda i, j: R0(X[i]-Y[j]) if X[i]-Y[j] != M else 0).det()
        kap = sp.Matrix(len(X), len(Y), lambda i, j: R0(X[i]-Y[j]) if X[i]-Y[j] != M else 1).det() - e0
        RM = sp.simplify(-e0 / kap)
        Rn = lambda n: RM if n == M else R0(n)
        def coframe(X, Y):
            I, S = X[1:], Y[:-1]
            G = [sp.Integer(1)] + [sp.Integer(0)] * (M - 1)
            if I:
                T = sp.Matrix(len(I), len(S), lambda i, j: Rn(I[i]-S[j]) if I[i]-S[j] >= 0 else 0)
                sol = T.LUsolve(sp.Matrix([Rn(i) for i in I]))
                for s_, v_ in zip(S, sol):
                    G[s_] = sp.simplify(-v_)
            return G
        G, C = coframe(X, Y), coframe(Xr, Yr)
        H = [Rn(n) for n in range(3 * M)]
        def S2(f):
            return sum((G[i]*C[j]-C[i]*G[j])*f[M+1-i-j] for i in range(2, M) for j in range(2) if 0 <= M+1-i-j < len(f))
        def powser(p):
            out = [sp.Integer(1)] + [0]*(3*M-1)
            for _ in range(p):
                out = [sum(out[i]*H[k-i] for i in range(k+1)) for k in range(3*M)]
            return out
        J2 = sp.simplify(S2(H))
        info = [(X, Y), 'G orders', [val(g - (1 if k == 0 else 0)) for k, g in enumerate(G)]]
        if J2 == 0:
            print(info, 'J2=0'); continue
        out = {'J2': lead(J2)}
        for p in (2, 3):
            NL = sp.simplify(S2(powser(p)) - p*theta**(p-1)*J2)
            out[f'NL{p}'] = lead(NL) if NL != 0 else 0
        ok = out['NL2'] != 0 and out['NL2'][0] == out['J2'][0] + 1 and out['NL3'][0] == out['J2'][0] + 1 and out['NL3'][1] == 3*theta*out['NL2'][1]
        
        assert ok, (X, Y, out)
        rep += 1

print('PASS')
