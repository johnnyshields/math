r"""Paper section 5 (Finite Sturm arrays and exact spectral confinement) -- sec:sturm.

The Branden-Leite correspondence at rank one.

Branden and Leite, Adv. Math. 487 (2026) 110760, Thm. 4.4 (journal p. 12):
for f as in their (4.1) -- the full Aissen-Schoenberg-Whitney-Edrei form
C x^N e^{gamma x} prod (1 + alpha_i x)/(1 - beta_i x) -- the polynomials r_n
defined by

    1 / (1 - t (f(x) - f(0))) = sum_n r_n(t) x^n

are real-rooted, r_n interlaces r_{n+1}, and if f(0) != 0 all zeros of r_n lie
in [-1/f(0), 0].

Taking their f = D (so C = 1, N = 0, f(0) = D(0) = 1) and substituting
x = -t, t_BL = -p turns their series into this paper's pencil:

    1/(1 - (-p)(D(-t) - 1)) = 1/(1 - p + p D(-t)) = 1/(1 - p + p f(t)) = F_p(t),

whence the claimed dictionary

    B_n(p) = (-1)^n r_n(-p).                                    (*)

This script checks (*) symbolically, and checks that Thm. 4.4's conclusions
transport to the paper's rank-one statements: zeros of B_n/p in [0,1], and
interlacing in n.  Exact arithmetic throughout.
"""
import sympy as sp

t, x, p, tau = sp.symbols('t x p tau')

# a two-sided, non-Mobius rational Schoenberg-Edrei symbol: a = 2, b = 1
ALPHAS = [sp.Integer(1), sp.Integer(2)]
BETAS = [sp.Integer(3)]
NMAX = 6

D = sp.prod([(1 + a * x) for a in ALPHAS]) / sp.prod([(1 - b * x) for b in BETAS])
f = D.subs(x, -t)

# paper side: F_p(t) = 1/(1 - p + p f(t)) = sum B_n(p) t^n
Fp = 1 / (1 - p + p * f)
serB = sp.series(Fp, t, 0, NMAX + 1).removeO()
B = [sp.simplify(sp.expand(serB).coeff(t, n)) for n in range(NMAX + 1)]

# Branden-Leite side: 1/(1 - tau (D(x) - D(0))) = sum r_n(tau) x^n
G = 1 / (1 - tau * (D - D.subs(x, 0)))
serR = sp.series(G, x, 0, NMAX + 1).removeO()
r = [sp.simplify(sp.expand(serR).coeff(x, n)) for n in range(NMAX + 1)]

print("(*)  B_n(p) = (-1)^n r_n(-p)")
for n in range(NMAX + 1):
    lhs = sp.expand(B[n])
    rhs = sp.expand((-1) ** n * r[n].subs(tau, -p))
    ok = sp.simplify(lhs - rhs) == 0
    print(f"  n={n}: {'OK' if ok else 'MISMATCH'}    B_n = {sp.factor(lhs)}")
    assert ok, f"the dictionary fails at n={n}"

print()
print("Thm. 4.4's conclusions, transported:")
print("  D(0) = 1, so BL puts the zeros of r_n in [-1/f(0), 0] = [-1, 0],")
print("  hence the zeros of B_n(p)/p in [0, 1].")
roots_all = []
# d_1 = [x^1] D, the normalizer of thm:first-staircase's monic Q_n.
d1 = sp.simplify(sp.series(D, x, 0, 2).removeO().coeff(x, 1))
assert d1 == sum(ALPHAS) + sum(BETAS), (d1, ALPHAS, BETAS)
for n in range(1, NMAX + 1):
    Q = sp.Poly(sp.simplify(B[n] / p), p)
    # sp.real_roots returns exactly-comparable CRootOf objects; every assertion
    # below runs on those.  The floats are for printing only -- deciding
    # simplicity or open-interval containment in float64 would fail toward a
    # false pass (two distinct algebraic roots can round together).
    rts = sorted(sp.real_roots(Q))
    fl = [float(z) for z in rts]
    assert Q.degree() == n - 1, f"degree {Q.degree()} != n-1 at n={n}"
    assert len(rts) == n - 1, f"only {len(rts)} real zeros at n={n}"
    assert all(0 < z < 1 for z in rts), f"zero outside (0,1) at n={n}: {fl}"
    # thm:first-staircase asserts simplicity; decide it exactly, by gcd with
    # the derivative rather than by float equality of the root list.
    assert sp.gcd(Q, Q.diff(p)).degree() == 0, f"repeated zero at n={n}"
    # thm:first-staircase: Q_n is monic after normalizing by d_1^n
    assert sp.simplify(Q.LC() - d1**n) == 0, \
        f"leading coefficient {Q.LC()} != d_1^n = {d1**n} at n={n}"
    roots_all.append(rts)
    print(f"  n={n}: deg {Q.degree()}, zeros {[round(z,9) for z in fl]}")

print()
print("strict interlacing in n (BL: zeros of r_n interlace those of r_{n+1}):")
for n in range(len(roots_all) - 1):
    a_, b_ = roots_all[n], roots_all[n + 1]
    # exact CRootOf comparisons, not float64
    ok = all(b_[i] < a_[i] < b_[i + 1] for i in range(len(a_)))
    print(f"  n={n+1}->{n+2}: {'strict' if ok else 'FAILS'}")
    assert ok, f"interlacing fails {n+1}->{n+2}"

print()
print("VERDICT: the dictionary B_n(p) = (-1)^n r_n(-p) holds identically, so")
print("Branden-Leite Thm. 4.4 already yields rank-one real-rootedness,")
print("confinement to [0,1] and interlacing for the whole Schoenberg-Edrei")
print("class.  What thm:first-staircase adds at rank one is SIMPLE zeros in the")
print("OPEN interval (0,1) for two-sided non-Mobius symbols; what lies outside")
print("their framework is every exterior rank k >= 3.")
