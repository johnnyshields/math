r"""Paper appendix B (Rational endpoint-order combinatorics) -- app:rational-combinatorics,
cor:app-terminal-cases.

The corollary derives thm:terminal-rank(1)-(3) from the product formula
eq:app-terminal-product,

    cD_{n,R}(p) = K_{A,C} p^b ( (-1)^R ell(p) )^{n-b},

by evaluating ell(p) = [t^R] H_p = (1-p) C_R + p A_R in each of the three
regimes.  The step the proof takes is the coefficient identity

    A_R = (-1)^a A_*  if R = a,   C_R = B_*  if R = b,

each coefficient vanishing when R exceeds the degree of its polynomial, whence

    a > b     :  (-1)^R ell(p) = p A_*
    b > a     :  (-1)^R ell(p) = (-1)^b (1-p) B_*
    a = b = R :  (-1)^R ell(p) = p A_* + (-1)^R (1-p) B_*

and then, feeding these back into the product formula, the three closed forms
of thm:terminal-rank -- eq:balanced-terminal-full and, at odd R, the collapse
eq:balanced-collapse onto p_* = B_*/(A_*+B_*).

This is the step, not the conclusion: eq:app-terminal-product itself is checked
against the dual Jacobi-Trudi determinant in verify_appB_terminal_rank.py.
Symbolic throughout, sympy exact rationals.
"""
import sympy as sp

p, t = sp.symbols('p t')


def data(alphas, betas):
    a, b = len(alphas), len(betas)
    R = max(a, b)
    A = sp.prod([1 - al*t for al in alphas]) if alphas else sp.Integer(1)
    C = sp.prod([1 + be*t for be in betas]) if betas else sp.Integer(1)
    Hp = sp.expand((1 - p)*C + p*A)
    ell = sp.Poly(Hp, t).coeff_monomial(t**R)
    A_star = sp.prod(alphas) if alphas else sp.Integer(1)
    B_star = sp.prod(betas) if betas else sp.Integer(1)
    return a, b, R, ell, A_star, B_star


CASES = [
    # a > b
    ([sp.Rational(2), sp.Rational(3, 5), sp.Rational(7, 2)], [sp.Rational(1, 3)]),
    ([sp.Rational(5, 4), sp.Rational(9, 2)], []),
    ([sp.Rational(3), sp.Rational(1, 7), sp.Rational(4), sp.Rational(5, 3)],
     [sp.Rational(2, 5), sp.Rational(6)]),
    # b > a
    ([sp.Rational(2, 3)], [sp.Rational(1, 2), sp.Rational(5), sp.Rational(7, 4)]),
    ([], [sp.Rational(3, 2), sp.Rational(8)]),
    ([sp.Rational(4, 5), sp.Rational(2)],
     [sp.Rational(1), sp.Rational(3), sp.Rational(9, 4), sp.Rational(5, 6)]),
    # a = b = R, both parities
    ([sp.Rational(3, 2)], [sp.Rational(5, 3)]),
    ([sp.Rational(2), sp.Rational(7, 3)], [sp.Rational(4, 5), sp.Rational(3)]),
    ([sp.Rational(1, 2), sp.Rational(4), sp.Rational(5, 7)],
     [sp.Rational(2, 3), sp.Rational(9, 2), sp.Rational(1)]),
    ([sp.Rational(2), sp.Rational(3), sp.Rational(5, 2), sp.Rational(7, 5)],
     [sp.Rational(1, 4), sp.Rational(6), sp.Rational(3, 7), sp.Rational(8)]),
]

print("=" * 74)
print("cor:app-terminal-cases -- the specialization of ell(p) and its three")
print("consequences, against eq:app-terminal-product")
print("=" * 74)

n_checked = 0
for alphas, betas in CASES:
    a, b, R, ell, A_star, B_star = data(alphas, betas)
    signed = sp.expand((-1)**R * ell)

    if a > b:
        claim = p*A_star
        tag = "a > b"
    elif b > a:
        claim = (-1)**b * (1 - p)*B_star
        tag = "b > a"
    else:
        claim = p*A_star + (-1)**R * (1 - p)*B_star
        tag = "a = b = R"
    assert sp.simplify(signed - claim) == 0, (tag, a, b, signed, claim)

    # feed back into eq:app-terminal-product and compare with thm:terminal-rank
    for n in range(max(b, R), max(b, R) + 4):
        product = sp.expand(p**b * signed**(n - b))
        if a > b:
            closed = A_star**(n - b) * p**n
        elif b > a:
            closed = (-1)**(b*(n - b)) * B_star**(n - b) * p**b * (1 - p)**(n - b)
        else:
            closed = p**R * (p*A_star + (-1)**R * (1 - p)*B_star)**(n - R)
        assert sp.expand(product - closed) == 0, (tag, a, b, n)

        # a = b = R odd: the collapse eq:balanced-collapse
        if a == b and R % 2 == 1:
            p_star = B_star/(A_star + B_star)
            collapse = (A_star + B_star)**(n - R) * p**R * (p - p_star)**(n - R)
            assert sp.expand(closed - collapse) == 0, ("collapse", a, b, n)
            assert 0 < p_star < 1, ("p_star range", p_star)

        # a = b = R even: the affine factor is positive on [0,1]
        if a == b and R % 2 == 0:
            affine = sp.expand(B_star + p*(A_star - B_star))
            assert sp.expand(p*A_star + (1 - p)*B_star - affine) == 0
            assert affine.subs(p, 0) > 0 and affine.subs(p, 1) > 0, ("even positivity",)
        n_checked += 1
    print(f"  a={a} b={b} R={R}  [{tag}]  ell and the closed form agree")

print()
print(f"All {len(CASES)} symbols and {n_checked} degrees pass.")
print("cor:app-terminal-cases: the three specializations of ell(p) are exact, and")
print("each reproduces thm:terminal-rank(1)-(3) from eq:app-terminal-product;")
print("at odd R the balanced case collapses onto p_* in (0,1), at even R the")
print("affine factor is positive at both endpoints and hence on [0,1].")
print("PASS")
