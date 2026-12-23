r"""Paper \S3, `rem:Karlin-hook`, and the introduction's claim at \(b\ge2\).

The remark corrects the printed form of Karlin's criterion: for \(\gamma=0\) the condition
\(k<a+b\) does NOT force \(\Delta_{n,k}>0\), and the two forms part company only at \(b\ge2\).
The introduction asserts the correction, so the witness is load-bearing.

Witness: \(a=0\), \(b=2\), \(k=1\).  Then
    D(z) = 1/((1-b1 z)(1-b2 z)),
so \(d_n=h_n(b_1,b_2)\), the complete homogeneous symmetric polynomial, and the rank-one
staircase minor is
    Delta_{n,1} = det[d_{1+j-i}]_{i,j=0}^{n-1}.
Dual Jacobi--Trudi identifies that determinant with the conjugate-shape Schur function
\(s_{(1^n)}=e_n\), and \(e_n(b_1,b_2)=0\) for \(n\ge3\) because there are only two variables.
Karlin's printed form would give \(k=1<a+b=2\Rightarrow\Delta_{n,1}>0\), which is false.

This script checks, in exact arithmetic:
  (1) d_n = h_n(b1,b2) for the stated symbol;
  (2) Delta_{n,1} = e_n(b1,b2) as polynomials in b1,b2;
  (3) Delta_{n,1} = 0 identically for n >= 3, and > 0 for n = 1,2 at positive parameters;
  (4) the discrepancy is genuinely confined to b >= 2: at b = 1 the two forms agree.
"""
import sympy as sp

b1, b2 = sp.symbols('b1 b2', positive=True)
z = sp.symbols('z')

NMAX = 9

print("(1) coefficients of D(z) = 1/((1-b1 z)(1-b2 z)) are the complete homogeneous h_n")
D = 1 / ((1 - b1 * z) * (1 - b2 * z))
ser = sp.series(D, z, 0, NMAX + 1).removeO()
d = [sp.expand(ser.coeff(z, n)) for n in range(NMAX + 1)]
for n in range(NMAX + 1):
    h_n = sp.expand(sum(b1 ** i * b2 ** (n - i) for i in range(n + 1)))
    assert sp.simplify(d[n] - h_n) == 0, (n, d[n], h_n)
print("    d_n = h_n(b1,b2) verified for n = 0..%d" % NMAX)


def delta(n, k):
    """Staircase Toeplitz minor Delta_{n,k} = det[d_{k+j-i}]_{i,j=0}^{n-1}."""
    M = sp.zeros(n, n)
    for i in range(n):
        for j in range(n):
            idx = k + j - i
            M[i, j] = d[idx] if 0 <= idx <= NMAX else sp.Integer(0)
    return sp.expand(sp.factor(M.det()))


print("\n(2)-(3) Delta_{n,1} = e_n(b1,b2), hence identically zero for n >= 3")
e = [sp.Integer(1), sp.expand(b1 + b2), sp.expand(b1 * b2)]
for n in range(1, 8):
    val = delta(n, 1)
    e_n = e[n] if n < len(e) else sp.Integer(0)
    assert sp.simplify(val - e_n) == 0, (n, val, e_n)
    print("    n=%d:  Delta_{n,1} = %-12s   e_n(b1,b2) = %s" % (n, val, e_n))

print("\n    n=1,2 are strictly positive at positive parameters; n>=3 vanish identically.")
sub = {b1: sp.Rational(3, 2), b2: sp.Rational(5, 7)}
assert delta(1, 1).subs(sub) > 0 and delta(2, 1).subs(sub) > 0
for n in range(3, 8):
    assert delta(n, 1) == 0, (n, delta(n, 1))
print("    checked at (b1,b2) = (3/2, 5/7):  Delta_{1,1} = %s,  Delta_{2,1} = %s"
      % (delta(1, 1).subs(sub), delta(2, 1).subs(sub)))

print("\n    Karlin's printed form: k=1 < a+b = 0+2 = 2  would give  Delta_{n,1} > 0.")
print("    Measured: Delta_{3,1} = 0.  The printed form is false at b = 2.")

print("\n(4) at b = 1 the two forms agree, so the discrepancy really starts at b >= 2")
c1 = sp.symbols('c1', positive=True)
D1 = 1 / (1 - c1 * z)
ser1 = sp.series(D1, z, 0, NMAX + 1).removeO()
d1 = [sp.expand(ser1.coeff(z, n)) for n in range(NMAX + 1)]


def delta_b1(n, k):
    M = sp.zeros(n, n)
    for i in range(n):
        for j in range(n):
            idx = k + j - i
            M[i, j] = d1[idx] if 0 <= idx <= NMAX else sp.Integer(0)
    return sp.expand(sp.factor(M.det()))


# a = 0, b = 1: the only rank with k < a+b = 1 is k = 0, which is the empty condition.
# The first interesting rank is k = 1 = a+b, where BOTH forms predict vanishing for n >= 2.
for n in range(2, 7):
    assert delta_b1(n, 1) == 0, (n, delta_b1(n, 1))
assert delta_b1(1, 1) == c1
print("    a=0,b=1:  Delta_{1,1} = %s, and Delta_{n,1} = 0 for n = 2..6." % c1)
print("    Here k=1 is NOT < a+b=1, so Karlin's printed form predicts nothing and is not")
print("    contradicted.  The counterexample needs a+b > k, i.e. b >= 2 when a = 0.")

print("\nALL PASS")
