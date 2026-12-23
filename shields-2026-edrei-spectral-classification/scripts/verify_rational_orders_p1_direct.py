r"""Paper \S10, `thm:rational-orders`: the \(p=1\) formula needs duality only on \(a<b\).

The printed proof reads "This proves the \(p=0\) formula, including noncancellation.  Exterior
duality gives the \(p=1\) formula."  That is correct on both strata, but on the
numerator-dominant one the transport is not needed:

  * \eqref{eq:delta1} gives \(\delta_1(n,k)=0\) unless \(b>a\) AND \(k>a\).  On \(b\le a\) the
    first condition already fails, so \(\delta_1\equiv0\).
  * so the \(p=1\) claim there is just \(\cD_{n,k}(1)\ne0\).  By \eqref{eq:candD},
    \(c_0(p)=1\) and \(c_m(p)=pd_m\), so at \(p=1\) every entry is \(d_m\) (using \(d_0=1\)) and
    \(\cD_{n,k}(1)=\Delta_{n,k}\), the rectangular Toeplitz minor of
    \eqref{eq:hook-criterion}.
  * on \(b\le a\) the theorem's hypothesis \(k\le R\) reads \(k\le a\), which is one of the
    three positivity branches of `thm:hook`.  So \(\Delta_{n,k}>0\) and the order is \(0\).

Duality is therefore doing work only on \(a<b\), where \(\delta_1\) can be positive.

Checked here in exact arithmetic on rational symbols:
  (1) delta1(n,k,a,b) = 0 whenever b <= a, from the printed case split;
  (2) D_{n,k}(1) = Delta_{n,k} identically, over a symbolic coefficient sequence;
  (3) on b <= a with k <= a, Delta_{n,k} > 0 and ord_{p=1} D_{n,k} = 0, at positive parameters;
  (4) on a < b the order at p = 1 is genuinely positive, so the transport is not removable there.
"""
import sympy as sp

p = sp.symbols('p')


def delta0(n, k, a, b):
    """\\eqref{eq:delta0}, ceilings over Z."""
    if not (a > b and k > b):
        return 0
    r = a - b
    return sum(-((-(n - a - j + 1)) // r) for j in range(1, k - b + 1))


def delta1(n, k, a, b):
    """\\eqref{eq:delta1}: the same with a and b exchanged."""
    if not (b > a and k > a):
        return 0
    r = b - a
    return sum(-((-(n - b - j + 1)) // r) for j in range(1, k - a + 1))


print("(1) delta1 = 0 whenever b <= a, straight from the printed case split")
cnt = 0
for a in range(0, 6):
    for b in range(0, a + 1):            # b <= a
        R = max(a, b)
        for k in range(1, R + 1):
            for n in range(k, k + 8):
                assert delta1(n, k, a, b) == 0, (n, k, a, b, delta1(n, k, a, b))
                cnt += 1
print("    %d (a,b,k,n) with b <= a: delta1 identically 0" % cnt)


print("\n(2) D_{n,k}(1) = Delta_{n,k}, over a symbolic coefficient sequence")
d = sp.symbols('d0:12')


def candMinor(n, k, coeffs, at):
    """\\eqref{eq:candD} evaluated at p = `at`."""
    M = sp.zeros(n, n)
    for i in range(n):
        for j in range(n):
            m = k + j - i
            if m < 0:
                M[i, j] = 0
            elif m == 0:
                M[i, j] = sp.Integer(1)
            else:
                M[i, j] = at * coeffs[m]
    return M.det()


def hookMinor(n, k, coeffs):
    """Delta_{n,k} = det[d_{k+j-i}], with d_0 = 1 and d_m = 0 for m < 0."""
    M = sp.zeros(n, n)
    for i in range(n):
        for j in range(n):
            m = k + j - i
            M[i, j] = sp.Integer(0) if m < 0 else (sp.Integer(1) if m == 0 else coeffs[m])
    return M.det()


for n in range(1, 6):
    for k in range(1, 5):
        lhs = sp.expand(candMinor(n, k, d, sp.Integer(1)))
        rhs = sp.expand(hookMinor(n, k, d))
        assert sp.simplify(lhs - rhs) == 0, (n, k)
print("    identical as polynomials in d_1..d_11, for 1 <= n <= 5, 1 <= k <= 4")


def coeffs_of(alphas, betas, N):
    """d_m of D(z) = prod(1+alpha z)/prod(1-beta z), the reflected symbol of eq:fAC."""
    z = sp.symbols('z')
    D = sp.prod([(1 + al * z) for al in alphas]) / sp.prod([(1 - be * z) for be in betas])
    ser = sp.series(D, z, 0, N + 1).removeO()
    return [sp.expand(ser.coeff(z, m)) for m in range(N + 1)]


print("\n(3) b <= a, k <= a: Delta_{n,k} > 0 and the order at p = 1 is 0")
CASES_NUM = [([1, 2], [], 1), ([1, 2], [sp.Rational(1, 2)], 2),
             ([1, 2, 3], [sp.Rational(1, 3)], 3), ([1, 2, 3], [1, 2], 3)]
for alphas, betas, k in CASES_NUM:
    a, b = len(alphas), len(betas)
    assert b <= a and k <= a, (a, b, k)
    dd = coeffs_of(alphas, betas, 14)
    for n in range(k, k + 4):
        Delta = sp.nsimplify(hookMinor(n, k, dd))
        Dp = sp.Poly(sp.expand(candMinor(n, k, dd, p)), p)
        ordp1 = sp.Poly(Dp.as_expr().subs(p, 1 - p), p).monoms()[-1][0] if Dp.as_expr() != 0 else None
        assert Delta > 0, ("Delta not positive", alphas, betas, n, k, Delta)
        assert Dp.eval(1) == Delta, (n, k)
        assert delta1(n, k, a, b) == 0
        assert ordp1 == 0, ("order at p=1 not zero", alphas, betas, n, k, ordp1)
    print("    a=%d b=%d k=%d: Delta_{n,k} > 0 and ord_{p=1} = 0 = delta1, n = %d..%d"
          % (a, b, k, k, k + 3))

print("\n(4) a < b: the order at p = 1 is genuinely positive, so duality is not removable there")
CASES_DEN = [([], [1, 2], 1), ([1], [1, 2, 3], 2)]
for alphas, betas, k in CASES_DEN:
    a, b = len(alphas), len(betas)
    assert a < b
    dd = coeffs_of(alphas, betas, 14)
    seen = []
    for n in range(max(k, 2), k + 5):
        Dp = sp.Poly(sp.expand(candMinor(n, k, dd, p)), p)
        if Dp.as_expr() == 0:
            continue
        ordp1 = sp.Poly(Dp.as_expr().subs(p, 1 - p), p).monoms()[-1][0]
        assert ordp1 == delta1(n, k, a, b), (alphas, betas, n, k, ordp1, delta1(n, k, a, b))
        seen.append((n, ordp1))
    assert any(o > 0 for _, o in seen), ("expected a positive order somewhere", alphas, betas)
    print("    a=%d b=%d k=%d: (n, ord_{p=1}) = %s, matching delta1" % (a, b, k, seen))

print("\n    So the printed 'exterior duality gives the p=1 formula' is doing work only on a < b.")
print("\nALL PASS")
