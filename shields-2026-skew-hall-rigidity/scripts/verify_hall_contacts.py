r"""Paper section `app:contacts` (The two integral contact calculations).

Check the resultant rows in `lem:contact-elim` and the matching-polynomial
and exceptional exchange identities of `lem:lag-elim`.
"""

from math import comb, factorial

from sympy import Poly, QQ, Rational, cancel, div, gcd, resultant, symbols

X, Y, w = symbols('X Y w')
y, t = symbols('y t')


def numerator(z):
    return cancel(z).as_numer_denom()[0]


def positive(z, x):
    p = Poly(z, x, domain=QQ)
    assert not p.is_zero
    return tuple(sorted(int(r) for r in p.ground_roots() if r > 0 and r.is_Integer))


def active_forms(triple, w):
    d, delta, ell = triple
    x = d + delta - 1
    return (w*(w-1)/(d*(d+delta)), (2*w-2*d-delta-1)/(w+ell-2),
            ((delta-1)*w-x*(d+delta))/(delta*(d+1)),
            w*(w-1)*(x+ell)/(x*(w+ell)*(w+ell-1)))


def strip(p, factors):
    assert p != 0
    for q in factors:
        while True:
            part, rem = div(p, q, X, Y, domain=QQ)
            if rem != 0:
                break
            p = part
    return p


def active_reduced(triple):
    d, delta, ell = triple
    height = (2*d + delta + 2*ell - 3)*w - ell + 2
    k, j, z, f = active_forms(triple, height)
    assert cancel(j - (2 - 1/w)) == 0
    return k, z, cancel(k/f)


def check_active():
    a = (Y-X, X, Y-X)
    b = (Y, X, X+Y)
    c = (Y/2, Y/2, X)
    rows = ((a,b,(),(6,8),48,Y**2,46,31,6),
            (a,c,(2*X-Y,Y-1),(5,8),56,Y**2,54,23,4),
            (b,c,(),(7,12),122,Y**15*(7*Y+6)**8,99,11,10))
    for left,right,extra,x_degrees,degree,divisor,primitive_degree,prime,residue_product in rows:
        p,q,t = [numerator(f-g) for f,g in zip(active_reduced(left),active_reduced(right))]
        assert tuple(Poly(f,w).degree() for f in (p,q,t)) == (2,1,2)
        r,h = (strip(resultant(p,f,w), (X,Y,X-Y,X+Y)+extra) for f in (q,t))
        assert (Poly(r,X).degree(), Poly(h,X).degree()) == x_degrees
        poly = Poly(resultant(r,h,X),Y,domain='ZZ')
        assert poly.degree() == degree
        m = poly.exquo(Poly(divisor,Y,domain='ZZ')).primitive()[1]
        if m.LC() < 0:
            m = -m
        assert m.degree() == primitive_degree
        product = 1
        for y in range(prime):
            residue = m.eval(y) % prime
            assert residue != 0
            product = (product*residue) % prime
        assert product == residue_product
        assert m.set_modulus(prime).gcd(Poly(Y**prime-Y, Y, modulus=prime)).is_one
    k, j, _, f = active_forms((1,1,2),Rational(2))
    assert (k,j,f) == (1,0,Rational(1,2))
    print('PASS: reduced active contact degrees, exact divisors and modular nonvanishing')


def positive_contact(height, overlap, starts):
    ends = height - overlap
    r = min(ends, starts)
    coeff = [Rational(comb(ends,j)*comb(starts,j)*factorial(j)*factorial(overlap-1),
                      factorial(overlap+j-1)) for j in range(r+1)]
    p = sum(c*y**j for j,c in enumerate(coeff))
    # Compute the weighted mean directly, using the through-count weights.
    t_ratio = cancel((overlap+starts)*sum(c*y**j/(overlap+j) for j,c in enumerate(coeff))/p)
    ode = y*(1-y)*p.diff(y,2) + (overlap+(ends+starts-1)*y)*p.diff(y) - ends*starts*p
    assert Poly(ode,y).is_zero
    assert gcd(Poly(p,y),Poly(p.diff(y),y)).degree() == 0
    assert cancel(t_ratio-1-Rational(starts,height)-(1-y)*p.diff(y)/(height*p)) == 0
    return p, t_ratio


def measurements(d, s, l, m, e):
    c = d+s-1
    _, left = positive_contact(c,d,l)
    _, right = positive_contact(c+e,d+s,l)
    q = (1-t**l) * (1/(1-t**d) - t**(m+s)/(1-t**(d+s)))
    return cancel(left-right), cancel(q)


def check_silent():
    same, left = positive_contact(2,1,1)
    other, right = positive_contact(6,3,1)
    assert same == other == 1+y
    f = cancel(left-right)
    assert cancel((f-f.subs(y,1))*(y+1)/(1-y)) == Rational(1,3)
    for k in (1,2,4,8):
        first = measurements(k,1,k,k+1,1)
        second = measurements(k+1,1,k+2,k,1)
        assert first == second
        assert first[0] == Rational(1,k+1)
    print('PASS: through ratio, shared-root residues and genuine exchange controls')


if __name__ == '__main__':
    check_active()
    check_silent()
    print('ALL PASS')
