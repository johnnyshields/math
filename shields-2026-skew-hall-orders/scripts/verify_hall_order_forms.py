r"""Positive marked compositions (`sec:positive`) and The two differential
tests for thick terminals (`sec:thick`).

Derive the short-head obstruction and generic wedge minors over independent
proper letters.  No substitution of a numerical point is needed for rank.
"""
from itertools import product

from sympy import Matrix, cancel, diff, expand, symbols


def zero(expr):
    assert cancel(expr) == 0, expr


def check_heads():
    x,y,e3,e4,e5,z = symbols('x y e3 e4 e5 z')
    H = 1+x*z+y*z**2+e3*z**3+e4*z**4+e5*z**5
    def derivative(u):
        return diff(u,x)+x*diff(u,y)
    def coeff(u,n):
        return expand(u).coeff(z,n)
    def contract(row,signal,index):
        return sum(r*coeff(H*signal,index-k) for k,r in enumerate(row))
    for i,j in product((0,1),repeat=2):
        q = y-i*x*x
        A,B = 1-i*x*z-j*q*z*z, 1-y*z/x
        opening = list(Matrix([[x,1],[y,x]]).inv()[0, :])[::-1]+[0] if i else [1/y,0,0]
        short,neutral = [0,1/x,0], [0,0,j]
        forward = [a-b for a,b in zip(opening,short)]
        backward = [a-b for a,b in zip(neutral,opening)]
        for n in range(3):
            zero(q*forward[n]-coeff(B,n))
            zero(q*backward[n]+coeff(A,n))
        for n in (4,5):
            zero(q*contract(forward,A,n)-coeff(H*A*B,n))
            zero(q*contract(backward,B,n)+coeff(H*A*B,n))
        c = contract(tuple(map(derivative,forward)),A,5)+contract(tuple(map(derivative,backward)),B,5)
        zero(q*c-coeff(H*(A*derivative(B)-B*derivative(A)),5))
        E = c + j*contract(forward,A,4) + y*contract(backward,B,4)/x**2
        T = A*derivative(B)-B*derivative(A)+(j-y/x**2)*z*A*B
        zero(q*E-coeff(H*T,5))
        zero(coeff(T,1)-(i+j-1))
        zero(coeff(T,2)-((i+j-3*i*j)*x-(i+j)*y/x+y*y/x**3))
        zero(cancel(diff(q*E,e3)).expand().coeff(y,2)-1/x**3)


def check_wedges():
    x,y,s,t = symbols('x y s t')
    u,v = -s/x, 2*y-x*x-s/x
    H = (1,x,y,s,t)
    P = (1,0,u,0,-t-y*u)
    W = (1,-x,y+u,0,0)
    def heat(word):
        return tuple(expand(sum(H[i-k]*word[k] for k in range(i+1))) for i in range(5))
    V,Z = heat(P),heat(W)
    assert V == (1,x,y+u,0,0)
    assert Z == (1,0,v,0,t-x*s+y*y+y*u)
    def wedge(a,b):
        da = Matrix([a]).jacobian((y,s,t)).T
        db = Matrix([b]).jacobian((y,s,t)).T
        return da.cross(db)
    def form(n):
        return sum((wedge(Z[i],P[n-i]) for i in range(max(0,n-4),min(4,n)+1)), Matrix.zeros(3,1))
    R,omega = form(6),form(4)
    assert (omega - wedge(v,u)).applyfunc(cancel).is_zero_matrix
    G = 2*R-(u+v)*omega
    L = sum((-V[4-i]*wedge(v-u,W[i])-P[4-i]*wedge(u,Z[i])+Z[4-i]*wedge(v,P[i])
             for i in range(5)), Matrix.zeros(3,1))
    assert (L-R-(v-y)*omega).applyfunc(cancel).is_zero_matrix
    for U,pred,slope in ((G,-4*(u+v)/x**2,8/x**3),(G-L,-4*(u+2*v-y)/x**2,12/x**3)):
        minor = Matrix([[U[0],R[0]],[U[2],R[2]]]).det()
        zero(minor-pred)
        zero(diff(minor,s)-slope)


if __name__ == '__main__':
    check_heads()
    check_wedges()
    print('ALL PASS')
