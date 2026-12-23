r"""Paper appendix A (Spectral-image Schur tests) -- app:spectral-tests.
"""
import mpmath as mp
mp.mp.dps=40

def run(a):
    a=mp.mpf(a); th=mp.pi/a
    def r(x): return ((1-x)/x)**(1/a)
    def dens(x):
        rx=r(x)
        num=2*rx*(1+rx**2)*mp.sin(th)
        den=mp.pi*a*x*(1-x)*(1-2*rx**2*mp.cos(2*th)+rx**4)
        return num/den
    # positivity sample
    pos=all(dens(mp.mpf(k)/100)>0 for k in range(1,100))
    mass=mp.quad(dens,[0,1])
    m1=mp.quad(lambda x:x*dens(x),[0,1])
    m2=mp.quad(lambda x:x**2*dens(x),[0,1])
    m3=mp.quad(lambda x:x**3*dens(x),[0,1])
    # germ Dhat_a(z)=((1+z/2a)/(1-z/2a))^a ; taylor coeffs dhat_2,3,4
    g=lambda z:((1+z/(2*a))/(1-z/(2*a)))**a
    c=mp.taylor(g,0,5)              # c[r]=dhat_r
    # invert eq:dhat-mu:  dhat2=m1 ; dhat3=(3m1^2-m2)/2 ; dhat4=(8m1^3-6m1 m2+m3)/3
    M1=c[2]; M2=3*M1**2-2*c[3]; M3=3*c[4]-8*M1**3+6*M1*M2
    return pos,mass,m1,m2,m3,M1,M2,M3,c

for a in [2.5, 3.5, 2.0, 3.0]:
    pos,mass,m1,m2,m3,M1,M2,M3,c=run(a)
    print(f"a={a}  density>0:{pos}  mass={mp.nstr(mass,12)}")
    print(f"   moments from density :  m1={mp.nstr(m1,10)} m2={mp.nstr(m2,10)} m3={mp.nstr(m3,10)}")
    print(f"   moments from germ    :  m1={mp.nstr(M1,10)} m2={mp.nstr(M2,10)} m3={mp.nstr(M3,10)}")
    print(f"   dhat_1 (should be 1) = {mp.nstr(c[1],10)}   |mass-1|={mp.nstr(abs(mass-1),4)}")
    assert pos, "density not positive"
    assert abs(mass-1)<mp.mpf(10)**-8, "mass != 1"
    assert abs(m1-M1)<mp.mpf(10)**-6 and abs(m2-M2)<mp.mpf(10)**-6 and abs(m3-M3)<mp.mpf(10)**-6, "moment mismatch"
    print("   OK: density is prob measure & its moments reconstruct the germ\n")
print("FRACTIONAL-CAYLEY CHECKS PASSED")
