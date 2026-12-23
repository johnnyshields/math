r"""Paper section 3 (Finite Newton-face classification of local profiles) -- sec:profiles.

Independent adjudication of the §12 Gamma(m) DISCREPANCY claim (verify-sec12).
cor:Newton-strata row 2 and the thm:repeated-factor proof write
    (1/2pi i) oint e^z/(z^m + kappa*lam) dz  =  Gamma(m) E_{m,m}(-kappa*lam) = Phi_m .
Claim under test: the bare contour integral J1 equals E_{m,m}(-kappa*lam) WITHOUT the Gamma(m);
the extra Gamma(m) is spurious. It is cosmetic because (i) zero sets of E_{m,m} and Phi_m coincide,
and (ii) the actual theorem eq:repeated-upper is the RATIO B_n(1-lam/n^m)/B_n(1) = J1(lam)/J1(0) = Phi_m.
"""
import mpmath as mp
mp.mp.dps = 40

def J1(m, a):
    """(1/2pi i) oint e^z/(z^m + a) dz over a contour enclosing all m roots of z^m=-a.
       = sum over roots zr of e^{zr}/(m zr^{m-1})."""
    if a == 0:
        # residue at z=0 of e^z/z^m = coeff of z^{m-1} in e^z = 1/(m-1)!
        return 1/mp.factorial(m-1)
    roots = mp.polyroots([mp.mpf(1)] + [mp.mpf(0)]*(m-1) + [mp.mpf(a)])
    return mp.fsum(mp.e**zr/(m*zr**(m-1)) for zr in roots)

def E_mm(m, x):
    """E_{m,m}(x) = sum_j x^j / Gamma(m j + m)."""
    return mp.nsum(lambda j: x**int(j)/mp.gamma(m*j + m), [0, mp.inf])

for m in [2, 3, 4, 5]:
    G = mp.gamma(m)
    # (0) values at 0
    j0 = J1(m, mp.mpf(0))
    assert abs(j0 - 1/G) < mp.mpf(10)**-30, f"J1(0)!=1/Gamma(m) for m={m}"
    Phi0 = G*E_mm(m, mp.mpf(0))                      # = 1
    gap0 = float(Phi0 - j0)                          # = 1 - 1/Gamma(m)
    print(f"m={m}: J1(0)=1/(m-1)!={mp.nstr(j0,6)}   Phi_m(0)=Gamma(m)E_mm(0)={mp.nstr(Phi0,6)}   gap 1-1/Gamma(m)={gap0:.4f}")
    # (i) bare J1(lam) == E_{m,m}(-kappa*lam) exactly (take kappa=1)
    for lam in [mp.mpf('0.3'), mp.mpf('1.7'), mp.mpf('4.0')]:
        bare = J1(m, lam)                            # P=z^m+lam
        emm  = E_mm(m, -lam)
        assert abs(bare - emm) < mp.mpf(10)**-28, f"J1 != E_mm  m={m} lam={lam}: {bare} vs {emm}"
        # (ii) paper's row-2 label Gamma(m)*E_mm = Phi_m differs from bare J1 by exactly Gamma(m)
        phi = G*emm
        if m >= 3:
            assert abs(bare - phi) > mp.mpf('0.01'), "for m>=3 bare J1 must differ from Gamma(m)E_mm"
        # (iii) the RATIO (theorem eq:repeated-upper form) recovers Phi_m correctly
        ratio = J1(m, lam)/J1(m, mp.mpf(0))
        assert abs(ratio - phi) < mp.mpf(10)**-26, f"ratio J1(lam)/J1(0) != Phi_m  m={m} lam={lam}"
    print(f"      bare J1(lam) == E_mm(-lam)  [no Gamma(m)];  J1(lam)/J1(0) == Gamma(m)E_mm(-lam)=Phi_m  CONFIRMED")

print("\nADJUDICATION: cor:Newton-strata row 2 (and the thm:repeated-factor proof integral) carry a")
print("spurious Gamma(m): the bare integral J1 = E_{m,m}(-kappa lam), off by Gamma(m) for m>=3 (m=2 hides it).")
print("COSMETIC: zero sets unchanged; the theorem's normalized RATIO limit -> Phi_m is CORRECT.")
print("Also note rows 1,3 (sinc, E_s) are the BARE J1 while row 2 is written normalized -> internal")
print("normalization inconsistency across the three rows.")
print("ALL GAMMA(m)-DISCREPANCY CHECKS PASSED")
