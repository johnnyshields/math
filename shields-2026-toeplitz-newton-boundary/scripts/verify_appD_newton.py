r"""Paper appendix A (Finite Newton-face classification) -- app:Newton-proof.

Four spot checks on the profile machinery: the translation covariance
eq:appNF-translation, the Andreief sign sigma_k of lem:appNF-Andreief, the
split-face bare J_1 against contour quadrature, and the Gamma(m) normalization
separating the bare face integral from Phi_m of eq:Phi-m.  mpmath at 40 digits.
"""
import itertools, mpmath as mp
mp.mp.dps = 40
I = mp.mpc(0,1)

def roots_and_Pp(coeffs):
    rts = mp.polyroots(coeffs, maxsteps=300, extraprec=300)
    deg = len(coeffs)-1
    dc = [coeffs[i]*(deg-i) for i in range(deg)]
    return rts, (lambda z: mp.polyval(dc, z))

def Jk_res(coeffs, k, H=lambda z: mp.mpf(1)):
    rts, Pp = roots_and_Pp(coeffs)
    w = [mp.e**r*H(r)/Pp(r) for r in rts]
    tot = mp.mpc(0)
    for idx in itertools.combinations(range(len(rts)), k):
        van2 = mp.mpc(1)
        for a in range(k):
            for b in range(a+1,k):
                van2 *= (rts[idx[b]]-rts[idx[a]])**2
        pr = mp.mpc(1)
        for a in idx: pr *= w[a]
        tot += van2*pr
    return tot

print("== (1) eq:appNF-translation  J_k(H,P)=e^{k alpha} J_k(G,Q),  P(z)=Q(z-alpha) ==")
# Take Q(w)=w^3+q1 w + q0 (distinct roots), H(z)=G(z-alpha) with G=1 (so H=1).
# P(z)=Q(z-alpha).  Build coeffs of P by shifting.
for alpha in [mp.mpf('0.7'), mp.mpf('-1.3')]:
    for k in [1,2,3]:
        # Q(w) = w^3 + 0.5 w - 0.2  -> coeffs high->low
        Qc = [mp.mpf(1), mp.mpf(0), mp.mpf('0.5'), mp.mpf('-0.2')]
        # P(z)=Q(z-alpha): expand via mp.taylor of poly
        def Q(w): return mp.polyval(Qc, w)
        # get P coeffs by evaluating Q(z-alpha) as polynomial in z (degree 3)
        # P(z)=sum c_j z^j ; use finite differences / Vandermonde solve
        zs = [mp.mpf(j) for j in range(4)]
        vals = [Q(z-alpha) for z in zs]
        # solve Vandermonde for coeffs low->high
        M = mp.matrix([[z**j for j in range(4)] for z in zs])
        cvec = mp.lu_solve(M, mp.matrix(vals))
        Pc = [cvec[3-j] for j in range(4)]  # high->low
        JHP = Jk_res(Pc, k)                 # H=1
        JGQ = Jk_res(Qc, k)                 # G=1
        lhs = JHP
        rhs = mp.e**(k*alpha)*JGQ
        err = abs(lhs-rhs)
        assert err < mp.mpf(10)**-25, f"translation FAIL alpha={alpha} k={k}: {err}"
    print(f"  alpha={float(alpha):+.2f}: J_k(H,P)=e^(k a)J_k(G,Q) for k=1,2,3  OK")

print("== (2) Andreief sign sigma_k=(-1)^(k(k-1)/2) via det[t^(i-1)]det[t^(k-j)] ==")
for k in [2,3,4,5]:
    ts = [mp.mpf(str(v)) for v in [0.3,1.1,-0.7,2.2,0.9][:k]]
    A = mp.matrix([[ts[a]**(i) for a in range(k)] for i in range(k)])     # t^(i-1): i=0..k-1
    B = mp.matrix([[ts[a]**(k-1-j) for a in range(k)] for j in range(k)]) # t^(k-j): j=0..k-1 -> exp k-1..0
    detA = mp.det(A); detB = mp.det(B)
    sig = (-1)**(k*(k-1)//2)
    # detA is Vandermonde Delta; detB should = sig*detA
    assert abs(detB - sig*detA) < mp.mpf(10)**-25*max(1,abs(detA)), f"sign FAIL k={k}"
    print(f"  k={k}: detB/detA = {float(mp.re(detB/detA)):+.0f}  == sigma_k = {sig:+d}  OK")

print("== (3) split-face bare J_1 for NON-centered 3-pt config prod(z-s)+u ==")
# s=(-0.5, 0.4, 1.2), u varying; bare J_1 = sum e^rho/P'(rho) and via contour quad
for u in [mp.mpf('0.5'), mp.mpf('2.0')]:
    s = [mp.mpf('-0.5'), mp.mpf('0.4'), mp.mpf('1.2')]
    # P(z)=prod(z-s)+u, coeffs high->low, expanded by convolution
    poly = [mp.mpf(1)]
    for sv in s:
        new = [mp.mpf(0)]*(len(poly)+1)
        for i,c in enumerate(poly):
            new[i]   += c
            new[i+1] += -sv*c
        poly = new
    poly[-1] += u
    bare = Jk_res(poly, 1)
    R = max(abs(r) for r in mp.polyroots(poly))+2
    quad = mp.quad(lambda th: mp.e**(R*mp.e**(I*th))/mp.polyval(poly,R*mp.e**(I*th))*(I*R*mp.e**(I*th)), [0,2*mp.pi])/(2*mp.pi*I)
    assert abs(bare-quad) < mp.mpf(10)**-18, f"split-face FAIL u={u}: {abs(bare-quad)}"
    print(f"  u={float(u)}: bare J_1(residues)={float(mp.re(bare)):.8f} == contour quad  OK")

print("== (4) App A canonical-faces wording: bare int = E_{m,m}, normalized = Gamma(m)E_{m,m} ==")
def E_mm(m,x): return mp.nsum(lambda j: x**int(j)/mp.gamma(m*j+m), [0,mp.inf])
for m in [2,3,4]:
    for kl in [mp.mpf('0.6'), mp.mpf('3.1')]:
        coeffs = [mp.mpf(0)]*(m+1); coeffs[0]=mp.mpf(1); coeffs[-1]=kl
        bare = Jk_res(coeffs,1)
        assert abs(bare - E_mm(m,-kl)) < mp.mpf(10)**-25, f"bare!=E_mm m={m}"
        norm = bare/ (mp.mpf(1)/mp.gamma(m))   # divide by value at kappa*lam=0
        assert abs(norm - mp.gamma(m)*E_mm(m,-kl)) < mp.mpf(10)**-25, f"norm!=Gamma E_mm m={m}"
    print(f"  m={m}: bare int==E_mm  and  (int / int|_0)==Gamma(m)E_mm  OK")
print("\nALL APP A SPOT CHECKS PASSED")
